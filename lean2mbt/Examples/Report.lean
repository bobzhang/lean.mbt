import Std.Data.HashMap
import Examples.Bytes
import Examples.Signed
import Examples.Floats
import Examples.Sort
import Examples.Tree

/-! # Differential tests

`report` computes a list of lines from a seed. Native Lean and the translated code must print
the same ones. Between them the lines cover the parts of the runtime that proofs say nothing
about: numbers at the edges of every width, sharing, closures, strings and layouts. -/

namespace Examples

/-- A xorshift step. -/
def step (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def randoms (seed : UInt64) (n : Nat) : Array UInt64 := Id.run do
  let mut s := step (seed ||| 1)
  let mut r := #[]
  for _ in [0:n] do
    s := step s
    r := r.push s
  return r

def fib (n : Nat) : Nat := Id.run do
  let mut (a, b) := (0, 1)
  for _ in [0:n] do (a, b) := (b, a + b)
  return a

/-- Numbers near the points where a representation changes. -/
def edges : List Nat :=
  [0, 1, 2, 3, 7, 255, 256, 1023, 1024, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1,
   2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30]

def natLine (a b : Nat) : String :=
  s!"nat {a} {b}: {a + b} {a - b} {a * b} {a / b} {a % b} {a == b} {decide (a < b)} {decide (a ≤ b)} \
    {Nat.gcd a b} {a &&& b} {a ||| b} {a ^^^ b} {a >>> (b % 70)} {a <<< (b % 70)} {a.log2} {a ^ (b % 5)} {a - 1}"

def intLine (a b : Int) : String :=
  s!"int {a} {b}: {a + b} {a - b} {a * b} {a / b} {a % b} {a.tdiv b} {a.tmod b} {a == b} {decide (a < b)} \
    {decide (a ≤ b)} {-a} {a.natAbs} {a.toNat}"

def wordLine (a b : UInt64) : String :=
  let (a8, b8) := (a.toUInt8, b.toUInt8)
  let (a16, b16) := (a.toUInt16, b.toUInt16)
  let (a32, b32) := (a.toUInt32, b.toUInt32)
  let (au, bu) := (a.toUSize, b.toUSize)
  s!"u64 {a} {b}: {a + b} {a - b} {a * b} {a / b} {a % b} {a &&& b} {a ||| b} {a ^^^ b} {~~~a} {a <<< b} {a >>> b} {decide (a < b)} {decide (a ≤ b)} {a == b} {-a}; \
    u32 {a32 + b32} {a32 - b32} {a32 * b32} {a32 / b32} {a32 % b32} {~~~a32} {a32 <<< b32} {a32 >>> b32} {decide (a32 < b32)} {-a32}; \
    u16 {a16 + b16} {a16 - b16} {a16 * b16} {a16 / b16} {a16 % b16} {~~~a16} {a16 <<< b16} {a16 >>> b16} {decide (a16 ≤ b16)} {-a16}; \
    u8 {a8 + b8} {a8 - b8} {a8 * b8} {a8 / b8} {a8 % b8} {~~~a8} {a8 <<< b8} {a8 >>> b8} {a8 == b8} {-a8}; \
    usize {au + bu} {au - bu} {au * bu} {au / bu} {au >>> bu}; \
    nat {a.toNat} {a8.toNat} {a16.toNat} {a32.toNat} {(a.toNat * b.toNat).toUInt64} {(a.toNat * b.toNat).toUInt8}"

/-- A structure with fields of every width, so that the scalar area is exercised. -/
structure Packet where
  flag : Bool
  size : UInt16
  name : String
  hash : UInt64
  port : UInt32
  kind : Color
  word : USize
  mark : Char
  deriving Repr

/-- Changes some fields and keeps the others. -/
def Packet.bump (p : Packet) (by_ : UInt64) : Packet :=
  { p with flag := !p.flag, hash := p.hash + by_, size := p.size + by_.toUInt16, name := p.name ++ "!" }

def Packet.show (p : Packet) : String :=
  let kind := match p.kind with | .red => "red" | .black => "black"
  s!"{p.flag} {p.size} {p.name} {p.hash} {p.port} {kind} {p.word} {p.mark}"

/-- Several small fields that share one word. -/
structure Flags where
  on : Bool
  level : UInt8
  code : UInt16
  mask : UInt32
  count : Nat
  deriving Repr

@[noinline] def Flags.next (f : Flags) : Flags :=
  { f with on := !f.on, level := f.level + 200, code := f.code ^^^ 0xfff0, count := f.count + 1 }

def Flags.show (f : Flags) : String := s!"{f.on} {f.level} {f.code} {f.mask} {f.count}"

/-- An arithmetic expression. -/
inductive Expr where
  | num (n : Int)
  | var (name : String)
  | add (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  deriving Repr

/-- The value of an expression, or what went wrong. -/
def Expr.eval (vars : List (String × Int)) : Expr → Except String Int
  | num n => .ok n
  | var x => match vars.lookup x with
    | some v => .ok v
    | none => .error s!"unknown variable {x}"
  | add a b => do return (← a.eval vars) + (← b.eval vars)
  | mul a b => do return (← a.eval vars) * (← b.eval vars)
  | div a b => do
    let d ← b.eval vars
    if d == 0 then throw "division by zero"
    return (← a.eval vars) / d

def randomExpr (r : Array UInt64) : Nat → Nat → Expr
  | 0, i => if r[i % r.size]! % 3 == 0 then .var (if i % 7 == 0 then "z" else "x") else .num (Int.ofNat (r[i % r.size]!.toNat % 100) - 50)
  | d + 1, i =>
    let (a, b) := (randomExpr r d (2 * i + 1), randomExpr r d (2 * i + 2))
    match r[(i + d) % r.size]!.toNat % 4 with
    | 0 => .add a b
    | 1 => .mul a b
    | 2 => .div a b
    | _ => .add b a

def showResult : Except String Int → String
  | .ok v => s!"ok {v}"
  | .error e => s!"error: {e}"

/-- Counts words with a hash map and lists them in order. -/
def countWords (words : List String) : List (String × Nat) :=
  let m := words.foldl (init := (∅ : Std.HashMap String Nat)) fun m w => m.alter w fun n => some (n.getD 0 + 1)
  (m.toArray.qsort fun a b => a.1 < b.1).toList

/-- Updates arrays that are also reachable from elsewhere: the old ones must not change. -/
def sharing (xs : Array Nat) : String := Id.run do
  let mut versions := #[xs]
  let mut cur := xs
  for i in [0:4] do
    cur := (cur.set! i 1000).push i
    versions := versions.push cur
  let pairs := #[(cur, xs), (xs, cur)]
  let nested := versions.map fun v => v.map (· + 1)
  let swapped := (versions.map (·.reverse)).set! 1 #[]
  return s!"{versions} {pairs.map (·.1.size)} {nested} {swapped} {cur.pop} {cur.swapIfInBounds 0 2} {xs[100]?} {cur.toList.take 3} {xs}"

def compose (fs : List (Nat → Nat)) : Nat → Nat := fs.foldr (· ∘ ·) id

def curried (a b c d : Nat) : Nat := a * 1000 + b * 100 + c * 10 + d

def closures (n : Nat) : String :=
  let f := curried n
  let g := f 2
  let fs := [curried 1 2 3, g 3, (· + n), fun x => f x x x]
  let h := (List.range 4).map fun i => compose (fs.drop i)
  s!"{fs.map (· 4)} {h.map (· 5)} {g 1 1} {g 2 2} {(List.zipWith f [1, 2] [3, 4]).map (· 9)}"

@[noinline] def pushTo (xs : Array Nat) (y : Nat) : Array Nat := xs.push y

/-- Applies one closure several times. Each call may update the captured array in place only
if no later call can see it. -/
@[noinline] def applyAll (f : Nat → Array Nat) (ys : List Nat) : List (Array Nat) := ys.map f

/-- The entries of a hash map in the order of the map, which depends on the hash function. -/
def mapOrder (words : List String) : List (String × Nat) :=
  (words.zipIdx.foldl (init := (∅ : Std.HashMap String Nat)) fun m (w, i) => m.insert w i).toList

def strings (n : Nat) : String :=
  let s := "añ€😀 x" ++ toString n
  let up := s.map fun c => if c.isAlpha then c.toUpper else c
  s!"{s} {s.length} {s.utf8ByteSize} {up} {s.toList.map (·.toNat)} {s.push 'ß'} {s == up} {decide (s < up)} \
    {",".intercalate (s.toList.map (·.toString))} {String.ofList s.toList.reverse}"

@[noinline] def shiftRight (a n : Nat) : Nat := a >>> n
@[noinline] def shiftLeft (a n : Nat) : Nat := a <<< n
@[noinline] def power (a n : Nat) : Nat := a ^ n

/-- Shifts and powers by huge amounts whose results are small all the same. -/
def hugeAmounts : String :=
  let amounts := [2 ^ 31 - 1, 2 ^ 31, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64]
  let big := [2 ^ 1023, 2 ^ 1024 - 1, 2 ^ 1024, 2 ^ 5000 + 1, 10 ^ 3000]
  s!"{big.map Nat.log2} {big.map (shiftRight · 1020)} {(shiftLeft (2 ^ 1024 + 1) 3000).log2} {power (2 ^ 64) 9} {amounts.map fun n => ([0, 1, 2 ^ 63 - 1, 2 ^ 63, 10 ^ 30].map (shiftRight · n), shiftLeft 0 n, power 0 n, power 1 n)}"

/-- Closed terms that the program must not evaluate: natively each would run out of memory. -/
@[noinline] def unusedConstants (n : Nat) : Nat :=
  if n == 0 then 2 ^ (2 ^ 62) + (List.range (10 ^ 15)).length else n + (List.range 100).length

/-- A failing lookup returns its default, which the caller goes on using. Updating the
result must not change the default. -/
@[noinline] def panicDefault (xs : Array Nat) : Array Nat × Array Nat :=
  letI : Inhabited (Array Nat) := ⟨xs⟩
  let ys : Array Nat := panic! "expected by the test"
  (ys.push 9, xs)

@[noinline] def missingDefault (xs : Array Nat) (rows : Array (Array Nat)) : Array Nat × Array Nat :=
  letI : Inhabited (Array Nat) := ⟨xs⟩
  (rows[rows.size]!.push 9, xs)

/-- Two functions that call each other. -/
def parity (n : Nat) : String := if even n then "even" else "odd"
where
  even : Nat → Bool | 0 => true | n + 1 => odd n
  odd : Nat → Bool | 0 => false | n + 1 => even n

/-- A constant that is evaluated when it is first used. -/
def lazyTable : Thunk (Array Nat) := .mk fun _ => (Array.range 20).map (· ^ 3)

/-- A list whose tail is only evaluated on demand. -/
inductive Stream' where
  | nil
  | cons (head : Nat) (tail : Thunk Stream')
instance : Inhabited Stream' := ⟨.nil⟩
partial def Stream'.from (n : Nat) : Stream' := .cons n (.mk fun _ => Stream'.from (n * 3 + 1))
def Stream'.take : Nat → Stream' → List Nat
  | 0, _ | _, .nil => []
  | n + 1, .cons h t => h :: t.get.take n

/-- Values of thunks are shared, so changing a copy must not change them. -/
def thunks (xs : Array Nat) : List (List Nat) :=
  let own : Thunk (Array Nat) := .mk fun _ => xs.map (· + 1)
  let a := own.get.push 1
  let b := own.get.push 2
  let c := lazyTable.get.push xs.size
  let d := lazyTable.get.set! 0 xs.size
  let e := (own.map (·.push 3)).get
  let f := (own.bind fun ys => .pure (ys.set! 0 9)).get
  let s := Stream'.from xs.size
  -- Panics if it is evaluated, but nothing needs it.
  let unused : Thunk Nat := .mk fun _ => (#[] : Array Nat)[xs.size]!
  let g := if xs.size > 1000000 then unused.get else 0
  [a.toList, b.toList, own.get.toList, c.toList, d.toList, lazyTable.get.toList, e.toList, f.toList,
    s.take 8, s.take 5, [g]]

def report (seed : UInt64) (size : Nat) : List String := Id.run do
  let r := randoms seed size
  let nats := r.map (·.toNat)
  let mut out := #[]
  for a in edges do for b in edges do
    out := out.push (natLine a b)
    out := out.push (intLine a (-b))
    out := out.push (intLine (-a) b)
    out := out.push (intLine (-a) (-b))
    out := out.push (wordLine a.toUInt64 b.toUInt64)
  for i in [0:size - 1] do
    out := out.push (wordLine r[i]! r[i + 1]!)
    out := out.push (natLine (nats[i]! * nats[i + 1]!) nats[i]!)
    out := out.push (intLine (Int.ofNat nats[i]! - Int.ofNat nats[i + 1]!) (Int.ofNat (nats[i]! % 1000) - 500))
  let small := nats.toList.map (· % 1000)
  out := out.push s!"sort {insertionSort small}"
  out := out.push s!"merge {small.mergeSort}"
  out := out.push s!"qsort {sortWords r}"
  let t := small.foldl (fun t k => t.insertKey k (toString (k * k))) Tree.leaf
  out := out.push s!"tree {t.keys} {t.depth} {(List.range 20).map t.find?}"
  out := out.push s!"words {countWords (small.map fun k => toString (k % 13))}"
  let p : Packet := { flag := true, size := 65535, name := "p", hash := r[0]!, port := r[1]!.toUInt32,
                      kind := .black, word := r[2]!.toUSize, mark := '€' }
  let q := p.bump 7
  out := out.push s!"packet {p.show} | {q.show} | {(q.bump 1).show}"
  let f : Flags := { on := false, level := r[3]!.toUInt8, code := r[4]!.toUInt16, mask := r[5]!.toUInt32, count := 0 }
  out := out.push s!"flags {f.show} | {f.next.show} | {f.next.next.show}"
  for i in [0:size] do
    out := out.push s!"eval {showResult ((randomExpr r (i % 7) i).eval [("x", Int.ofNat i), ("y", 2)])}"
  out := out.push s!"sharing {sharing (nats.map (· % 100))}"
  out := out.push s!"closures {closures size}"
  out := out.push s!"captured {applyAll (pushTo (small.take 5).toArray) [1, 2, 3]}"
  out := out.push s!"thunks {thunks (small.take 6).toArray}"
  out := out.push s!"order {mapOrder (small.map fun k => s!"{"word number ".take (k % 12)}{k}")}"
  out := out.push s!"strings {strings size}"
  out := out.push s!"huge {hugeAmounts} {unusedConstants size}"
  out := out.push s!"defaults {panicDefault (nats.map (· % 100))} {missingDefault #[size] #[#[1], #[2]]}"
  out := out.push s!"fib {fib 300} {parity size}"
  return out.toList ++ bytesReport r ++ signedReport r ++ floatReport r

/-- Work for timing: random numbers, an in-place sort, a hash map and a tree. -/
def bench (n : Nat) : UInt64 := Id.run do
  let xs := sortWords (randoms 42 n)
  let mut h : UInt64 := 0
  for x in xs do h := h * 31 + x
  let mut m : Std.HashMap UInt64 Nat := ∅
  for x in xs do m := m.alter (x % 1009) fun c => some (c.getD 0 + 1)
  for (k, v) in m do h := h ^^^ (k * v.toUInt64)
  return h

def benchTree (n : Nat) : Nat :=
  let t := (randoms 7 n).foldl (fun t k => t.insertKey k.toNat "") Tree.leaf
  t.keys.foldl (fun a k => (a * 31 + k) % 1000000007) t.depth

end Examples
