import Std.Data.ByteSlice

/-! Byte arrays, UTF-8 and the parsing of numbers. -/

namespace Examples

/-- The bytes of a string in hexadecimal. -/
def toHex (b : ByteArray) : String :=
  b.foldl (init := "") fun s x => (s.push (digit (x >>> 4))).push (digit (x &&& 15))
where
  digit (x : UInt8) : Char := (if x < 10 then 48 + x else 87 + x).toNat |> Char.ofNat

/-- The bytes that a hexadecimal string stands for. -/
def ofHex (s : String) : Option ByteArray :=
  go (ByteArray.emptyWithCapacity (s.utf8ByteSize / 2)) s.toList
where
  digit (c : Char) : Option UInt8 :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - 48).toUInt8
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87).toUInt8 else none
  go (acc : ByteArray) : List Char → Option ByteArray
    | [] => some acc
    | [_] => none
    | a :: b :: rest => do go (acc.push ((← digit a) * 16 + (← digit b))) rest

/-- The text that the bytes encode, if they are valid UTF-8. -/
def decodeText (b : ByteArray) : Option String := String.fromUTF8? b

def encodeText (s : String) : ByteArray := s.toUTF8

/-- Adds up numbers that are separated by commas. -/
def sumNumbers (s : String) : Except String Int :=
  (s.splitOn ",").foldlM (init := 0) fun acc w => match w.trimAscii.toString.toInt? with
    | some n => .ok (acc + n)
    | none => .error s!"not a number: {w}"

/-- The bytes of a list of numbers. -/
def bytesOf (xs : List Nat) : ByteArray := ⟨(xs.map (·.toUInt8)).toArray⟩

@[noinline] def grow (b : ByteArray) (x : UInt8) : ByteArray := b.push x

/-- Updates of byte arrays that are also reachable from elsewhere. -/
def byteSharing (b : ByteArray) : String := Id.run do
  let mut versions := #[b]
  let mut cur := b
  for i in [0:3] do
    cur := (cur.set! i 255).push i.toUInt8
    versions := versions.push cur
  let twice := cur.copySlice 1 cur 3 100
  let self := cur ++ cur
  let text := (toString b.size).toUTF8
  return s!"{versions.map (·.toList)} {twice} {self} {grow text 1} {text} {(grow cur 7).size} {cur} {b} {cur.data.push 1} {(cur.set! 1000 1).size}"

def sliceLine (b : ByteArray) (i j n : Nat) : String :=
  let other := bytesOf [9, 8, 7, 6, 5]
  s!"{b.extract i j} {b.copySlice i other j n} {b.copySlice i other j n false} {b.copySlice i b j n} {b.copySlice i ByteArray.empty (2 ^ 70) (2 ^ 80)} \
    {(b.toByteSlice i j).toByteArray} {b.toByteSlice i j == b.toByteSlice j n} {b.toByteSlice i j == (b ++ b).toByteSlice i j}"

def compareLine (a b : ByteArray) : String :=
  s!"{a == b} {decide (a = b)} {decide (a < b)} {repr (compare a b)} {a.hash} {hash b}"

def wordsLine (b : ByteArray) (x : UInt64) : String :=
  if h : b.size ≥ 16 ∧ b.size < 1000 then
    have hs : (3 : USize).toNat = 3 := by simp
    let u16 := b.ugetUInt16LE 3 (by omega)
    let u32 := b.ugetUInt32LE 3 (by omega)
    let u64 := b.ugetUInt64LE 3 (by omega)
    let c := b.usetUInt64LE 3 x (by omega)
    s!"{u16} {u32} {u64} {b.toUInt64LE!} {c} {b.usetUInt32LE 3 x.toUInt32 (by omega)} {b.usetUInt16LE 3 x.toUInt16 (by omega)} {b.shrink 5} {b.shrink (2 ^ 70)} {b.usize} {b[7]} {b.get! 99} {b.uget 3 (by omega)}"
  else "short"

/-- Bytes at the edges of what UTF-8 allows. -/
def oddUtf8 : List (List Nat) := [
  [], [0], [0x7f], [0x80], [0xbf], [0xc0, 0x80], [0xc1, 0xbf], [0xc2, 0x80], [0xdf, 0xbf], [0xc2], [0xc2, 0x41], [0xc2, 0xc2],
  [0xe0, 0x80, 0x80], [0xe0, 0x9f, 0xbf], [0xe0, 0xa0, 0x80], [0xed, 0x9f, 0xbf], [0xed, 0xa0, 0x80], [0xed, 0xbf, 0xbf],
  [0xee, 0x80, 0x80], [0xef, 0xbf, 0xbf], [0xe2, 0x82], [0xe2, 0x28, 0xa1], [0xe2, 0x82, 0x28],
  [0xf0, 0x80, 0x80, 0x80], [0xf0, 0x8f, 0xbf, 0xbf], [0xf0, 0x90, 0x80, 0x80], [0xf4, 0x8f, 0xbf, 0xbf], [0xf4, 0x90, 0x80, 0x80],
  [0xf5, 0x80, 0x80, 0x80], [0xf7, 0xbf, 0xbf, 0xbf], [0xf8, 0x88, 0x80, 0x80, 0x80], [0xff], [0xf0, 0x9f, 0x98], [0x41, 0xf0, 0x9f, 0x98, 0x80, 0x42]]

def utf8Line (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s!"{b}: text {s.length} {s.utf8ByteSize} {s.toList.map (·.toNat)} {(s.push '€').toUTF8} {s.toUTF8 == b} {b}"
  | none => s!"{b}: invalid"

/-- Strings that are, or almost are, numbers. -/
def numerals : List String := [
  "", "0", "-0", "+1", "7", "007", "-", "_", "_1", "1_", "1__2", "1_000", "-1_000", "12a", " 1", "1 ", "٣", "9223372036854775807",
  "9223372036854775808", "18446744073709551615", "18446744073709551616", "999999999999999999", "1000000000000000000",
  "000000000000000000000000000000000001", "123456789012345678901234567890123456", "-123456789012345678901234567890123456",
  "1_234_567_890_123_456_789_012_345", "12345678901234567890x", "1".pushn '0' 200, "9".pushn '9' 1000]

def numeralLine (s : String) : String :=
  s!"{s}: {s.toNat?} {s.toInt?} {s.isNat} {s.isInt} {(s.drop 1).toNat?} {((s.take 25).toString ++ "5").toNat?} {(s.toNat?.map (· + 1))}"

def positionLine (s : String) (i : Nat) : String :=
  let p : String.Pos.Raw := ⟨i⟩
  s!"{(p.prev s).byteIdx} {p.isValid s} {repr (p.get? s)} {(p.get! s).toNat} {(p.next s).byteIdx}"

def wordOps (a b c : UInt64) : String :=
  s!"{a.log2} {a.toUInt32.log2} {a.toUInt16.log2} {a.toUInt8.log2} {a.toUSize.log2} {a.mulHi b} {UInt64.mulMod a b c} {UInt64.divWide (a % 1000) b c} \
    {(decide (a < b)).toUInt8} {(decide (a < b)).toUInt16} {(decide (a < b)).toUInt32} {mixHash32 a.toUInt32 b.toUInt32}"

def numberOps (a b m : Nat) : String :=
  s!"{Nat.powMod a b m} {a.trailingZeros} {(a * 2 ^ 70).trailingZeros} {(-(a : Int) * 8).trailingZeros} {(-(a * b : Int)).divExact b (by exact Int.dvd_neg.mpr (Int.dvd_mul_left ..))}"

/-- A string and its bytes, one of them changed: the other must not change with it. Each is
converted once, or the compiler would merge the calls and share the result instead. -/
def textSharing (s : String) : String :=
  let (c, s) := changeBytes s
  let (t, b) := changeText (s.push '!').toUTF8
  s!"{c} {s} {t} {b}"
where
  @[noinline] poke (b : ByteArray) : ByteArray := b.set! 0 88
  @[noinline] changeBytes (s : String) : ByteArray × String := (poke s.toUTF8, s)
  @[noinline] pokeText (t : String) : String := String.Pos.Raw.set t ⟨1⟩ 'Q'
  @[noinline] changeText (b : ByteArray) : String × ByteArray :=
    (pokeText ((String.fromUTF8? b).getD ""), b)

/-- Updates and reads with proofs that the index is in bounds. -/
def boundedLine (b : ByteArray) (x : UInt8) : String :=
  if h : 4 < b.size ∧ b.size < 1000 then
    have hs : (4 : USize).toNat = 4 := by simp
    s!"{b.set 4 x h.1} {b.uset 4 x (by omega)} {b.getAsNat! 4} {b.getAsNat! 5000} {b} {b.markLinear.push 1} {b.propagateMark (b.push x)}"
  else "short"

def literalLine (s : String) : String := s!"{Lean.Syntax.decodeNatLitVal? s}"

def conversions (a : UInt64) (n : Nat) : String :=
  let (a8, a16, a32, az) := (a.toUInt8, a.toUInt16, a.toUInt32, a.toUSize)
  s!"{a8.toUInt16} {a8.toUInt32} {a8.toUInt64} {a8.toUSize} {a16.toUInt8} {a16.toUInt32} {a16.toUInt64} {a16.toUSize} \
    {a32.toUInt8} {a32.toUInt16} {a32.toUInt64} {a32.toUSize} {az.toUInt8} {az.toUInt16} {az.toUInt32} {az.toUInt64} \
    {a8 ||| 5} {a8 ^^^ 5} {a16 &&& 77} {a16 ||| 77} {a32 &&& 77} {a32 ||| 77} {a32 ^^^ 77} {az ||| 77} {az ^^^ 77} {~~~az} {-az} {az % 77} {az <<< 3} \
    {n.toUInt16} {(decide (n < 9)).toUSize} {(decide (n < 9)).toUInt64} {n.pred} {(ByteArray.replicate (n % 9) a8)} {mixHash a 7}"

def bytesReport (r : Array UInt64) : List String := Id.run do
  let mut out := #[]
  let all := r.foldl (init := ByteArray.empty) fun b x => b ++ (List.range 8).foldl (fun b i => b.push (x >>> (8 * i.toUInt64)).toUInt8) ByteArray.empty
  out := out.push s!"bytes {all} {toHex all} {(ofHex (toHex all)).map (· == all)} {(ofHex "0g").isNone} {all.hash} {all.toList.length}"
  for l in oddUtf8 do out := out.push s!"utf8 {utf8Line (bytesOf l)}"
  for i in [0:r.size] do
    let x := r[i]!
    let part := all.extract i (i + 20)
    out := out.push s!"slice {sliceLine part (x % 23).toNat (x / 23 % 23).toNat (x / 529 % 23).toNat}"
    out := out.push s!"compare {compareLine part (part.set! (x % 20).toNat 128)} {compareLine part part} {compareLine part (part.extract 0 9)}"
    out := out.push s!"words {wordsLine part x} {wordOps x r[(i + 1) % r.size]! r[(i * 7 + 3) % r.size]!} {wordOps (x >>> (x % 64)) (x % 5) (x % 3)}"
    out := out.push s!"numbers {numberOps (x % 1000).toNat (x / 1000 % 50).toNat (x % 7).toNat} {numberOps (x.toNat ^ 3) x.toNat (x.toNat * 12345 + 1)}"
    -- Mostly invalid, but short pieces often are not.
    out := out.push s!"utf8 {utf8Line (bytesOf [(x % 128).toNat, ((x >>> 7) % 32 + 0xe0).toNat, ((x >>> 12) % 64 + 0x80).toNat, ((x >>> 18) % 64 + 0x80).toNat])}"
    out := out.push s!"numeral {numeralLine (toString x ++ (if x % 3 == 0 then "_" else "") ++ toString (x.toNat ^ (i % 9)))}"
    out := out.push s!"bounded {boundedLine part x.toUInt8} {conversions x (x % 20).toNat}"
  for s in ["héllo wörld", "ab", "€uro"] do out := out.push s!"text {textSharing (s ++ toString r.size)}"
  for s in numerals ++ ["1_", "_"] do out := out.push s!"literal {literalLine s}"
  for s in numerals do out := out.push s!"numeral {numeralLine s} {(sumNumbers (s ++ ", -5")).toOption}"
  for i in List.range 14 ++ [2 ^ 63, 2 ^ 70] do out := out.push s!"position {positionLine "añ€😀x" i}"
  for a in ["", "a", "ab", "b", "é", "😀"] do for b in ["", "a", "abc", "é"] do
    out := out.push s!"order {repr (compare a b)} {a.toSlice == b.toSlice} {hash a.toSlice} {hash ((a ++ "0123456789").drop 1)} {a.startsWith b} {repr (compare (a.drop 1) (b.drop 1))}"
  out := out.push s!"sharing {byteSharing (all.extract 0 5)} {byteSharing (bytesOf [])}"
  return out.toList

end Examples
