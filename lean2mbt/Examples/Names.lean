/-! # Names and other special cases

Functions, types and arguments whose names need care in MoonBit: words that are reserved there,
and different Lean names that are spelled the same after the translation. Also types with
universe levels, and constants that need each other. The expected values are checked here and
again in `api/names_test.mbt`. -/

namespace Names

def weigh (a a2 a' : Nat) : Nat := a + 2 * a2 + 3 * a'
#guard weigh 1 2 3 == 14

structure Triple where
  a : Nat
  a2 : Nat
  a' : Nat

def middle (x : Triple) : Nat := x.a2
#guard middle ⟨1, 2, 3⟩ == 2

/-- Fields called like the variables of the conversions. -/
structure Locals where
  v : UInt8
  o : Nat
  r : UInt64
  self : Bool

def rotate (x : Locals) : Locals := { v := x.r.toUInt8, o := x.v.toNat, r := x.o.toUInt64, self := !x.self }
#guard (rotate ⟨1, 2, 3, true⟩).o == 1

def bump (and : Nat) : Nat := and + 1
#guard bump 12 == 13

def Sub.init (n : Nat) : Nat := n + 2
#guard Sub.init 12 == 14

def Sub.main (n : Nat) : Nat := n + 3
#guard Sub.main 12 == 15

inductive Light where | red | red' | red2
  deriving BEq

def next : Light → Light | .red => .red' | .red' => .red2 | .red2 => .red
#guard next .red' == .red2

/-- Has the name of a MoonBit type that the generated code uses. -/
structure Array where
  size : Nat

def arrayIn (x : Array) : List Nat := [x.size]
#guard arrayIn ⟨4⟩ == [4]

def x (n : Nat) : Nat := n * 5
def l_x (n : Nat) : Nat := n + 1
#guard l_x (x 3) == 16

def leanFn_shadow (leanFn_shadow : Nat) : Nat := leanFn_shadow + 1
#guard leanFn_shadow 4 == 5

@[noinline] def cost : Nat := 1234
@[noinline] def cost.init (n : Nat) : Nat := n * 2
def mix (n : Nat) : Nat := cost + cost.init n
#guard mix 2 == 1238

@[noinline] def «two
words» (x : Nat) : Nat := x + 7
def multiline (n : Nat) : Nat := «two
words» n
#guard multiline 1 == 8

def keep8 (n : Int8) : Int8 := n
def keep16 (n : Int16) : Option Int16 := some n
def keep32 (n : Int32) : Int32 × Int32 := (n, n)
def keep64 (n : Int64) : Int64 := n
def keepSize (n : ISize) : List ISize := [n]

@[extern "names_sum"] opaque sumExt : Nat → Nat → Nat
@[export names_sum] def sumImpl (a b : Nat) : Nat := a + 2 * b
#guard sumImpl 11 3 == 17

@[noinline] partial def spin (x : Nat) : Nat := spin (x + 1)
def guardedLoop (b : Bool) : Nat := if b then spin 0 else 42
#guard guardedLoop false == 42

def proofAssert (proofLet : Nat) : Nat := proofLet + 1
#guard proofAssert 4 == 5

/-- The derived `Debug` of MoonBit uses a type of this name. -/
structure Repr where
  n : Nat

def bumpRepr (x : Repr) : Repr := ⟨x.n + 1⟩
#guard (bumpRepr ⟨4⟩).n == 5

/-! Constants that need each other, through an extern that is implemented in Lean. -/

@[extern "names_even"] opaque evenExt (n : Nat) : Nat
/-- Uses `evenExt 0`, which the compiler makes a constant. -/
def odd (n : Nat) : Nat := if n == 0 then evenExt 0 else evenExt (n - 1)
@[noinline] def base : Nat := evenExt 1000
@[export names_even] def even (n : Nat) : Nat :=
  if n == 0 then 42 else if n ≥ 1000 then n * 2 else if n == 7 then base else odd (n - 1)

/-! A bit in `Sort u` is data for `u = 1` and a proof for `u = 0`. -/

inductive Bit.{u} : Sort u where | zero | one

structure Tagged.{u} : Type u where
  ghost : Bit.{u}
  val : Nat

/-- Fine: a proof may leave Lean. The field `ghost` is left out. -/
def mkTagged (n : Nat) : Tagged.{0} := ⟨.one, n⟩

structure OnlyBit.{u} : Type u where
  bit : Bit.{u}

@[noinline] def mkOnlyBit (n : Nat) : OnlyBit.{0} := if n == 0 then ⟨.zero⟩ else ⟨.one⟩
@[noinline] def pairIt (x : OnlyBit.{0}) (n : Nat) : OnlyBit.{0} × Nat := (x, n + 1)
/-- Passes and returns proofs in variables of a scalar type. -/
def onlyBit (n : Nat) : Nat := (pairIt (mkOnlyBit n) n).2
#guard onlyBit 41 == 42
/-- Nothing is left of the structure, but it is still stored as a scalar. -/
def someBits (n : Nat) : List OnlyBit.{0} := [mkOnlyBit n, mkOnlyBit 1]

inductive BTree.{u} : Type u where | leaf | node (left : BTree) (value : Nat) (right : BTree)

def mirror : BTree.{0} → BTree.{0} | .leaf => .leaf | .node l v r => .node (mirror r) v (mirror l)

/-! Types with parameters that are values, predicates or propositions. -/

structure Bounded (hi : Nat) where
  val : Nat
  ok : val ≤ hi

def clamp (x : Nat) : Bounded 10 × Bounded 20 :=
  (⟨min x 10, Nat.min_le_right ..⟩, ⟨min x 20, Nat.min_le_right ..⟩)
#guard ((clamp 15).1.val, (clamp 15).2.val) == (10, 15)

structure Checked (α : Type) (p : α → Prop) where
  val : α
  ok : p val

def positive (n : Nat) : Checked Nat (· > 0) := ⟨n + 1, Nat.succ_pos n⟩
#guard (positive 4).val == 5

def fact (_n : Nat) : PLift (1 = 1) := ⟨rfl⟩

structure Run (light : Light) where
  steps : Nat

def advance (x : Run .red) : Run .red := ⟨x.steps + 1⟩
#guard (advance ⟨4⟩).steps == 5

end Names
