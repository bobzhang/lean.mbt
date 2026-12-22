/-! # Code that proofs do not cover

Everything here can be compiled, and in each case the translator has to say what is wrong. The
functions that start with `fine` must not be reported. -/

set_option warn.sorry false

namespace Trust

/-! ## Unfinished proofs -/

theorem unfinished (n : Nat) (h : n ≠ 0) : n - 1 < n / 2 + 1 := sorry

/-- Uses an unfinished proof directly. -/
def sorryInside (xs : Array Nat) : Nat := if h : xs.size ≠ 0 then xs[0]'(sorry) else 0

/-- Only terminates if the unfinished theorem is true, which it is not. -/
def sorryTermination (n : Nat) : Nat := if h : n = 0 then 0 else sorryTermination (n - 1) + 1
termination_by n
decreasing_by have := unfinished n h; omega

def helper (n : Nat) : { m : Nat // m > n } := ⟨n, sorry⟩
/-- The proof is missing in a function that it calls. -/
def sorryBelow (n : Nat) : Nat := (helper n).val

/-- Any proof is missing in the type of the result. -/
inductive Weird where
  | mk (n : Nat) (h : n < 5 → (sorry : Prop))
def sorryType (_ : Nat) : Option Weird := none

/-- The function is fine, but a theorem about it is not finished. -/
def claimed (n : Nat) : Nat := n + 1
theorem claimed_wrong (n : Nat) : claimed n = n := sorry
theorem claimed_right (n : Nat) : claimed n = n + 1 := rfl

/-! ## Replacements -/

def sameImpl (n : Nat) : Nat := n + 1
@[implemented_by sameImpl] def same (n : Nat) : Nat := n
def replaced (n : Nat) : Nat := same n
theorem replaced_eq (n : Nat) : replaced n = n := rfl

def sorryImpl (xs : Array Nat) : Nat := xs[0]'(sorry)
@[implemented_by sorryImpl] def first (xs : Array Nat) : Nat := xs[0]!
/-- The unfinished proof is only in the replacement. -/
def sorryReplacement (xs : Array Nat) : Nat := first xs

def quickImpl (n : Nat) : Nat := n + 2
def quick (n : Nat) : Nat := n
@[csimp] theorem quick_eq : @quick = @quickImpl := sorry
def viaSame (n : Nat) : Nat := same n
def direct (n : Nat) : Nat := n
@[csimp] theorem direct_eq : @direct = @viaSame := rfl
/-- A proved replacement leads to one without a proof. -/
def replacedTwice (n : Nat) : Nat := direct n

/-- The replacement needs a proof, but it is not finished. -/
def replacedUnfinished (n : Nat) : Nat := quick n

def slow : Nat → Nat | 0 => 0 | n + 1 => slow n + 1
def fast (n : Nat) : Nat := n
@[csimp] theorem slow_eq : @slow = @fast := by
  funext n; induction n with | zero => rfl | succ n h => simp [slow, h, fast]
def fineReplacement (n : Nat) : Nat := slow n

@[export trust_exported] def exportedImpl (n : Nat) : Nat := n + 3
@[extern "trust_exported"] def viaExtern (n : Nat) : Nat := n
def replacedByExtern (n : Nat) : Nat := viaExtern n

@[extern "lean_nat_mul"] def ownAdd (a b : Nat) : Nat := a + b
def replacedByRuntime (a b : Nat) : Nat := ownAdd a b

def localImpl (n : Nat) : Nat := (List.range n).foldl (· + ·) 7
def localDef (n : Nat) : Nat := n
theorem localDef_eq : @localDef = @localImpl := sorry
section
attribute [local csimp] localDef_eq
/-- The attribute is gone when the translator looks at this. -/
def replacedLocally (n : Nat) : Nat := localDef n
end

@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[inline] def inlineImpl (n k : Nat) : Nat := twice (fun x => x * 3 + k) n
def inlineDef (n k : Nat) : Nat := twice (fun x => x + 3 + k) n
theorem inlineDef_eq : @inlineDef = @inlineImpl := sorry
section
attribute [local csimp] inlineDef_eq
/-- Only a lambda of the replacement is left in the code. -/
def replacedInline (n k : Nat) : Nat := inlineDef n k
end

/-! ## Nothing to prove -/

partial def collatz (n : Nat) : Nat :=
  if n ≤ 1 then 0 else collatz (if n % 2 = 0 then n / 2 else 3 * n + 1) + 1
def usesPartial (n : Nat) : Nat := collatz n
/-- What the kernel sees of a partial function does not contain its body, so not this proof either. -/
partial def sorryPartial (xs : Array Nat) (n : Nat) : Nat :=
  if n > 100 then 0 else xs[n]'(sorry) + sorryPartial xs (n + 1)
unsafe def isUnsafe (n : Nat) : Nat := n

/-! ## Axioms -/

axiom magic (n : Nat) : n < 10
def usesAxiom (n : Nat) : Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9][n]'(magic n)
def native (n : Nat) : Nat := n * 2
-- Allowed here so that the translator has such an axiom to report.
set_option trustEvalAsAxioms true in
theorem native_eq : native 1000 = 2000 := by native_decide

/-! ## Nothing wrong -/

/-- Uses many functions of Lean's library that are replaced by unsafe ones. -/
def fineLibrary (xs : List Nat) : Nat :=
  (xs.toArray.map (· + 1) |>.qsort (· < ·) |>.foldl (· + ·) 0) + (xs.mergeSort.length)
theorem fineLibrary_nil : fineLibrary [] = fineLibrary [] := by simp

/-- Its termination needs a proof. -/
def fineRecursion (n : Nat) : Nat := if h : n = 0 then 0 else fineRecursion (n / 2) + 1
termination_by n
decreasing_by omega
theorem fineRecursion_zero : fineRecursion 0 = 0 := by unfold fineRecursion; simp

mutual
def fineEven : Nat → Bool | 0 => true | n + 1 => fineOdd n
def fineOdd : Nat → Bool | 0 => false | n + 1 => fineEven n
end

mutual
/-- Calls the other one at a smaller number, which needs a proof. -/
def fineThis (n : Nat) : Nat := if h : n < 2 then n else fineThat (n / 2) + 1
termination_by n
def fineThat (n : Nat) : Nat := if h : n < 3 then n else fineThis (n / 3) + 2
termination_by n
end

def fineLoop (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := go i s
  return s
where go (i s : Nat) : Nat := match i with | 0 => s | i + 1 => go i (s + 1)

def constantly (n k : Nat) : Nat := twice (fun _ => k) n
/-- Lean compiles the lambda only once, and names it after the function above. -/
def fineShared (a n k : Nat) : Nat := twice (fun _ => k) (n + a)

def fineFixpoint (n : Nat) : Option Nat := do
  if n = 1 then return 0 else return (← fineFixpoint (n / 2)) + 1
partial_fixpoint

structure Shape where
  sides : List Nat
  name : String
  deriving BEq, Hashable, Repr, Ord, DecidableEq
def fineDerived (s t : Shape) : Bool := s == t || toString (repr s) == "" || (compare s.name t.name).isLT

end Trust
