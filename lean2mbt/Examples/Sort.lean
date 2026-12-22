/-! # A verified sort -/

namespace Examples

/-- Inserts `x` into a sorted list. -/
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

/-- Sorts a list of numbers. -/
def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (insertionSort xs)

theorem insert_perm (x : Nat) (xs : List Nat) : (insert x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insert
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)

/-- The result has the same elements as the input. -/
theorem insertionSort_perm (xs : List Nat) : (insertionSort xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insert_perm x _).trans (ih.cons x)

theorem insert_sorted (x : Nat) (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (insert x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    have ⟨hy, hys⟩ := List.pairwise_cons.mp h
    unfold insert
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h⟩
      cases hz with
      | head => exact hxy
      | tail _ hz => exact Nat.le_trans hxy (hy z hz)
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hys⟩
      cases (insert_perm x ys).mem_iff.mp hz with
      | head => omega
      | tail _ hz => exact hy z hz

/-- The result is sorted. -/
theorem insertionSort_sorted (xs : List Nat) : (insertionSort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact insert_sorted x _ ih

/-- Sorts an array in place when nothing else refers to it. -/
def sortWords (xs : Array UInt64) : Array UInt64 := xs.qsort (· < ·)

end Examples
