module

/-! The same for a file that uses the module system, which hides proofs and definitions from
importing files. The translator has to see them nevertheless. -/

set_option warn.sorry false

namespace TrustModule

theorem hidden (n : Nat) : n < n + 0 := sorry
def hiddenHelper (n : Nat) : { m : Nat // m > n } := ⟨n, hidden n⟩
public def sorryHidden (n : Nat) : Nat := (hiddenHelper n).val

def hiddenImpl (n : Nat) : Nat := n + 1
@[implemented_by hiddenImpl] def hiddenDef (n : Nat) : Nat := n
public def replacedHidden (n : Nat) : Nat := hiddenDef n

public def fineHidden (n : Nat) : Nat := n + 5
public theorem fineHidden_eq (n : Nat) : fineHidden n = n + 5 := by simp [fineHidden]

end TrustModule
