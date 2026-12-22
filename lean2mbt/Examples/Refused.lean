import Init.Data.Nat.BigRuntime
import Std.Data.HashMap
import Examples.Names

/-! Functions that `lean2mbt` must refuse, because their wrappers would let a caller break a
proof or because a feature is missing. `test.sh` checks the reasons. -/

namespace Refused

structure Percent where
  value : Nat
  ok : value ≤ 100

def takesProof (n : Nat) (_ : n > 0) : Nat := 100 / n
def takesFin (i : Fin 3) : Nat := i.val
def takesInvariant (p : Percent) : Nat := p.value
def takesInvariantInside (ps : List (Nat × Percent)) : Nat := ps.length
def takesLevelZero (x : Names.Tagged.{0}) : Nat := x.val
def takesBounded (x : Names.Bounded 10) : Nat := x.val
def takesFunction (f : Nat → Nat) : Nat := f 1
def takesThunk (t : Thunk Nat) : Nat := t.get
def polymorphic {α : Type} (xs : List α) : Nat := xs.length
def universe_polymorphic.{u} {α : Type u} (xs : List α) : Nat := xs.length
noncomputable def noCode : Nat := Classical.choice ⟨1⟩
def usesIO : IO Unit := IO.println "hi"
def usesFloat32 (x : Float32) : Float32 := x
unsafe def usesNativeNumbers (a b : Nat) : Nat := Lean.Runtime.natLog2 (a + b)
def usesMap (m : Std.HashMap Nat Nat) : Nat := m.size

end Refused

namespace Refused

mutual
inductive Outer where
  | mk (inner : Option Inner) (percent : Percent)
inductive Inner where
  | mk (outer : List Outer)
end

/-- Fine on its own: a proof may leave Lean. -/
def returnsOuter (n : Nat) : Outer := .mk (some (.mk [])) ⟨min n 100, Nat.min_le_right ..⟩
/-- To be refused also when `Outer` was translated before. -/
def takesInner : Inner → Nat | .mk o => o.length

end Refused
