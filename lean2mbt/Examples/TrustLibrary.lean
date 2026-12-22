import Lean

/-! `dependencies` in `Lean2Mbt/Trust.lean` does not look for axioms inside of Lean's own library.
This checks that there is nothing to find: only unsafe code uses more than the three axioms of
the logic, apart from tricks of the compiler and of Lean's own metaprograms (`lcProof`). -/

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let mut other := #[]
  for (c, i) in env.constants.toList do
    if i matches .axiomInfo _ then continue
    let used := i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    for a in used do
      if [``propext, ``Classical.choice, ``Quot.sound].contains a then continue
      if (env.find? a matches some (.axiomInfo _)) && !(a == ``lcProof && (i.isUnsafe || (`Lean).isPrefixOf (privateToUserName c))) then
        other := other.push (c, a)
  unless other.isEmpty do throwError "{other}"
