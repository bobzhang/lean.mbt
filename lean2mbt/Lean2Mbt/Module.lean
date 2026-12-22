import Lean2Mbt.Runtime
import Lean2Mbt.Types

/-! # Whole modules -/

open Lean Meta Lean.IR

namespace Lean2Mbt

/-- The MoonBit source for `roots` and everything they call. -/
def translate (roots : Array Name) : MetaM String := do
  let env ← getEnv
  let externs := { primitives, exported := exportedFunctions env }
  let ((), c) := (do for r in roots do collect env externs r r : StateM Collected Unit).run {}
  unless c.missing.isEmpty do
    throwError "can not translate:\n  {"\n  ".intercalate c.missing.toList}"
  let c := findLazy c
  let act : TypesM (Array String) := do
    let mut out := #[]
    let mut names : Std.HashSet String := {}
    for r in roots do
      let some d := c.decls[r]? | throwError "{r} was not collected"
      if names.contains (snake r) then throwError "two functions would both be called `{snake r}`"
      names := names.insert (snake r)
      out := out ++ (← wrapper c r d)
    return out
  let (wrappers, types) ← act.run {}
  let mut body := #[]
  for d in c.order do body := body ++ (← ofExcept (emitDecl c d))
  let header := #[marker, s!"// Roots: {commas (roots.map oneLine)}", "", "///|",
    s!"let leanRuntime : Unit = @rt.{runtimeVersion}", ""]
  return "\n".intercalate (header ++ types.lines ++ wrappers ++ body).toList

end Lean2Mbt
