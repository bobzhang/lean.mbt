import Lean2Mbt.Runtime
import Lean2Mbt.Trust
import Lean2Mbt.Types

/-! # Whole modules -/

open Lean Meta Lean.IR

namespace Lean2Mbt

/-- The MoonBit source for `roots` and everything they call, and what the proofs do not cover.
Code that depends on `sorry` is only accepted with `allowSorry`. -/
def translate (roots : Array Name) (allowSorry := false) (limited := false) : MetaM (String × Array String) := do
  let env ← getEnv
  let externs := { primitives, exported := exportedFunctions env }
  let ((), c) := (do for r in roots do collect env externs r r : StateM Collected Unit).run {}
  unless c.missing.isEmpty do
    throwError "can not translate:\n  {"\n  ".intercalate c.missing.toList}"
  let trust := examine env roots (c.order.map (·.name))
  unless trust.unfinished.isEmpty || allowSorry do
    throwError "the proofs are not finished:\n  {"\n  ".intercalate trust.unfinished.toList}\n\
      Finish them, or pass --allow-sorry to translate the functions anyway."
  let notes := trust.unfinished ++ trust.notes
  let c := findLazy c
  let c := if limited then limitDepth c else c
  let act : TypesM (Array String) := do
    let mut out := #[]
    let mut names : Std.HashSet String := {}
    for r in roots do
      let some d := c.decls[r]? | throwError "{r} was not collected"
      if names.contains (snake r) then throwError "two functions would both be called `{snake r}`"
      names := names.insert (snake r)
      out := out ++ (← wrapper c r d)
    return out
  let (wrappers, types) ← act.run { limited }
  let mut body := #[]
  for d in c.order do body := body ++ (← ofExcept (emitDecl c d))
  let header := #[marker, s!"// Roots: {commas (roots.map oneLine)}"] ++
    (if notes.isEmpty then #[] else #["//", "// Not covered by proofs:"] ++ notes.map (s!"// - {oneLineText ·}")) ++ #["", "///|",
    s!"let leanRuntime : Unit = @rt.{runtimeVersion}", "", "///|", "pub using @rt {type CallError}", ""]
  return ("\n".intercalate (header ++ types.lines ++ wrappers ++ body).toList, notes)

end Lean2Mbt
