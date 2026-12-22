import Lean2Mbt

open Lean

def usage := "usage: lean2mbt [--runtime DIR] [--runtime-package PACKAGE] --out DIR MODULE FUNCTION...

Translates Lean functions and everything they call into a MoonBit package.
Build MODULE with `lake build` first. DIR holds the source of the runtime PACKAGE, which is
needed only for a runtime other than `runtime`."

def pkg (runtime : String) := s!"import \{
  \"{runtime}\" @rt,
}

warnings = \"-a\"
"

structure CliArgs where
  runtime : String := "runtime"
  package : String := "bobzhang/lean/lean2mbt/runtime"
  out : Option String := none
  rest : Array String := #[]

unsafe def main (args : List String) : IO UInt32 := do
  let rec go (o : CliArgs) : List String → CliArgs
    | "--runtime" :: d :: xs => go { o with runtime := d } xs
    | "--runtime-package" :: p :: xs => go { o with package := p } xs
    | "--out" :: d :: xs => go { o with out := some d } xs
    | x :: xs => go { o with rest := o.rest.push x } xs
    | [] => o
  let { runtime, package, out := some out, rest } := go {} args
    | IO.eprintln usage; return 2
  if rest.any (·.startsWith "--") then IO.eprintln usage; return 2
  let mod :: fns@(_ :: _) := rest.toList
    | IO.eprintln usage; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  try
    let primitives ← Lean2Mbt.readPrimitives runtime
    let env ← importModules #[{ module := mod.toName }] {} (loadExts := true)
    let ctx := { fileName := "<lean2mbt>", fileMap := default, maxHeartbeats := 0 }
    let roots := (fns.map String.toName).toArray
    let (text, _, _) ← (Lean2Mbt.translate primitives roots).toIO ctx { env }
    IO.FS.createDirAll out
    IO.FS.writeFile (System.FilePath.mk out / "generated.mbt") text
    IO.FS.writeFile (System.FilePath.mk out / "moon.pkg") (pkg package)
    return 0
  catch e =>
    IO.eprintln s!"lean2mbt: {e}"
    return 1
