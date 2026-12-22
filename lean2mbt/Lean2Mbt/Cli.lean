import Lean2Mbt

open Lean System

namespace Lean2Mbt

def usage := "usage: lean2mbt [--allow-sorry] [--limit-depth] [--runtime-package PACKAGE] --out DIR MODULE FUNCTION...

Translates Lean functions and everything they call into the MoonBit package DIR, which has to
be inside a MoonBit module. `lake exe lean2mbt` builds MODULE first.

The generated code needs a runtime. By default it is written into the package
`lean2mbt_runtime` of the same module. With --runtime-package nothing is written, and the
generated code imports PACKAGE, which has to contain the same version of the runtime.

Functions that depend on `sorry` are refused, unless --allow-sorry is given. Other places where
the code is not covered by proofs are printed, and listed at the top of the generated file.

With --limit-depth a recursion that is too deep for the stack raises an error. Without it the
program stops. The code is a little slower and needs more stack."

structure CliArgs where
  package : Option String := none
  out : Option String := none
  allowSorry : Bool := false
  limited : Bool := false
  rest : Array String := #[]

/-- The value of `key` in a `moon.mod`, which is written `key = "value"` or, inside of
`options(...)`, `key: "value"`. -/
def moonModValue? (source key : String) : Option String := do
  for l in source.splitOn "\n" do
    let l := l.trimAscii.toString
    if l.startsWith "//" then continue
    -- The key starts a line or follows a separator.
    for part in (l.splitOn "(").flatMap (·.splitOn ",") do
      let part := part.trimAscii.toString
      if part.startsWith key then
        let rest := (part.drop key.length).trimAscii.toString
        if rest.startsWith "=" || rest.startsWith ":" then
          if let _ :: v :: _ := rest.splitOn "\"" then return v
  none

/-- A MoonBit module: its name and the directory of its packages. -/
structure MoonModule where
  name : String
  packages : FilePath

/-- `p` relative to the root, also if its last parts do not exist. -/
partial def existingPath (p : FilePath) : IO FilePath := do
  if ← p.pathExists then IO.FS.realPath p
  else match p.parent, p.fileName with
    | some d, some f => return (← existingPath (if d.toString.isEmpty then "." else d)) / f
    | _, _ => return (← IO.currentDir) / p

/-- The MoonBit module that `dir`, which need not exist yet, is in. -/
partial def findModule (dir : FilePath) : IO MoonModule := do
  let rec up (d : FilePath) : IO MoonModule := do
    let file := d / "moon.mod"
    if ← file.pathExists then
      let source ← IO.FS.readFile file
      let some name := moonModValue? source "name" | throw <| IO.userError s!"{file} has no name"
      return { name, packages := match moonModValue? source "source" with | some s => d / s | none => d }
    match d.parent with
    | some p => up p
    | none => throw <| IO.userError s!"{dir} is not inside a MoonBit module: there is no moon.mod above it. \
        Create one with `moon new`, or name the package of the runtime with --runtime-package."
  up (← existingPath dir)

/-- The files of one generated package. -/
structure Package where
  dir : FilePath
  /-- The name of its only source file. -/
  file : String
  source : String
  moonPkg : String

/-- Fails if writing `p` would destroy something that this program has not written. -/
def Package.check (p : Package) : IO Unit := do
  let source := p.dir / p.file
  let ours ← if ← source.pathExists then
      if ← source.isDir then pure false else pure ((← IO.FS.readFile source).startsWith marker)
    else pure false
  if !ours then
    for f in [source, p.dir / "moon.pkg"] do
      if ← f.pathExists then
        throw <| IO.userError s!"{f} was not written by lean2mbt. Choose another directory, or delete it."

/-- Writes all files next to their destination before it replaces any. -/
def writePackages (ps : Array Package) : IO Unit := do
  for p in ps do p.check
  let files := ps.flatMap fun p => #[(p.dir / p.file, p.source), (p.dir / "moon.pkg", p.moonPkg)]
  for p in ps do IO.FS.createDirAll p.dir
  let temporary (f : FilePath) : FilePath := f.toString ++ ".tmp"
  try
    for (f, text) in files do IO.FS.writeFile (temporary f) text
    for (f, _) in files do IO.FS.rename (temporary f) f
  catch e =>
    for (f, _) in files do
      if ← (temporary f).pathExists then IO.FS.removeFile (temporary f)
    throw e

/-- Under `lake exe`, builds `mod`, as the translator would otherwise read the result of an earlier
build. The modules of Lean itself need no build. -/
def build (mod : String) : IO Unit := do
  let some lake ← IO.getEnv "LAKE" | return
  if ["Init", "Std", "Lean", "Lake"].contains (mod.splitOn ".").head! then return
  let r ← IO.Process.output { cmd := lake, args := #["build", "+" ++ mod] }
  if r.exitCode != 0 then
    throw <| IO.userError s!"can not build {mod}\n{r.stdout}{r.stderr}"

/-- Formats a package, so that `moon fmt --check` accepts it. Without `moon` it is still valid. -/
def format (dir : FilePath) : IO Unit := do
  try discard <| IO.Process.output { cmd := "moon", args := #["fmt", "."], cwd := dir }
  catch _ => pure ()

unsafe def run (args : List String) : IO UInt32 := do
  let rec go (o : CliArgs) : List String → CliArgs
    | "--runtime-package" :: p :: xs => go { o with package := some p } xs
    | "--allow-sorry" :: xs => go { o with allowSorry := true } xs
    | "--limit-depth" :: xs => go { o with limited := true } xs
    | "--out" :: d :: xs => go { o with out := some d } xs
    | x :: xs => go { o with rest := o.rest.push x } xs
    | [] => o
  let { package, out := some out, allowSorry, limited, rest } := go {} args
    | IO.eprintln usage; return 2
  if rest.any (·.startsWith "--") then IO.eprintln usage; return 2
  let mod :: fns@(_ :: _) := rest.toList
    | IO.eprintln usage; return 2
  try
    build mod
    let (runtime, package) ← match package with
      | some p => pure (#[], p)
      | none => do
        let m ← findModule out
        pure (#[({ dir := m.packages / "lean2mbt_runtime", file := "runtime.mbt", source := runtimeSource,
                   moonPkg := runtimePackage } : Package)], m.name ++ "/lean2mbt_runtime")
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := mod.toName }] {} (loadExts := true)
    let ctx := { fileName := "<lean2mbt>", fileMap := default, maxHeartbeats := 0 }
    let ((source, notes), _, _) ← (translate (fns.map String.toName).toArray allowSorry limited).toIO ctx { env }
    let moonPkg := s!"import \{\n  \"{package}\" @rt,\n}\n\nwarnings = \"-a\"\n"
    for r in runtime do
      if (← existingPath r.dir) == (← existingPath out) then
        throw <| IO.userError s!"{out} is the directory of the runtime. Choose another one."
    writePackages (runtime.push { dir := out, file := "generated.mbt", source, moonPkg })
    format out
    for n in notes do IO.eprintln s!"lean2mbt: not covered by proofs: {n}"
    return 0
  catch e =>
    IO.eprintln s!"lean2mbt: {e}"
    return 1

end Lean2Mbt

unsafe def main (args : List String) : IO UInt32 := Lean2Mbt.run args
