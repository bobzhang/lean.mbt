import Lean

/-! # The supported Lean version

The translator reads internal data structures of the compiler, which change without notice. All
other files import this one, so that another version of Lean fails here, with an explanation. -/

open Lean

run_cmd do
  let supported := (include_str "../lean-toolchain").trimAscii.toString
  let version := (supported.splitOn ":").getLast!
  unless Lean.toolchain.endsWith (":" ++ version) do
    throwError "this version of lean2mbt only works with {supported}, but this is Lean {versionString}. \
      Put `{supported}` into the file `lean-toolchain` of your project."
