// A port of the Lean 4 kernel (type checker) to MoonBit.
// Upstream reference sources live in .repos/lean (shallow clone of leanprover/lean4).

name = "bobzhang/lean"

version = "0.1.0"

readme = "README.md"

repository = "https://github.com/bobzhang/lean.mbt"

license = "Apache-2.0"

keywords = [ "lean", "type-theory", "kernel", "proof-checker" ]

preferred_target = "wasm-gc"

description = "Lean 4 kernel type checker ported to MoonBit"

import {
  "moonbitlang/x@0.5.10",
}
