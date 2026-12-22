# lean2mbt

A prototype that translates Lean 4 functions to MoonBit. You write and prove a function in
Lean, and get a MoonBit package with ordinary MoonBit types and no dependency on Lean:

```lean
/-- Sorts a list of numbers. -/
def insertionSort : List Nat → List Nat := ...

theorem insertionSort_perm (xs) : (insertionSort xs).Perm xs := ...
theorem insertionSort_sorted (xs) : (insertionSort xs).Pairwise (· ≤ ·) := ...
```

```moonbit
@generated.insertion_sort([3N, 1N, 2N]) // [1N, 2N, 3N]
```

The [web demo](https://bobzhang.github.io/lean.mbt/) runs three programs that were proved correct in
Lean in the browser, as WebAssembly GC. The [regex tester](https://bobzhang.github.io/lean.mbt/regex.html)
runs [lean-regex](https://github.com/pandaman64/lean-regex), an existing Lean project of 4,800 lines
that others have written and proved.

## Use

Your Lean project has to use exactly the Lean version in [`lean-toolchain`](lean-toolchain), and
`moon` has to be installed. Add this to its `lakefile.toml`:

```toml
[[require]]
name = "lean2mbt"
git = "https://github.com/bobzhang/lean.mbt"
rev = "v0.2.0"
subDir = "lean2mbt"
```

Then translate functions into a package of any MoonBit module, a directory with a `moon.mod`:

```sh
lake exe lean2mbt --out path/to/module/verified MyModule myFunction otherFunction
```

This builds `MyModule`, and writes two packages: `verified` with the functions, and
`lean2mbt_runtime`, which all translated packages of the module share. Import `verified` in a
`moon.pkg` like any other package. Commit both, or generate them in your build; MoonBit alone can
compile them. Do not edit them, not even their `moon.pkg`: the next run overwrites both, but never
files that it has not written.

A function raises `CallError` if MoonBit has values for its arguments that Lean does not have: a
negative `Nat`, an `Int8` out of range, or a `String` or `Char` with an unpaired surrogate.
Functions without such arguments do not raise anything.

```moonbit
try {
  println(@verified.insertion_sort(numbers))
} catch {
  InvalidArgument(message) => println("bad input: \{message}")
  TooDeep => println("too deep") // only with --limit-depth, see below
}
```

After an update of lean2mbt, translate all your packages again. One that needs another version of
the runtime does not compile, and the error names `version_...`. To keep the runtime somewhere
else, pass `--runtime-package PACKAGE`; then only the functions are written.

Everything the functions call is translated too, including code from `Init` and `Std`. If
something can not be translated, nothing is written and the message names it and its user.

Names change to MoonBit's style: `insertionSort` becomes `insertion_sort`, without its namespace.
A parameter, field or constructor whose name is then taken gets a number (`a'` next to `a`
becomes `a2`), a reserved word gets a `_`, and a type that MoonBit already has gets the prefix
`Lean`. The parameters of a type become part of its name: `Bounded 10` becomes `Bounded10`. Two
functions or two types with the same name are refused.

## Deep recursion

Recursion that does not become a loop uses the stack, and a stack overflow ends the program, or
the whole WebAssembly instance. If the input is not under your control, translate with
`--limit-depth`. The call then raises `TooDeep` instead, and later calls work as usual. This also
covers arguments and results that are nested deeply.

The limit is an estimate: every function on the stack counts as much as it has variables, and
the sum has to stay below `@lean2mbt_runtime.max_depth`. The default is cautious. It leaves at
least half of the usual stack free (Node.js, `moonrun`, and 8 MB for native code), and allows
about 1,400 calls of `parity`, lists of 900 numbers in `insertion_sort`, and expressions of
depth 300 in `eval` on wasm, wasm-gc and js, and much more on native. Change `max_depth` if your
stack has another size, and test it with input that is too deep: other engines, and threads with
a small stack, may need a lower limit.

It costs up to 10% of the speed in the benchmarks below, and a deep recursion needs more stack.

## Development

Run these in this directory.

```sh
./examples.sh       # builds the examples and translates them into generated*/
./test.sh           # compares them with native Lean on native, wasm-gc, js and wasm
./install_test.sh   # uses the translator from a new project; also part of test.sh
```

The web demo is in `demo/`, and its programs and proofs are in `Examples/Web.lean`. The regex engine is
a Lean project of its own in `regex/`, with a copy of lean-regex in `regex/vendor`. After a change
run `regex/translate.sh`; `regex/test.sh` compares it with native Lean, and CI runs that too. This builds the
pages and tests them, with Node.js 24 or newer; every push to `main` publishes them:

```sh
node demo/build.mjs ../_build/site && node demo/test.mjs ../_build/site
python3 -m http.server --directory ../_build/site
```

CI runs `test.sh` on Linux and macOS for every push, with one more seed that changes each time.
To repeat a failure, pass the seeds that its log shows. The MoonBit version is fixed in
`.github/workflows/ci.yml`; a weekly run uses the newest one.

## How it works

- `Lean2Mbt/Emit.lean` reads the compiler's last intermediate form, in which types and proofs
  are erased and reference counts are explicit, and writes one MoonBit function per
  declaration. Join points and self tail calls become labelled loops. Constants that the
  compiler moved out of a function are evaluated on first use, others when the program starts,
  as in native Lean. The exception is a constant that depends on itself through an `@[extern]`
  that is implemented in Lean: it is evaluated on first use too.
- `Lean2Mbt/Types.lean` writes the public wrappers. Lean structures and inductive types become
  MoonBit structs and enums; `Nat` and `Int` become `BigInt`, `List` and `Array` become
  `Array`, `ByteArray` becomes `Bytes`, `Except e a` becomes `Result[a, e]`, `Int32` stays
  `Int32`. MoonBit has no `Int8`, so that is an `Int` which has to be in range.
- `runtime/` implements the primitives under their C names. It keeps Lean's reference counts,
  because they decide when an array may be updated in place. MoonBit reclaims the memory. An
  object that is used after its count reached zero aborts the program. The translator contains
  these files (`Lean2Mbt/Runtime.lean`) and writes them as one. Whoever changes them in a way
  that older generated code would notice has to rename the version in `runtime/version.mbt`.

## What is proved and what is trusted

The theorems are about the Lean source. The translator, the runtime, the Lean compiler up to
its last intermediate form, and the MoonBit compiler are trusted. `test.sh` tests the first two
by comparing about 24,000 lines of output with native Lean on each backend. Two
other models, Codex (`gpt-6.3-astra`) and Gemini Carbon, also reviewed both; `Examples/Names.lean`
and parts of `Examples/Report.lean` are the bugs they found.

The code that runs is not always the definition that a theorem is about. So `lean2mbt` examines
the functions, everything they call, and the proofs that these depend on:

- It **refuses** functions that depend on an unfinished proof (`sorry`), wherever it is. While you
  are still working on it, `--allow-sorry` turns this into a report.
- It **reports** what the proofs do not cover: functions that `@[implemented_by]` or `@[extern]`
  replaces, `partial` and `unsafe` functions, axioms, `native_decide`, and theorems about the
  translated functions, in the same project, that are not finished. The report is printed, and is
  also at the top of the generated file, where a change shows up in a review.

It does not report the replacements in Lean's own library, such as those of `Array.map`, which
every compiled Lean program relies on. It can not know whether a theorem says what you want, or
whether there is one at all. It also believes that the compiled files are what Lean's kernel has
accepted; `lake check` verifies that.

A proof can leave Lean but not enter it: a function is refused if an argument is a proof or
contains one (`Fin n`, a subtype, a structure with an invariant), because a MoonBit caller
could claim anything.

## Limits

- **Deep recursion uses the stack**, see above for how to limit it. Only self tail calls become loops. Functions that call
  each other in tail position do not: `parity 10000` overflows the stack on js and wasm,
  `parity 100000` on wasm-gc, `parity 1000000` on native. `insertion_sort`, which is not tail
  recursive, handles 50,000 elements on native, 10,000 on wasm and wasm-gc, and 1,000 on js.
  (These are the sizes that were tried, not exact limits.)
- Not supported: `IO`, tasks, `Float32`, `ByteArray` literals, functions, thunks and maps as arguments,
  polymorphic functions (translate an instance), `[init]` declarations, and `Float.erf`,
  `erfc`, `gamma` and `exp2`.
- `sin`, `exp`, `pow` and the other functions of the C library can differ from native Lean in the
  last digits (by up to 3 units in the last place in 2,000 samples). All other `Float`
  operations give the same bits.
- **Every call converts its arguments and result completely.** Calling `insert_key` in a loop from
  MoonBit copies the whole tree each time, which takes quadratic time. Write the loop in Lean
  and translate that.
- Native Lean stores big numbers as byte arrays and has Lean code that relies on it. Here they are
  `BigInt`s, so functions of `Lean.Runtime` are refused.
- `panic!` prints its message to stderr and continues with the default value, as in Lean. On
  wasm-gc the message goes to stdout, because MoonBit has no stderr there. Set `on_panic` in
  the runtime to change that.
- Numbers that need more memory than there is, such as `1 <<< (1 <<< 40)`, end the program, as in
  native Lean. `--limit-depth` does not change that.
- On js, numbers of about 2^30 bits and more exceed the engine's `BigInt` and end the program.
- An array capacity that Lean could not allocate is ignored instead of ending the program.
- `USize` has 64 bits on every backend.
- The translator depends on compiler internals and is tied to the toolchain in
  `lean-toolchain`.

## Speed

Medians of five runs on an Apple silicon Mac, 2026-12-22. Conversions at the boundary are
included. `bench` sorts 300,000 words in place and fills a hash map, `tree` inserts 300,000
keys into a red-black tree, `sort` runs `insertionSort` on 3,000 numbers.

|         | native Lean | native | wasm-gc |     js |   wasm |
| ------- | ----------: | -----: | ------: | -----: | -----: |
| `bench` |       38 ms | 205 ms |  202 ms | 678 ms | 575 ms |
| `tree`  |      182 ms | 746 ms |  788 ms | 2.18 s | 1.45 s |
| `sort`  |       19 ms |  51 ms |   57 ms |  90 ms |  92 ms |

Every small number and constructor is a MoonBit object, where Lean stores small numbers in the
pointer. That is the main cost left.

## Acknowledgements

The runtime follows `lean.h` and the emitter follows `EmitC.lean`, both from
[Lean 4](https://github.com/leanprover/lean4) (Apache-2.0). Keeping reference counts on a
garbage-collected target, and checking against native Lean, follow
[leanfran](https://github.com/conao3/lean-leanfran),
[leanfran-emela](https://github.com/Allianaab2m/leanfran-emela) and
[lean2js](https://github.com/salikh/lean2js).
