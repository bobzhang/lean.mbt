# lean.mbt roadmap

Goal: an independent Lean 4 **kernel** (type checker) in MoonBit that can
re-check environments exported from real Lean, on wasm-gc / js / native.

A full port of Lean (elaborator, tactics, compiler, Lake: ~815k lines of Lean)
is out of scope. The kernel is ~8k lines of C++ in `src/kernel` plus a few
pieces it calls back into Lean for (universe normalization, `Expr` data).

Upstream reference: `.repos/lean` (shallow clone of `leanprover/lean4`).

## Steps

| # | Step | Upstream source | Status |
|---|------|-----------------|--------|
| 1 | `Name` | `Init/Prelude.lean`, `Lean/Data/Name.lean` (`cmp`) | done |
| 2 | `Level`: constructors, `==`, `mk_max`/`mk_imax`, `instantiate` | `kernel/level.{h,cpp}` | done |
| 3 | Level normalization, `is_equivalent`, `is_geq` | `Lean/Level.lean` (`normalize`, `Canonical`, `isEquiv`, `geq`) | done |
| 4 | `Expr` + cached data (hash, loose bvar range, flags) | `kernel/expr.{h,cpp}`, `Lean/Expr.lean` | done |
| 5 | `instantiate`, `abstract`, `lift/lower_loose_bvars`, `instantiate_lparams` | `kernel/instantiate.cpp`, `abstract.cpp`, `replace_fn.cpp` | done |
| 6 | Declarations, `Environment`, `LocalCtx` | `kernel/declaration.*`, `environment.*`, `local_ctx.*` | done |
| 7 | Type checker: `infer_type`, `whnf`, `is_def_eq`, lazy delta, eta, Nat/String/ByteArray literal extensions | `kernel/type_checker.cpp`, `expr_eq_fn.cpp` | done |
| 8 | Quotients | `kernel/quot.cpp` | done |
| 9 | Inductive types: checks, recursor generation, nested/mutual | `kernel/inductive.cpp` | done |
| 10 | Export-format parser (NDJSON) + replay + CLI checker | `src/LeanExport/Parse.lean`, `src/Lean/Replay.lean`, `src/LeanChecker.lean` | done |
| 11 | Test against real exports (`Init`, `Std`, `Lean`, then Mathlib) | `leanexport`, `leanchecker` | `Init`/`Std`/`Lean` accepted; Mathlib pending |

## Deliberate differences from upstream

- Hashes are not bit-compatible with Lean's (`mixHash`, string hash). They only
  need to be internally consistent; nothing here reads Lean's cached hashes.
- `Nat` fields that are always small in practice (binder indices, level
  offsets, depths) are `Int`. Nat **literals** use `BigInt`.
- MoonBit's `String` ordering is length-first; Lean's is lexicographic by code
  point. `Name` comparison therefore uses its own string comparison.
- No pointer identity in MoonBit: every `Expr` carries a unique 64-bit `id`,
  used as the key of the caches upstream keys on pointers (`expr_eq_fn`,
  `replace_fn`, `for_each_fn`). Those caches cannot ask whether a node is
  shared, so they start memoising after a fixed number of visits instead.
- `Expr` is one enum whose constructors all start with the cached data
  (`id`, `h`, `lbr`, `depth`, `flags`); read it with the methods of the same
  name. Patterns may omit those labelled fields (`App(f, a)`); packages that
  match on `Expr` turn off the `missing_pattern_arguments` warning.
- The local context is a mutable map that only grows, instead of a persistent
  map saved and restored with `flet`; free variable names are globally unique.
- `Environment` is a persistent hash map, so `add` returns a new environment.
- No diagnostics, interruption checks or `Name.appendAfter` macro-scope
  handling (the kernel never sees hygienic names in practice).

## Export format support

`export/` reads the NDJSON format written by Lean core's exporter
(`src/LeanExport`) and by the older standalone `lean4export` (formats 3.0 and
3.1, which name the inductive fields `inductiveVals`/`constructorVals`/
`recursorVals`, wrap definitions in arrays, and lack the inductive flags).
For those files the flags are derived from the exported recursors: large
elimination from the extra universe parameter, K from `k`, impredicative when
elimination is small, projections and eta for structure-like types. Types
whose large elimination the current kernel no longer accepts by that rule
(e.g. `Acc`-style types in old exports) will be rejected.

The command-line checker reads exports in 1 MiB chunks (`Parser::feed_chunk`)
on every backend. On wasm-gc, which has no streaming file API, the host
(`moonrun`) loads the whole file and hands it over one byte per call, so
reading is slow there (`cmd/main/read_wasm_gc.mbt`).

## Real exports

Exports produced by `leanexport` from toolchain `nightly-2026-12-21`
(commit `e298474`, one day from the ported sources), checked by Lean's
`leanchecker --from-export` and by `cmd/main` (native, release build) on an
Apple M-series laptop:

| Export | File | Constants | `leanchecker` | lean.mbt | lean.mbt / `leanchecker` peak RSS |
|--------|------|-----------|---------------|----------|-----------------------------------|
| `Init.Prelude` | 4 MB | 2,296 | accepts, 0.1 s | accepts, 0.1 s | |
| `Init` | 404 MB | 68,610 | accepts, 13.0 s | accepts, 16.5 s | 0.54 GB / 0.45 GB |
| `Std` | 673 MB | 115,376 | accepts, 21.0 s | accepts, 26.0 s | 0.96 GB / 0.74 GB |
| `Lean` | 1.0 GB | 230,173 | accepts, 29.8 s | accepts, 35.4 s | 1.32 GB / 1.01 GB |

lean.mbt takes 1.2-1.3x `leanchecker`'s time. Parsing is part of that
(`--parse-only` on `Init`: 2.5 s). `--verbose` prints each declaration with
the milliseconds it took; on `Init` the slowest takes 155 ms, so the time is
spread evenly rather than in a few pathological declarations.

### Other backends

The table above is the native backend. wasm-gc (run with `moonrun`) and js
(node), split with `--time` into reading and parsing the file, and checking:

| Export | Backend | Read and parse | Check | Peak RSS |
|--------|---------|----------------|-------|----------|
| `Init` | native | 2.6 s | 16.3 s | 0.54 GB |
| `Init` | wasm-gc | 92 s | 13.6 s | 2.0 GB |
| `Init` | js | 7.9 s | 46.7 s | 3.1 GB |
| `Std` | native | 4.2 s | 25.4 s | 0.96 GB |
| `Std` | wasm-gc | 144 s | 23.6 s | 2.9 GB |
| `Lean` | native | 6.3 s | 30.8 s | 1.32 GB |
| `Lean` | wasm-gc | 193 s | out of memory | 3.7 GB |

These are single runs, some of them side by side, so small differences mean
little (native `Init` took 16.5 s in total when run alone).

- Checking on wasm-gc is about as fast as on native. Reading is slow because
  `moonrun` hands a file to the guest one byte per call, about 0.2 us each.
- `Lean` parses on wasm-gc, then hits V8's heap limit (about 1.4 GB) early in
  checking; `moonrun` has no option to raise it.
- The wasm-gc and native builds reject the tampered `Init` export at the same
  declaration.
- The plain wasm backend passes the unit tests but was not timed.

### Performance work

Profiled with macOS `sample` on the `Init` check, which went from 34 s to
16.5 s (`Std` 48 s to 26 s, `Lean` 69 s to 35 s, peak memory down by about a
third):

1. Memo tables for substitution, traversal and structural equality were
   `Map`/`Set`s keyed by `(id, offset)` tuples, and took a third of the
   time. `kernel/id_table.mbt` replaces them with flat open-addressing tables
   (34 s to 24 s).
2. `instantiate` got a dedicated closure-free traversal, and `whnf_core`
   stopped collecting the arguments of an application whose head is already
   in normal form (to 22 s).
3. `Expr` used to be a struct wrapping an `ExprNode` enum: two heap objects
   per node. The cached data (hash, loose bvar range, depth, flags, id) now
   leads every constructor of a single `Expr` enum, so a node is one object
   and the accessors read the same offset whatever the constructor (to 19 s,
   peak memory 0.81 GB to 0.53 GB).
4. Memo tables now start empty and switch on only after 128 composite nodes
   have been visited (to 16.5 s). Upstream instead memoises only nodes whose
   reference count shows they are shared; MoonBit does not expose reference
   counts, and the warm-up bounds the cost of an unshared DAG the same way.
5. Smaller items: `Name`s that `reduce_nat` and `Literal::type_` rebuilt from
   strings on every call are now global constants.

What remains is mostly allocation, reference counting and freeing (about 40%
of the samples, a tenth of it spent freeing each declaration's caches), then
cache lookups with structural equality and environment lookups.

Swapping the proofs of two theorems in the `Init` export makes both
checkers reject it at the same declaration with the same error.

To reproduce (with elan installed):

```bash
T=~/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-21
PATH=$T/bin:$PATH leanexport Std > std.ndjson
moon build --target native --release cmd/main
./_build/native/release/build/cmd/main/main.exe std.ndjson
```

## Test coverage (`moon test --target all`)

End-to-end tests in `kernel/env_test.mbt` build a prelude (Nat, Eq, Quot, Bool,
Prod, List, `Nat.add`) through `Environment::add` and check: generated
recursor types; iota reduction on literals; native `Nat.add` on 20-digit
numerals; structure eta and projections; K-like reduction of `Eq.rec` on a
variable proof; `Quot.lift`/`Quot.ind` reduction; rejection of non-positive,
universe-too-large, wrong-result and wrong-large-elimination inductives; and a
nested inductive (rose trees through `List`) with its auxiliary `Tree.rec_1`.

`export/export_test.mbt` replays a real export from Lean 4.27
(`Nat.add_succ` with `Nat.add` by structural recursion, `brecOn`, `PProd`,
the match compiler's auxiliary definitions): all 19 declarations are accepted
and the generated recursors and constructors equal the exported ones.
Tampered copies (swapped recursor rules, wrong field count, wrong `isRec`,
a bogus proof) and malformed lines are rejected, and the current format's
explicit flags are validated.
