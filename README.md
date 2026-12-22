# lean.mbt

[![CI](https://github.com/bobzhang/lean.mbt/actions/workflows/ci.yml/badge.svg)](https://github.com/bobzhang/lean.mbt/actions/workflows/ci.yml)

A port of the Lean 4 kernel (type checker) to MoonBit, for wasm, wasm-gc, js
and native. It re-checks declarations exported from real Lean.

- `kernel/`: names, universe levels, expressions, the type checker,
  quotients, inductive types (mutual and nested), `Environment::add`.
- `export/`: reader for Lean's NDJSON export format and `replay`, which sends
  every declaration of an export through the kernel.
- `cmd/main`: the command-line checker.

```bash
moon run cmd/main --target native -- path/to/export.ndjson
```

It accepts the full `Init`, `Std` and `Lean` libraries of a current Lean
nightly (230k constants), as Lean's own `leanchecker` does, in 1.2-1.3x its
time; see [ROADMAP.md](ROADMAP.md) for timings. Use the native backend for
large exports: wasm-gc checks about as fast but reads files slowly, and runs
out of memory on `Lean`.

It prints whether the kernel accepts the export, and exits with 0 (accepted),
1 (rejected) or 2 (unreadable or malformed file). `--verbose` lists each
declaration as it is checked, with the milliseconds it took; `--parse-only`
stops after parsing, `--time` prints how long reading and checking took, and
`--silent` prints nothing.

An export can be produced with Lean's exporter (part of Lean core since
v4.35.0, formerly `leanprover/lean4export`). See [ROADMAP.md](ROADMAP.md) for
status and deliberate differences from upstream; the upstream sources are
expected in `.repos/lean` (a shallow clone of `leanprover/lean4`).

## Lean to MoonBit

[lean2mbt](lean2mbt/README.md) is a separate prototype in this repository: it translates
functions that are written and proved in Lean 4 to MoonBit packages. The [web demo](https://bobzhang.github.io/lean.mbt/) shows some of them.

## License

Apache-2.0, see [LICENSE](LICENSE). The kernel is ported from Lean 4's C++
kernel (`src/kernel`, Copyright (c) 2013-2018 Microsoft Corporation) and
`export/replay.mbt` from `Lean/Replay.lean` (Copyright (c) 2023 Kim Morrison),
both released under Apache-2.0 in
[leanprover/lean4](https://github.com/leanprover/lean4). This is an
independent port, not an official Lean project.
