# lean-regex

The directory `regex/` of <https://github.com/pandaman64/lean-regex> at commit
`94d147ce899f598322aa339d1bf4099487801901`, under the Apache License 2.0 (see `LICENSE`), without its
tests and scripts. `data/Simple_Case_Folding.txt` is derived there from `CaseFolding.txt` of Unicode 17.0
(© 2025 Unicode, Inc., <https://www.unicode.org/terms_of_use.html>).

Changed: in `Regex/Data/String.lean`, `Regex/Data/BVPos.lean`, `Regex/Regex/Matches.lean` and
`Regex/Regex/Captures.lean`, the instances of `WellFoundedRelation` use the field names `Rel` and
`wellFounded` instead of `rel` and `wf`, as Lean `nightly-2026-12-21` requires. This is only needed
until lean-regex supports that version of Lean.

The proofs of correctness are not here. They are in `correctness/` of that repository, need Mathlib,
and were checked there for the original files with Lean 4.36.0.
