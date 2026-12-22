#!/bin/sh
# Builds the examples and translates them into ../lean2mbt/generated.
set -e
cd "$(dirname "$0")"
lake build
LEAN_PATH=.lake/build/lib/lean .lake/build/bin/lean2mbt --runtime-package bobzhang/lean/lean2mbt/runtime --out generated Examples \
  Examples.insertionSort Examples.sortWords \
  Examples.Tree.insertKey 'Examples.Tree.find?' Examples.Tree.keys \
  Examples.fib Examples.parity Examples.Packet.bump Examples.Expr.eval Examples.countWords \
  Examples.toHex Examples.ofHex Examples.decodeText Examples.encodeText Examples.sumNumbers \
  Examples.middle32 Examples.addClamped \
  Examples.distance Examples.average Examples.libmTable \
  Examples.report Examples.randoms Examples.bench Examples.benchTree
# Functions whose names need care.
names=
for f in weigh middle rotate bump Sub.init Sub.main next arrayIn x l_x leanFn_shadow cost mix \
  multiline keep8 keep16 keep32 keep64 keepSize sumExt guardedLoop \
  proofAssert bumpRepr odd even mkTagged onlyBit someBits mirror \
  clamp positive fact advance; do names="$names Names.$f"; done
# shellcheck disable=SC2086
LEAN_PATH=.lake/build/lib/lean .lake/build/bin/lean2mbt --runtime-package bobzhang/lean/lean2mbt/runtime --out generated_names Examples.Names $names Nat.add
# With a limited depth.
LEAN_PATH=.lake/build/lib/lean .lake/build/bin/lean2mbt --limit-depth --runtime-package bobzhang/lean/lean2mbt/runtime --out generated_limited Examples.Deep \
  Deep.wideSum Deep.composed Deep.towerSum Deep.roseValue Deep.roseTower Deep.countdownFrom Deep.ping \
  Deep.addUp Deep.usesConstant Deep.lazyChain Deep.usesLazySum Deep.looped Deep.deepReport \
  Examples.insertionSort Examples.parity Examples.Expr.eval Examples.Tree.insertKey Examples.Tree.keys
# The web page in demo/.
LEAN_PATH=.lake/build/lib/lean .lake/build/bin/lean2mbt --limit-depth --runtime-package bobzhang/lean/lean2mbt/runtime --out demo/verified Examples.Web \
  Examples.insertionSort Demo.build Demo.lookup Demo.size Examples.Tree.depth \
  Demo.parse Demo.Term.value Demo.Term.compile Demo.run Demo.trace
cd ..
moon fmt lean2mbt/generated lean2mbt/generated_names lean2mbt/generated_limited lean2mbt/demo/verified
