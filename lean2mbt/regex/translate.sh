#!/bin/sh
# Translates lean-regex into ../demo/regex.
set -e
cd "$(dirname "$0")"
lake exe lean2mbt --limit-depth --runtime-package bobzhang/lean/lean2mbt/runtime --out ../demo/regex RegexDemo \
  RegexDemo.search RegexDemo.report
cd ../..
moon fmt lean2mbt/demo/regex
