#!/bin/sh
# Checks the translator against native Lean:
#   ./test.sh [SEED...]
# 1. the committed generated code is what the translator writes now;
# 2. the translated `report` prints what native Lean prints, on every backend;
# 3. the typed interface works, on every backend;
# 4. functions that can not be translated safely are refused with a reason.
# 5. another project can use the translator (install_test.sh).
# Needs `lake` and `moon` on the PATH.
cd "$(dirname "$0")" || exit 1
tmp=$(mktemp -d) || exit 1
trap 'rm -rf "$tmp"' EXIT
seeds=${*:-1 2 3 12345}
targets="native wasm-gc js wasm"
fail() { echo "FAIL $1"; touch "$tmp/failed"; }

cat generated/generated.mbt generated_names/generated.mbt > "$tmp/committed.mbt"
./examples.sh > "$tmp/build.txt" 2>&1 < /dev/null || { cat "$tmp/build.txt"; exit 1; }
cat generated/generated.mbt generated_names/generated.mbt > "$tmp/current.mbt"
if cmp -s "$tmp/committed.mbt" "$tmp/current.mbt"; then echo "ok   generated code is up to date"
else fail "generated code was out of date and has been rewritten"; fi

# shellcheck disable=SC2086
# The report panics on purpose, with messages on stderr.
LEAN_BACKTRACE=0 .lake/build/bin/oracle $seeds > "$tmp/want.txt" 2> "$tmp/oracle.txt" || { cat "$tmp/oracle.txt"; exit 1; }
cd .. || exit 1
moon build --target all --release lean2mbt/check > "$tmp/build.txt" 2>&1 || { cat "$tmp/build.txt"; exit 1; }
for t in $targets; do
  (
    # shellcheck disable=SC2086
    moon run lean2mbt/check --target "$t" --release -- $seeds > "$tmp/got.$t" 2> "$tmp/err.$t"
    if cmp -s "$tmp/want.txt" "$tmp/got.$t"; then echo "ok   $t: $(wc -l < "$tmp/got.$t" | tr -d ' ') lines equal native Lean"
    else fail "$t differs from native Lean"; diff "$tmp/want.txt" "$tmp/got.$t" | head -4 | cut -c1-300; tail -5 "$tmp/err.$t"; fi
  ) &
done
wait
# These share a build directory, so moon would run them one after the other anyway.
if moon test --target all -p bobzhang/lean/lean2mbt/api > "$tmp/test.txt" 2>&1; then echo "ok   typed interface: $(grep -c 'passed' "$tmp/test.txt") backends"
else fail "typed interface"; tail -40 "$tmp/test.txt"; fi

cd lean2mbt || exit 1
refuse() {
  reason=$1; shift
  if LEAN_PATH=.lake/build/lib/lean .lake/build/bin/lean2mbt --runtime-package none --out "$tmp/$1" Examples.Refused "$@" > "$tmp/$1.txt" 2>&1; then
    fail "$* was not refused"
  elif grep -q "$reason" "$tmp/$1.txt"; then echo "ok   refused: $*"
  else fail "$* was refused for another reason"; cat "$tmp/$1.txt"; fi
}
refuse "takes a proof" Refused.takesProof &
refuse "carries a proof" Refused.takesFin &
refuse "field that is a proof" Refused.takesInvariant &
refuse "field that is a proof" Refused.takesInvariantInside &
refuse "field that is a proof" Refused.returnsOuter Refused.takesInner &
refuse "field that is a proof" Refused.takesLevelZero &
refuse "field that is a proof" Refused.takesBounded &
refuse "takes a function" Refused.takesFunction &
wait
refuse "takes a type" Refused.polymorphic &
refuse "is polymorphic" Refused.universe_polymorphic &
refuse "no compiled code" Refused.noCode &
refuse "the runtime has no lean_get_stdout" Refused.usesIO &
refuse "how native Lean represents big numbers" Refused.usesNativeNumbers &
refuse "Float32 is not supported" Refused.usesFloat32 &
refuse "no MoonBit counterpart" Refused.usesMap &
./install_test.sh || touch "$tmp/failed" &
wait
[ ! -e "$tmp/failed" ]
