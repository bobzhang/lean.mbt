#!/bin/sh
# Tests the translation of lean-regex: the committed code is up to date, and on every backend it
# prints the same as native Lean. Arguments: seeds (default: 1 2).
cd "$(dirname "$0")" || exit 1
tmp=$(mktemp -d) || exit 1
trap 'rm -rf "$tmp"' EXIT
seeds=${*:-1 2}
fail() { echo "FAIL regex: $1"; touch "$tmp/failed"; }

cp ../demo/regex/generated.mbt "$tmp/committed.mbt"
{ lake build regexOracle && ./translate.sh; } > "$tmp/build.txt" 2>&1 || { cat "$tmp/build.txt"; exit 1; }
if cmp -s "$tmp/committed.mbt" ../demo/regex/generated.mbt; then echo "ok   regex: generated code is up to date"
else fail "generated code was out of date and has been rewritten"; fi

# shellcheck disable=SC2086
.lake/build/bin/regexOracle $seeds > "$tmp/want.txt" || exit 1
cd ../.. || exit 1
moon build --target all --release lean2mbt/demo/regexcheck > "$tmp/build.txt" 2>&1 || { cat "$tmp/build.txt"; exit 1; }
for t in wasm wasm-gc native js; do
  (
    # shellcheck disable=SC2086
    moon run lean2mbt/demo/regexcheck --target "$t" --release -- $seeds > "$tmp/got.$t" 2> "$tmp/err.$t"
    if cmp -s "$tmp/want.txt" "$tmp/got.$t"; then echo "ok   regex: $t: $(wc -l < "$tmp/got.$t" | tr -d ' ') lines equal native Lean"
    else fail "$t differs from native Lean"; diff "$tmp/want.txt" "$tmp/got.$t" | head -4 | cut -c1-300; tail -5 "$tmp/err.$t"; fi
  ) &
done
wait
[ ! -e "$tmp/failed" ]
