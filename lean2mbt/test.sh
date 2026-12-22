#!/bin/sh
# Checks the translator against native Lean:
#   ./test.sh [SEED...]
# 1. the committed generated code is what the translator writes now;
# 2. the translated `report` prints what native Lean prints, on every backend;
# 3. the typed interface works, on every backend;
# 4. functions that can not be translated safely are refused with a reason.
# 5. unfinished proofs are refused, and what proofs do not cover is reported;
# 6. another project can use the translator (install_test.sh).
# Needs `lake` and `moon` on the PATH.
cd "$(dirname "$0")" || exit 1
tmp=$(mktemp -d) || exit 1
trap 'rm -rf "$tmp"' EXIT
seeds=${*:-1 2 3 12345}
targets="native wasm-gc js wasm"
fail() { echo "FAIL $1"; touch "$tmp/failed"; }

cat generated/generated.mbt generated_names/generated.mbt generated_limited/generated.mbt demo/verified/generated.mbt > "$tmp/committed.mbt"
./examples.sh > "$tmp/build.txt" 2>&1 < /dev/null || { cat "$tmp/build.txt"; exit 1; }
cat generated/generated.mbt generated_names/generated.mbt generated_limited/generated.mbt demo/verified/generated.mbt > "$tmp/current.mbt"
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
    code=$?
    if [ $code != 0 ]; then fail "$t ended with status $code"; tail -5 "$tmp/err.$t"
    elif cmp -s "$tmp/want.txt" "$tmp/got.$t"; then echo "ok   $t: $(wc -l < "$tmp/got.$t" | tr -d ' ') lines equal native Lean"
    else fail "$t differs from native Lean"; diff "$tmp/want.txt" "$tmp/got.$t" | head -4 | cut -c1-300; tail -5 "$tmp/err.$t"; fi
  ) &
done
wait
# The same with a limited depth, as a module of its own, and with one seed.
limited="$tmp/limited"; mkdir -p "$limited/check"
printf 'name = "limited"\n\nversion = "0.1.0"\n' > "$limited/moon.mod"
cat > "$limited/check/moon.pkg" <<'END'
import {
  "limited/generated",
  "limited/lean2mbt_runtime" @runtime,
}

pkgtype(kind: "executable")
END
cat > "$limited/check/main.mbt" <<'END'
fn main {
  @runtime.on_panic.val = _ => ()
  try {
    for l in @generated.report(3, 23N) {
      println(l)
    }
  } catch {
    _ => println("error")
  }
}
END
(cd lean2mbt && LEAN_BACKTRACE=0 .lake/build/bin/oracle 3 > "$tmp/want3.txt" 2> /dev/null \
  && LEAN_PATH=.lake/build/lib/lean .lake/build/bin/lean2mbt --limit-depth --out "$limited/generated" Examples Examples.report \
  && cd "$limited" && moon build --target all --release) > "$tmp/build.txt" 2>&1 || { fail "limited depth"; tail -40 "$tmp/build.txt"; }
for t in $targets; do
  (
    cd "$limited" || exit 1
    if moon run check --target "$t" --release > "$tmp/limited.$t" 2> "$tmp/err.$t" && cmp -s "$tmp/want3.txt" "$tmp/limited.$t"; then
      echo "ok   $t with a limited depth: $(wc -l < "$tmp/limited.$t" | tr -d ' ') lines equal native Lean"
    else fail "$t with a limited depth"; diff "$tmp/want3.txt" "$tmp/limited.$t" | head -4 | cut -c1-300; tail -5 "$tmp/err.$t"; fi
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

# What the proofs do not cover:
#   examine refused|reported|silent MODULE FUNCTION MESSAGE
# `reported` allows no other message, and `silent` none at all.
examine() {
  out="$tmp/$3.txt"
  LEAN_PATH=.lake/build/lib/lean .lake/build/bin/lean2mbt --runtime-package none --out "$tmp/$3" \
    "Examples.$2" "$2.$3" > "$out" 2>&1
  result="$1 $? $(wc -l < "$out" | tr -d ' ')"
  case $result in
  "refused 1 "*|"reported 0 1") grep -qF "$4" "$out" ;;
  "silent 0 0") true ;;
  *) false ;;
  esac
  # shellcheck disable=SC2181
  if [ $? = 0 ]; then echo "ok   $1: $3"; else fail "$3 should be $1"; cat "$out"; fi
}
examine refused Trust sorryInside '`Trust.sorryInside` depends on `sorry`' &
examine refused Trust sorryTermination 'depends on `sorry` in `Trust.unfinished`' &
examine refused Trust sorryBelow 'depends on `sorry` in `Trust.helper`' &
examine refused Trust sorryPartial '`Trust.sorryPartial` depends on `sorry`' &
examine refused Trust sorryType '`Trust.sorryType` depends on `sorry` in `Trust.Weird' &
examine refused Trust sorryReplacement '`Trust.sorryImpl` depends on `sorry`' &
examine refused Trust replacedUnfinished '`Trust.quick_eq` depends on `sorry`' &
examine refused TrustModule sorryHidden 'depends on `sorry` in `TrustModule.hidden`' &
wait
examine reported Trust claimed 'the theorem `Trust.claimed_wrong` about `Trust.claimed` depends on `sorry`' &
examine reported Trust replaced '`Trust.same` is replaced by `Trust.sameImpl`' &
examine reported Trust replacedTwice '`Trust.same` is replaced by `Trust.sameImpl`' &
examine reported Trust replacedByExtern '`Trust.viaExtern` is replaced by `Trust.exportedImpl`' &
examine reported Trust replacedByRuntime 'implemented by the runtime (extern lean_nat_mul)' &
examine reported Trust replacedLocally 'the compiled code uses `Trust.localImpl`' &
examine reported Trust replacedInline 'the compiled code uses `Trust.inlineImpl`' &
examine reported TrustModule replacedHidden '`TrustModule.hiddenDef` is replaced by `TrustModule.hiddenImpl`' &
wait
examine reported Trust usesPartial '`Trust.collatz` is partial' &
examine reported Trust isUnsafe '`Trust.isUnsafe` is unsafe' &
examine reported Trust usesAxiom 'the axiom `Trust.magic`' &
examine reported Trust native '(native_decide)' &
examine silent TrustModule fineHidden &
examine silent Trust fineReplacement &
wait
for f in fineLibrary fineRecursion fineEven fineDerived fineThis fineLoop fineFixpoint fineShared; do examine silent Trust $f & done
wait
LEAN_PATH=.lake/build/lib/lean .lake/build/bin/lean2mbt --allow-sorry --runtime-package none --out "$tmp/allowed" Examples.Trust Trust.sorryBelow > "$tmp/allowed.txt" 2>&1 \
  && grep -q "^// - .Trust.sorryBelow. depends on .sorry." "$tmp/allowed/generated.mbt" && echo "ok   --allow-sorry" || { fail "--allow-sorry"; cat "$tmp/allowed.txt"; }
[ ! -e "$tmp/failed" ]
