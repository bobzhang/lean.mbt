#!/bin/sh
# Uses the translator the way another project does: a new Lean project requires it, translates
# two functions into a new MoonBit module, and runs them on every backend.
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d) || exit 1
trap 'rm -rf "$tmp"' EXIT
project="$tmp/a project"; mkdir -p "$project/web/app" && cd "$project" || exit 1
status=0
fail() { echo "FAIL install: $*"; status=1; }

cp "$here/lean-toolchain" .
cat > lakefile.toml <<END
name = "demo"
[[require]]
name = "lean2mbt"
path = "$here"
[[lean_lib]]
name = "Demo"
END
cat > Demo.lean <<'END'
def double (n : Nat) : Nat := 2 * n
def shout (s : String) : ByteArray := s.toUpper.toUTF8
END
printf 'name = "demo/web"\n\nversion = "0.1.0"\n' > web/moon.mod
printf 'import {\n  "demo/web/verified",\n}\n\npkgtype(kind: "executable")\n' > web/app/moon.pkg
cat > web/app/main.mbt <<'END'
fn main {
  try {
    println(@verified.double(21N))
    println(@verified.shout("hi").length())
    println(@verified.double(-1N))
  } catch {
    InvalidArgument(message) => println(message)
    TooDeep => println("too deep")
  }
}
END

translate() { lake exe lean2mbt "$@" > out.txt 2>&1; }
translate --out web/verified Demo double shout || { fail "can not translate"; cat out.txt; exit 1; }
(cd web && moon check --target all > ../out.txt 2>&1) || { fail "moon check"; cat out.txt; }
for t in wasm wasm-gc native js; do
  (cd web && moon run app --target $t 2>&1) > run.txt
  [ "$(cat run.txt)" = "42
2
a Nat can not be negative" ] || { fail "$t"; cat run.txt; }
done
(cd web && moon fmt --check verified lean2mbt_runtime > /dev/null 2>&1) || fail "the output is not formatted"

# An edit has to arrive without a separate `lake build`.
sed 's/2 \* n/3 * n/' Demo.lean > new && mv new Demo.lean
translate --out web/verified Demo double shout && grep -q 'rt.box(3)' web/verified/generated.mbt || fail "stale code"

# None of these may write anything.
before=$(cat web/verified/* web/lean2mbt_runtime/* web/app/*.* | cksum)
refuse() {
  reason=$1; shift
  if translate "$@"; then fail "accepted $*"
  elif ! grep -q "$reason" out.txt; then fail "another reason for $*"; cat out.txt; fi
}
refuse "no such declaration" --out web/verified Demo nope
refuse "not written by lean2mbt" --out web/app Demo double
refuse "directory of the runtime" --out web/app/../lean2mbt_runtime Demo double
refuse "not inside a MoonBit module" --out elsewhere Demo double
echo 'def bad : Nat := "x"' >> Demo.lean
refuse "can not build Demo" --out web/verified Demo double
[ "$before" = "$(cat web/verified/* web/lean2mbt_runtime/* web/app/*.* | cksum)" ] || fail "a failed run changed files"
[ -e elsewhere ] && fail "a failed run created files"
[ $status = 0 ] && echo "ok   works from another project"
exit $status
