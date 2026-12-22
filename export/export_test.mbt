///|
fn check(text : String) -> String {
  let exported = @export.parse_export(text) catch {
    e => return "parse error: \{e}"
  }
  let mut count = 0
  let _ = @export.replay(exported, on_added=_ => count += 1) catch {
    e => return "rejected: \{e}"
  }
  "accepted \{exported.order.length()} constants, \{count} declarations"
}

///|
/// `text` with `old` (which must occur exactly once) replaced by `new`.
fn tamper(text : String, old : String, new : String) -> String {
  let parts = text.split(old).to_array()
  assert_eq(parts.length(), 2) catch {
    _ => abort("tamper: '\{old}' must occur exactly once")
  }
  parts.map(p => p.to_owned()).join(new)
}

///|
test "a real Lean 4.27 export of Nat.add_succ is accepted" {
  inspect(
    check(nat_add_succ_export),
    content="accepted 32 constants, 19 declarations",
  )
  let exported = @export.parse_export(nat_add_succ_export)
  inspect(exported.format_version.unwrap_or("?"), content="3.0.0")
  let env = @export.replay(exported)
  inspect(
    env.get(@kernel.Name::from_string("Nat.add_succ")).type_(),
    content="(n : Nat) -> (m : Nat) -> Eq.{1} Nat (HAdd.hAdd.{0, 0, 0} Nat Nat Nat (instHAdd.{0} Nat instAddNat) #1 (Nat.succ #0)) (Nat.succ (HAdd.hAdd.{0, 0, 0} Nat Nat Nat (instHAdd.{0} Nat instAddNat) #1 #0))",
  )
}

///|
test "tampered exports are rejected" {
  // Swapped computation rules of Nat.rec.
  inspect(
    check(
      tamper(
        nat_add_succ_export, "\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":24},{\"ctor\":3,\"nfields\":1,\"rhs\":35}]",
        "\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":35},{\"ctor\":3,\"nfields\":1,\"rhs\":24}]",
      ),
    ),
    content="rejected: Invalid recursor Nat.rec",
  )
  // A wrong constructor field count.
  inspect(
    check(
      tamper(
        nat_add_succ_export, "\"name\":3,\"numFields\":1", "\"name\":3,\"numFields\":2",
      ),
    ),
    content="rejected: Invalid constructor Nat.succ",
  )
  // A wrong `isRec` flag on Nat.
  inspect(
    check(
      tamper(
        nat_add_succ_export, "\"ctors\":[2,3],\"isRec\":true", "\"ctors\":[2,3],\"isRec\":false",
      ),
    ),
    content="rejected: while replaying declaration 'Nat':\nInvalid inductive type Nat",
  )
  // A "proof" of Nat.add_succ that is its own statement.
  let r = check(
    tamper(
      nat_add_succ_export, "\"type\":428,\"value\":433", "\"type\":428,\"value\":428",
    ),
  )
  assert_true(
    r.has_prefix("rejected: while replaying declaration 'Nat.add_succ'"),
  )
}

///|
test "format errors" {
  inspect(
    check("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}"),
    content="parse error: line 1: the first line must be the `meta` header",
  )
  inspect(
    check("{\"meta\":{}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Nat\"}}"),
    content="parse error: line 2: Name index 2 out of order, expected 1",
  )
  inspect(
    check("{\"meta\":{}}\n{\"ie\":0,\"sort\":7}"),
    content="parse error: line 2: Level not found 7",
  )
  inspect(
    check("{\"meta\":{}}\n{\"ie\":0,\"natVal\":\"12a\"}"),
    content="parse error: line 2: malformed natVal literal",
  )
  inspect(
    check("{\"meta\":{}}\n{\"meta\":{}}"),
    content="parse error: line 2: the `meta` header may only be the first line",
  )
}

///|
/// The Nat block of the example, rewritten into the current format, which
/// names the fields `types`/`ctors`/`recs` and states the inductive flags.
fn current_format_nat(flags : String) -> String {
  let lines = nat_add_succ_export.split("\n").map(l => l.to_owned()).to_array()
  let block = lines[50]
    .replace(old="constructorVals", new="ctors")
    .replace(old="inductiveVals", new="types")
    .replace(old="recursorVals", new="recs")
    .replace(old="\"isReflexive\":false,", new=flags)
  [..lines[:50], block].join("\n")
}

///|
test "current format with explicit inductive flags" {
  let ok_flags = "\"hasEta\":false,\"hasLargeElim\":true,\"hasProjections\":false,\"isImpredicative\":false,\"isK\":false,"
  inspect(
    check(current_format_nat(ok_flags)),
    content=(
      #|accepted 4 constants, 1 declarations
    ),
  )
  let eta_flags = "\"hasEta\":true,\"hasLargeElim\":true,\"hasProjections\":false,\"isImpredicative\":false,\"isK\":false,"
  inspect(
    check(current_format_nat(eta_flags)),
    content="rejected: while replaying declaration 'Nat':\n(kernel) type cannot have eta with no projections",
  )
  let k_flags = "\"hasEta\":false,\"hasLargeElim\":true,\"hasProjections\":false,\"isImpredicative\":false,\"isK\":true,"
  inspect(
    check(current_format_nat(k_flags)),
    content="rejected: while replaying declaration 'Nat':\n(kernel) type is incorrectly marked as K-like: It doesn't always live in Prop",
  )
}

///|
test "chunked input gives the same result as whole-file parsing" {
  let bytes = @utf8.encode(nat_add_succ_export).to_array()
  for size in [1, 7, 4096] {
    let p = @export.Parser::new()
    let mut i = 0
    while i < bytes.length() {
      let end = @cmp.minimum(i + size, bytes.length())
      p.feed_chunk(bytes[i:end])
      i = end
    }
    p.end_input()
    let exported = p.finish()
    inspect(exported.order.length(), content="32")
    let _ = @export.replay(exported)
  }
}
