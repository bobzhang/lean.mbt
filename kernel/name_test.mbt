///|
test "Name: dotted strings round-trip" {
  let n = @kernel.Name::from_string("Nat.add")
  inspect(n, content="Nat.add")
  inspect(
    @kernel.Name::from_string("_private.Foo.0.bar"),
    content="_private.Foo.0.bar",
  )
  assert_true(@kernel.Name::from_string("").is_anonymous())
  assert_eq(n.get_prefix(), @kernel.Name::from_string("Nat"))
}

///|
test "Name: numeric components" {
  let n = @kernel.Name::from_string("x.12")
  assert_true(n.node is Num(_, 12))
  assert_eq(n, @kernel.anonymous.str("x").num(12))
}

///|
test "Name: equality and hashing" {
  let a = @kernel.Name::from_string("List.map")
  let b = @kernel.anonymous.str("List").str("map")
  assert_eq(a, b)
  assert_eq(a.h, b.h)
  assert_true(a != @kernel.Name::from_string("List.mapM"))
  let m : Map[@kernel.Name, Int32] = Map([])
  m[a] = 1
  assert_eq(m.get(b), Some(1))
}

///|
test "Name: Lean ordering (anonymous < num < str, lexicographic strings)" {
  let anon = @kernel.anonymous
  let num = anon.num(0)
  let str = anon.str("a")
  assert_true(anon.cmp(num) < 0)
  assert_true(num.cmp(str) < 0)
  // Lexicographic, not length-first: "aa" < "b".
  assert_true(anon.str("aa").cmp(anon.str("b")) < 0)
  assert_true(anon.str("b").cmp(anon.str("aa")) > 0)
  // Prefixes compare first.
  assert_true(
    @kernel.Name::from_string("A.z").cmp(@kernel.Name::from_string("B.a")) < 0,
  )
  assert_true(
    @kernel.Name::from_string("A").is_prefix_of(
      @kernel.Name::from_string("A.b.c"),
    ),
  )
}

///|
test "lex_compare orders by code point" {
  assert_eq(@kernel.lex_compare("", ""), 0)
  assert_eq(@kernel.lex_compare("", "a"), -1)
  assert_eq(@kernel.lex_compare("abc", "abd"), -1)
  // U+1F600 (surrogate pair in UTF-16) sorts after U+FF21 by code point.
  assert_eq(@kernel.lex_compare("\u{1F600}", "\u{FF21}"), 1)
}
