// The functions of `Examples/Names.lean`. Its `#guard`s state the same values.

///|
test "names that are spelled the same" {
  assert_eq(@names.weigh(1N, 2N, 3N), 14N)
  assert_eq(@names.middle({ a: 1N, a2: 2N, a3: 3N, }), 2N)
  assert_eq(@names.next(Red), Red2)
  assert_eq(@names.next(Red2), Red22)
  assert_eq(@names.next(Red22), Red)
  assert_eq(@names.array_in({ size: 4N, }), [4N])
  assert_eq(@names.l_x(@names.x(3N)), 16N)
  assert_eq(@names.lean_fn_shadow(4N), 5N)
  assert_eq(@names.cost(), 1234N)
  assert_eq(@names.mix(2N), 1238N)
}

///|
test "reserved names" {
  assert_eq(@names.bump(12N), 13N)
  assert_eq(@names.init_(12N), 14N)
  assert_eq(@names.main_(12N), 15N)
  assert_eq(@names.multiline(1N), 8N)
  assert_eq(@names.rotate({ v2: 1, o2: 2N, r2: 3UL, self: true, }), {
    v2: 3,
    o2: 1N,
    r2: 2UL,
    self: false,
  })
}

///|
test "signed integers" {
  assert_eq(@names.keep16(-2), Some(-2))
  assert_eq(@names.keep32(-2147483648), (-2147483648, -2147483648))
  assert_eq(@names.keep64(-4L), -4L)
  assert_eq(@names.keep_size(-5L), [-5L])
}

///|
test "externs as roots" {
  assert_eq(@names.add(1N << 64, 7N), (1N << 64) + 7N)
  assert_eq(@names.sum_ext(11N, 3N), 17N)
}

///|
test "a constant of an unused branch is not evaluated" {
  assert_eq(@names.guarded_loop(false), 42N)
}

///|
test "more reserved names" {
  assert_eq(@names.proof_assert_(4N), 5N)
  assert_eq(@names.bump_repr({ n: 4N, }), { n: 5N, })
}

///|
test "constants that need each other" {
  assert_eq(@names.odd(0N), 42N)
  assert_eq(@names.odd(6N), 42N)
  assert_eq(@names.even(7N), 2000N)
}

///|
test "universe levels" {
  assert_eq(@names.mk_tagged(5N), { val: 5N, })
  assert_eq(@names.only_bit(41N), 42N)
  assert_eq(@names.some_bits(0N).length(), 2)
  assert_eq(
    @names.mirror(
      Node(left=Leaf, value=1N, right=Node(left=Leaf, value=2N, right=Leaf)),
    ),
    Node(left=Node(left=Leaf, value=2N, right=Leaf), value=1N, right=Leaf),
  )
}

///|
test "types with values and predicates as parameters" {
  assert_eq(@names.clamp(15N), ({ val: 10N, }, { val: 15N, }))
  assert_eq(@names.positive(4N), { val: 5N, })
  ignore(@names.fact(0N))
  assert_eq(@names.advance({ steps: 4N, }), { steps: 5N, })
}
