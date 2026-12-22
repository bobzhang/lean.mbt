// The typed interface of the translated functions.

///|
test "insertion_sort" {
  let big = 1N << 100
  assert_eq(@generated.insertion_sort([3N, big, 1N, 2N, 1N]), [
    1N, 1N, 2N, 3N, big,
  ])
  assert_eq(@generated.insertion_sort([]), [])
}

///|
test "arguments are copied, so in-place updates stay inside" {
  let xs = [3UL, 1UL, 0xffff_ffff_ffff_ffffUL, 2UL]
  assert_eq(@generated.sort_words(xs), [1UL, 2UL, 3UL, 0xffff_ffff_ffff_ffffUL])
  assert_eq(xs, [3UL, 1UL, 0xffff_ffff_ffff_ffffUL, 2UL])
}

///|
test "a search tree as a MoonBit enum" {
  let mut t = @generated.Tree::Leaf
  for k in [5, 2, 8, 1, 9, 3, 5] {
    t = @generated.insert_key(t, BigInt::from_int(k), "v\{k}")
  }
  assert_eq(@generated.keys(t), [1N, 2N, 3N, 5N, 8N, 9N])
  assert_eq(@generated.find(t, 8N), Some("v8"))
  assert_eq(@generated.find(t, 7N), None)
  assert_true(t is Node(color=Black, ..))
}

///|
test "a structure with fields of every width" {
  let p : @generated.Packet = {
    flag: true,
    size: 65535,
    name: "añ€😀",
    hash: 0xffff_ffff_ffff_ffffUL,
    port: 0xffff_ffffU,
    kind: Black,
    word: 0x8000_0000_0000_0000UL,
    mark: '😀',
  }
  let q = @generated.bump(p, 2UL)
  assert_eq(q, { ..p, flag: false, size: 1, name: "añ€😀!", hash: 1UL, })
}

///|
test "eval" {
  let x : @generated.Expr = Var(name="x")
  let vars = [("x", -7N)]
  assert_eq(@generated.eval(vars, Div(a=x, b=Num(n=2N))), Ok(-4N))
  assert_eq(
    @generated.eval(vars, Div(a=x, b=Num(n=0N))),
    Err("division by zero"),
  )
  assert_eq(@generated.eval([], x), Err("unknown variable x"))
}

///|
test "byte arrays are Bytes" {
  assert_eq(@generated.to_hex(b"\x00\x7f\xff"), "007fff")
  assert_eq(@generated.of_hex("007fff"), Some(b"\x00\x7f\xff"))
  assert_eq(@generated.of_hex("0g"), None)
  assert_eq(@generated.to_hex(b""), "")
  assert_eq(
    @generated.encode_text("a€😀"),
    b"a\xe2\x82\xac\xf0\x9f\x98\x80",
  )
  assert_eq(@generated.decode_text(b"a\xe2\x82\xac"), Some("a€"))
  assert_eq(@generated.decode_text(b"a\xe2\x82"), None)
}

///|
test "numbers are parsed at any size" {
  assert_eq(
    @generated.sum_numbers("1, -20,123456789012345678901234567890"),
    Ok(123456789012345678901234567871N),
  )
  assert_eq(@generated.sum_numbers("1,x"), Err("not a number: x"))
}

///|
test "signed integers" {
  assert_eq(@generated.middle32(-2147483648, 2147483647), -1)
  assert_eq(@generated.middle32(-7, -10), -9)
  assert_eq(@generated.add_clamped(-100, -100), -128)
  assert_eq(@generated.add_clamped(100, -28), 72)
}

///|
test "panic an Int8 out of range is refused" {
  ignore(@generated.add_clamped(128, 0))
}

///|
test "floating-point numbers" {
  assert_eq(
    @generated.distance({ x: 1.0, y: 2.0, tag: 0, }, { x: 4.0, y: 6.0, tag: 1, }),
    5.0,
  )
  assert_eq(@generated.average([1.0, 2.0, 4.5]), Some(2.5))
  assert_eq(@generated.average([]), None)
}

///|
/// The functions of the C library are not correctly rounded, so they are only close.
test "sin and friends" {
  let table = @generated.libm_table([])
  assert_eq(table.length(), 22)
  // The third input is 1.
  let value = name => {
    table.iter().find_first(r => r.0 == name).unwrap().1[2].reinterpret_as_double()
  }
  for
    row in [
      ("sin", 0.8414709848078965),
      ("cos", 0.5403023058681398),
      ("exp", 2.718281828459045),
      ("log", 0.0),
      ("atan", 0.7853981633974483),
      ("tanh", 0.7615941559557649),
    ] {
    assert_true((value(row.0) - row.1).abs() < 1.0e-15)
  }
}

///|
test "fib" {
  assert_eq(@generated.fib(200N), 280571172992510140037611932413038677189525N)
}

///|
test "panic a negative Nat is refused" {
  ignore(@generated.fib(-1N))
}
