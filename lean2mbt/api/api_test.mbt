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
test "fib" {
  assert_eq(@generated.fib(200N), 280571172992510140037611932413038677189525N)
}

///|
test "panic a negative Nat is refused" {
  ignore(@generated.fib(-1N))
}
