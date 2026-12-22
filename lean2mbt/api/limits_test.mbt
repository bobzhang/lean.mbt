// Code that was translated with `--limit-depth`.

///|
/// "too deep" if `f` raises that error.
fn outcome(f : () -> String raise @limited.CallError) -> String {
  try f() catch {
    TooDeep => "too deep"
    InvalidArgument(message) => message
  } noraise {
    s => s
  }
}

///|
test "every kind of recursion is stopped before the stack is full" {
  let n = 300000N
  let count = 300000
  let expression = () => {
    let mut e : @limited.Expr = Num(n=1N)
    for _ in 0..<count {
      e = Add(a=Num(n=1N), b=e)
    }
    @limited.eval([], e) is Ok(_)
  }
  let nested = () => {
    let mut t : @limited.Rose = Node(value=0N, children=[])
    for _ in 0..<count {
      t = Node(value=1N, children=[t])
    }
    @limited.rose_value(t)
  }
  let list = () => {
    let mut t : @limited.Tree = Leaf
    for _ in 0..<count {
      t = Node(color=Red, left=Leaf, key=1N, value="", right=t)
    }
    @limited.keys(t).length()
  }
  // Twice, because an error must not leave anything behind.
  for _ in 0..<2 {
    assert_eq(outcome(() => @limited.wide_sum(n).to_string()), "too deep")
    assert_eq(outcome(() => @limited.composed(n).to_string()), "too deep")
    assert_eq(outcome(() => @limited.tower_sum(n).to_string()), "too deep")
    assert_eq(outcome(() => @limited.ping(n, "").to_string()), "too deep")
    assert_eq(outcome(() => @limited.add_up(n).to_string()), "too deep")
    assert_eq(outcome(() => @limited.parity(n)), "too deep")
    assert_eq(outcome(() => @limited.lazy_chain(n).to_string()), "too deep")
    assert_eq(outcome(() => @limited.uses_constant(9N).to_string()), "too deep")
    assert_eq(
      outcome(() => {
        ignore(@limited.countdown_from(n))
        ""
      }),
      "too deep",
    )
    assert_eq(
      outcome(() => {
        ignore(@limited.rose_tower(n))
        ""
      }),
      "too deep",
    )
    assert_eq(
      outcome(() => {
        let xs = Array::makei(count, i => BigInt::from_int(i))
        @limited.insertion_sort(xs).length().to_string()
      }),
      "too deep",
    )
    assert_eq(outcome(() => expression().to_string()), "too deep")
    assert_eq(outcome(() => nested().to_string()), "too deep")
    assert_eq(outcome(() => list().to_string()), "too deep")
  }
}

///|
test "what is not deep works" {
  // The numbers come from native Lean.
  assert_eq(@limited.looped(300000N), 715003N)
  let mut h = 7N
  for n in 0..<40 {
    for x in @limited.deep_report(BigInt::from_int(n)) {
      h = (h * 31N + x) % 1000000007N
    }
  }
  assert_eq(h, 405652019N)
  assert_eq(@limited.uses_constant(3N), 3N)
  assert_eq(@limited.lazy_chain(100N), 100N)
  assert_eq(@limited.insertion_sort([3N, 1N, 2N]), [1N, 2N, 3N])
  assert_eq(@limited.parity(101N), "odd")
  // The README promises these depths.
  assert_eq(@limited.parity(1400N), "even")
  let xs = Array::makei(900, i => BigInt::from_int(i))
  assert_eq(@limited.insertion_sort(xs), xs)
  let mut e : @limited.Expr = Num(n=1N)
  for _ in 0..<300 {
    e = Add(a=Num(n=1N), b=e)
  }
  assert_eq(@limited.eval([], e), Ok(301N))
}

///|
/// The deepest `add_up` that is allowed.
fn deepest() -> Int32 {
  let mut n = 1
  while outcome(() => @limited.add_up(BigInt::from_int(n)).to_string()) !=
        "too deep" {
    n += 1
  }
  n - 1
}

///|
test "the limit can be changed, and calls leave the depth as it was" {
  let before = @runtime.max_depth.val
  @runtime.max_depth.val = 1000
  // The same thunk can be evaluated again when there is more room.
  assert_eq(outcome(() => @limited.uses_lazy_sum(1N).to_string()), "too deep")
  assert_eq(outcome(() => @limited.uses_lazy_sum(1N).to_string()), "too deep")
  let n = deepest()
  assert_true(n > 20 && n < 100)
  ignore(outcome(() => @limited.wide_sum(1000N).to_string()))
  ignore(outcome(() => @limited.composed(1000N).to_string()))
  ignore(outcome(() => @limited.parity(-1N)))
  ignore(@limited.deep_report(5N))
  assert_eq(deepest(), n)
  @runtime.max_depth.val = 2000
  assert_true(deepest() > n + 20)
  @runtime.max_depth.val = before
  assert_eq(@limited.uses_lazy_sum(1N), 301N)
  assert_eq(@limited.uses_lazy_sum(2N), 302N)
}
