///|
fn p(s : String) -> @kernel.Level {
  @kernel.Level::param(@kernel.Name::from_string(s))
}

///|
fn n(k : Int32) -> @kernel.Level {
  @kernel.Level::of_int(k)
}

///|
fn mx(a : @kernel.Level, b : @kernel.Level) -> @kernel.Level {
  @kernel.Level::max_core(a, b)
}

///|
fn imx(a : @kernel.Level, b : @kernel.Level) -> @kernel.Level {
  @kernel.Level::imax_core(a, b)
}

///|
test "Level: printing matches the C++ kernel" {
  inspect(n(0), content="0")
  inspect(n(3), content="3")
  inspect(p("u").succ(), content="succ u")
  inspect(mx(p("u"), p("v").succ()), content="max u (succ v)")
  inspect(mx(p("u"), mx(p("v"), p("w"))), content="max u v w")
  inspect(imx(p("u"), p("v")), content="imax u v")
}

///|
test "Level: cached data" {
  let l = mx(p("u").succ().succ(), n(1))
  assert_eq(l.depth, 3)
  assert_true(l.has_param)
  assert_true(!l.has_mvar)
  assert_true(!n(5).has_param)
  assert_eq(p("u").succ(), p("u").succ())
  assert_eq(p("u").succ().h, p("u").succ().h)
}

///|
test "Level: mk_max / mk_imax simplifications" {
  let u = p("u")
  assert_eq(@kernel.Level::max(n(1), n(2)), n(2))
  assert_eq(@kernel.Level::max(u, u), u)
  assert_eq(@kernel.Level::max(n(0), u), u)
  assert_eq(@kernel.Level::max(u.succ(), u), u.succ())
  assert_eq(@kernel.Level::imax(u, n(0)), n(0))
  assert_eq(@kernel.Level::imax(n(0), u), u)
  assert_eq(@kernel.Level::imax(n(1), u), u)
  // imax u (succ v) = max u (succ v)
  assert_eq(@kernel.Level::imax(u, p("v").succ()), mx(u, p("v").succ()))
}

///|
test "Level: instantiate re-simplifies" {
  let names = [@kernel.Name::from_string("u"), @kernel.Name::from_string("v")]
  let l = mx(p("u"), p("v"))
  assert_eq(l.instantiate(names, [n(1), n(0)]), n(1))
  assert_eq(imx(p("u"), p("v")).instantiate(names, [n(3), n(0)]), n(0))
  // Unknown params are left alone.
  assert_eq(p("w").instantiate(names, [n(1), n(0)]), p("w"))
}

///|
test "Level: get_undef_param" {
  let ps = [@kernel.Name::from_string("u")]
  assert_eq(
    mx(p("u"), p("v")).get_undef_param(ps),
    Some(@kernel.Name::from_string("v")),
  )
  assert_eq(p("u").succ().get_undef_param(ps), None)
}

///|
test "Level: normalize" {
  inspect(mx(p("v"), p("u")).normalize(), content="max u v")
  inspect(mx(p("u"), p("u").succ()).normalize(), content="succ u")
  inspect(mx(n(1), mx(p("u"), n(3))).normalize(), content="max 3 u")
  // An explicit level dominated by an offset of a parameter disappears.
  inspect(mx(n(1), p("u").succ()).normalize(), content="succ u")
  inspect(imx(p("u"), p("v").succ()).normalize(), content="max u (succ v)")
  inspect(
    mx(p("u"), p("v")).succ().normalize(),
    content="max (succ u) (succ v)",
  )
}

///|
test "Level: is_equivalent" {
  let u = p("u")
  let v = p("v")
  let w = p("w")
  assert_true(@kernel.Level::is_equivalent(mx(u, v), mx(v, u)))
  assert_true(@kernel.Level::is_equivalent(mx(u, u.succ()), u.succ()))
  assert_true(@kernel.Level::is_equivalent(imx(u, v.succ()), mx(u, v.succ())))
  assert_true(@kernel.Level::is_equivalent(imx(u, u), u))
  assert_true(@kernel.Level::is_equivalent(mx(u, n(0)), u))
  assert_true(!@kernel.Level::is_equivalent(u, v))
  assert_true(!@kernel.Level::is_equivalent(u, u.succ()))
  assert_true(!@kernel.Level::is_equivalent(imx(u, v), mx(u, v)))
  // Needs the canonical form: the cheap normalizer leaves these different.
  let lhs = imx(u, imx(v, w))
  let rhs = imx(mx(u, v), w)
  assert_true(lhs.normalize() != rhs.normalize())
  assert_true(@kernel.Level::is_equivalent(lhs, rhs))
}

///|
test "Level: is_geq" {
  let u = p("u")
  let v = p("v")
  assert_true(@kernel.Level::is_geq(u.succ(), u))
  assert_true(@kernel.Level::is_geq(mx(u, v), u))
  assert_true(@kernel.Level::is_geq(u, n(0)))
  assert_true(!@kernel.Level::is_geq(n(0), u))
  assert_true(!@kernel.Level::is_geq(u, u.succ()))
  assert_true(!@kernel.Level::is_geq(u, v))
  assert_true(@kernel.Level::is_geq(imx(u, v), v))
  assert_true(!@kernel.Level::is_geq(v, imx(u, v)))
  // From the Lean docs: imax 2 v ≤ max 2 v.
  assert_true(@kernel.Level::is_geq(mx(n(2), v), imx(n(2), v)))
  assert_true(@kernel.Level::is_geq(n(3), n(2)))
  assert_true(!@kernel.Level::is_geq(n(2), n(3)))
}
