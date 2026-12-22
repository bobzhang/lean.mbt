///|
fn nm(s : String) -> @kernel.Name {
  @kernel.Name::from_string(s)
}

///|
fn cnst(s : String) -> @kernel.Expr {
  @kernel.Expr::const_(nm(s), [])
}

///|
test "Expr: loose bvar range" {
  let b0 = @kernel.Expr::bvar(0)
  let b2 = @kernel.Expr::bvar(2)
  assert_eq(b0.lbr(), 1)
  assert_eq(b2.lbr(), 3)
  // fun x => #0 is closed; fun x => #2 still has loose #1.
  let nat = cnst("Nat")
  assert_eq(@kernel.Expr::lam(nm("x"), nat, b0).lbr(), 0)
  assert_eq(@kernel.Expr::lam(nm("x"), nat, b2).lbr(), 2)
  // The domain is outside the binder.
  assert_eq(@kernel.Expr::pi(nm("x"), b0, nat).lbr(), 1)
  assert_eq(
    @kernel.Expr::let_(nm("x"), nat, b2, @kernel.Expr::bvar(1)).lbr(),
    3,
  )
}

///|
test "Expr: flags" {
  let u = @kernel.Level::param(nm("u"))
  let e = @kernel.Expr::app(
    @kernel.Expr::const_(nm("List"), [u]),
    @kernel.Expr::fvar(nm("x")),
  )
  assert_true(e.has_level_param())
  assert_true(e.has_fvar())
  assert_true(!e.has_mvar())
  assert_true(@kernel.Expr::mvar(nm("m")).has_expr_mvar())
  assert_true(@kernel.Expr::sort(@kernel.Level::mvar(nm("l"))).has_level_mvar())
}

///|
test "Expr: equality ignores binder names and info by default" {
  let nat = cnst("Nat")
  let a = @kernel.Expr::lam(nm("x"), nat, @kernel.Expr::bvar(0))
  let b = @kernel.Expr::lam(nm("y"), nat, @kernel.Expr::bvar(0), bi=Implicit)
  assert_eq(a, b)
  assert_eq(a.h(), b.h())
  assert_true(!@kernel.Expr::is_equal(a, b, compare_binders=true))
  assert_true(
    a != @kernel.Expr::lam(nm("x"), cnst("Int"), @kernel.Expr::bvar(0)),
  )
}

///|
test "Expr: equality on shared DAGs is not exponential" {
  // Two separately built towers `f t t` of depth 60: 2^60 leaves if unshared.
  let mut x = cnst("a")
  let mut y = cnst("a")
  for _ in 0..<60 {
    x = @kernel.Expr::mk_app(cnst("f"), [x, x])
    y = @kernel.Expr::mk_app(cnst("f"), [y, y])
  }
  assert_true(!physical_equal(x, y))
  assert_eq(x, y)
}

///|
test "Expr: application spine helpers" {
  let f = cnst("f")
  let e = @kernel.Expr::mk_app(f, [cnst("a"), cnst("b"), cnst("c")])
  assert_eq(e.get_app_num_args(), 3)
  assert_eq(e.get_app_fn(), f)
  let (head, args) = e.get_app_args()
  assert_eq(head, f)
  assert_eq(args, [cnst("a"), cnst("b"), cnst("c")])
  let (_, rev) = e.get_app_rev_args()
  assert_eq(rev, [cnst("c"), cnst("b"), cnst("a")])
  assert_eq(@kernel.Expr::mk_rev_app(f, rev), e)
}

///|
test "Expr: printing" {
  let nat = cnst("Nat")
  let id = @kernel.Expr::lam(
    nm("α"),
    @kernel.Expr::sort(@kernel.Level::param(nm("u"))),
    @kernel.Expr::lam(nm("a"), @kernel.Expr::bvar(0), @kernel.Expr::bvar(0)),
    bi=Implicit,
  )
  inspect(id, content="fun {α : Sort u} => fun (a : #0) => #0")
  inspect(
    @kernel.Expr::arrow(nat, @kernel.expr_prop),
    content="(a : Nat) -> Prop",
  )
  inspect(
    @kernel.Expr::nat_lit(12345678901234567890N),
    content="12345678901234567890",
  )
  inspect(@kernel.Expr::proj(nm("Prod"), 0, cnst("p")), content="p.Prod.1")
}

///|
test "Expr: literal types" {
  inspect(@kernel.NatVal(1N).type_(), content="Nat")
  inspect(@kernel.StrVal("hi").type_(), content="String")
}

///|
test "Expr: update helpers preserve identity" {
  let a = cnst("a")
  let e = @kernel.Expr::app(cnst("f"), a)
  guard e is App(f, x) else { fail("expected an application") }
  assert_true(physical_equal(e.update_app(f, x), e))
  assert_true(!physical_equal(e.update_app(f, cnst("b")), e))
}
