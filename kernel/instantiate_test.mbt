///|
fn bv(i : Int32) -> @kernel.Expr {
  @kernel.Expr::bvar(i)
}

///|
fn ap(f : @kernel.Expr, args : Array[@kernel.Expr]) -> @kernel.Expr {
  @kernel.Expr::mk_app(f, args)
}

///|
test "instantiate replaces #0 and lowers the rest" {
  // f #0 #1 [#0 := a]  =  f a #0
  let e = ap(cnst("f"), [bv(0), bv(1)])
  assert_eq(e.instantiate1(cnst("a")), ap(cnst("f"), [cnst("a"), bv(0)]))
  // Under a binder the index shifts: fun x => f #1 #0
  let lam = @kernel.Expr::lam(nm("x"), cnst("T"), ap(cnst("f"), [bv(1), bv(0)]))
  assert_eq(
    lam.instantiate1(cnst("a")),
    @kernel.Expr::lam(nm("x"), cnst("T"), ap(cnst("f"), [cnst("a"), bv(0)])),
  )
}

///|
test "instantiate lifts the substituted term under binders" {
  // (fun x => #1) [#0 := #5]  =  fun x => #6
  let lam = @kernel.Expr::lam(nm("x"), cnst("T"), bv(1))
  assert_eq(
    lam.instantiate1(bv(5)),
    @kernel.Expr::lam(nm("x"), cnst("T"), bv(6)),
  )
}

///|
test "instantiate with several values and instantiate_rev" {
  let e = ap(cnst("f"), [bv(0), bv(1), bv(2)])
  assert_eq(
    e.instantiate([cnst("a"), cnst("b")]),
    ap(cnst("f"), [cnst("a"), cnst("b"), bv(0)]),
  )
  assert_eq(
    e.instantiate_rev([cnst("a"), cnst("b")]),
    ap(cnst("f"), [cnst("b"), cnst("a"), bv(0)]),
  )
}

///|
test "abstract is the inverse of instantiate_rev" {
  let x = @kernel.Expr::fvar(nm("_x"))
  let y = @kernel.Expr::fvar(nm("_y"))
  let e = ap(cnst("g"), [
    x,
    y,
    @kernel.Expr::lam(nm("z"), cnst("T"), ap(x, [bv(0)])),
  ])
  let abs = e.abstract_([x, y])
  assert_eq(
    abs,
    ap(cnst("g"), [
      bv(1),
      bv(0),
      @kernel.Expr::lam(nm("z"), cnst("T"), ap(bv(2), [bv(0)])),
    ]),
  )
  assert_eq(abs.instantiate_rev([x, y]), e)
}

///|
test "lift / lower / has_loose_bvar" {
  let e = @kernel.Expr::lam(nm("x"), bv(0), ap(bv(0), [bv(2)]))
  // Loose variables are #0 (domain) and #1 (body's #2).
  assert_true(e.has_loose_bvar(0))
  assert_true(e.has_loose_bvar(1))
  assert_true(!e.has_loose_bvar(2))
  let lifted = e.lift_loose_bvars(1, 3)
  assert_eq(lifted, @kernel.Expr::lam(nm("x"), bv(0), ap(bv(0), [bv(5)])))
  assert_eq(lifted.lower_loose_bvars(4, 3), e)
}

///|
test "beta reduction" {
  // (fun x y => f y x) a b  ~>  f b a
  let k = @kernel.Expr::lam(
    nm("x"),
    cnst("T"),
    @kernel.Expr::lam(nm("y"), cnst("T"), ap(cnst("f"), [bv(0), bv(1)])),
  )
  assert_eq(
    ap(k, [cnst("a"), cnst("b")]).head_beta(),
    ap(cnst("f"), [cnst("b"), cnst("a")]),
  )
  // Over-application keeps the extra arguments.
  assert_eq(
    ap(k, [cnst("a"), cnst("b"), cnst("c")]).head_beta(),
    ap(cnst("f"), [cnst("b"), cnst("a"), cnst("c")]),
  )
  // Under-application leaves a lambda.
  assert_eq(
    ap(k, [cnst("a")]).head_beta(),
    @kernel.Expr::lam(nm("y"), cnst("T"), ap(cnst("f"), [bv(0), cnst("a")])),
  )
  // cheap_beta_reduce: (fun x y => x) a b ~> a
  let fst = @kernel.Expr::lam(
    nm("x"),
    cnst("T"),
    @kernel.Expr::lam(nm("y"), cnst("T"), bv(1)),
  )
  assert_eq(ap(fst, [cnst("a"), cnst("b")]).cheap_beta_reduce(), cnst("a"))
}

///|
test "instantiate_lparams" {
  let u = @kernel.Level::param(nm("u"))
  let e = @kernel.Expr::pi(
    nm("α"),
    @kernel.Expr::sort(u),
    @kernel.Expr::const_(nm("List"), [u]),
  )
  let r = e.instantiate_lparams([nm("u")], [@kernel.Level::of_int(1)])
  inspect(r, content="(α : Type) -> List.{1}")
  assert_true(!r.has_level_param())
}

///|
test "traversals stay linear on shared DAGs" {
  let mut x = bv(0)
  for _ in 0..<60 {
    x = ap(cnst("f"), [x, x])
  }
  let y = x.instantiate1(cnst("a"))
  assert_true(!y.has_loose_bvars())
  assert_true(x.has_loose_bvar(0))
}
