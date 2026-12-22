// Quotient types. Port of `kernel/quot.{h,cpp}`.

///|
/// `Quot.lift f h (Quot.mk r a) ↦ f a` and `Quot.ind h (Quot.mk r a) ↦ h a`.
fn TypeChecker::quot_reduce_rec(
  self : TypeChecker,
  e : Expr,
) -> Expr? raise KernelError {
  guard e.get_app_fn() is Const(fn_name, _) else { return None }
  let (mk_pos, arg_pos) = if fn_name == name_quot_lift {
    (5, 3)
  } else if fn_name == name_quot_ind {
    (4, 3)
  } else {
    return None
  }
  let (_, args) = e.get_app_args()
  if args.length() <= mk_pos {
    return None
  }
  let mk = self.whnf(args[mk_pos])
  if !mk.get_app_fn().is_const_of(name_quot_mk) || mk.get_app_num_args() != 3 {
    return None
  }
  guard! mk is App(_, a)
  let mut r = Expr::app(args[arg_pos], a)
  let elim_arity = mk_pos + 1
  if args.length() > elim_arity {
    r = Expr::mk_app(r, args[elim_arity:])
  }
  Some(r)
}

///|
/// `Eq` must be the expected inductive before quotients can be added.
fn check_eq_type(env : Environment) -> Unit raise KernelError {
  let fail = (msg : String) => Other("failed to initialize quot module, \{msg}")
  guard env.get(name_eq) is InductInfo(eq_val) else {
    raise fail("environment does not have 'Eq' type")
  }
  if eq_val.cv.lparams.length() != 1 {
    raise fail("unexpected number of universe params at 'Eq' type")
  }
  if eq_val.ctors.length() != 1 {
    raise fail("unexpected number of constructors for 'Eq' type")
  }
  let lctx = LocalCtx::new()
  let g = NameGenerator::new(n_("_quot_fresh"))
  let u = Level::param(eq_val.cv.lparams[0])
  let alpha = lctx.mk_local_decl(
    g.fresh(),
    n_("α"),
    Expr::sort(u),
    bi=Implicit,
  )
  let expected_eq_type = lctx.mk_pi(
    [alpha],
    Expr::arrow(alpha, Expr::arrow(alpha, expr_prop)),
  )
  if expected_eq_type != eq_val.cv.type_ {
    raise fail("'Eq' has an expected type")
  }
  let refl = env.get(eq_val.ctors[0])
  let u = Level::param(refl.lparams()[0])
  let alpha = lctx.mk_local_decl(
    g.fresh(),
    n_("α"),
    Expr::sort(u),
    bi=Implicit,
  )
  let a = lctx.mk_local_decl(g.fresh(), n_("a"), alpha)
  let expected_refl_type = lctx.mk_pi(
    [alpha, a],
    Expr::mk_app(Expr::const_(name_eq, [u]), [alpha, a, a]),
  )
  if refl.type_() != expected_refl_type {
    raise fail("unexpected type for 'Eq' type constructor")
  }
}

///|
/// Add `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`.
pub fn Environment::add_quot(
  self : Environment,
) -> Environment raise KernelError {
  if self.quot_initialized {
    return self
  }
  check_eq_type(self)
  for n in [name_quot, name_quot_mk, name_quot_lift, name_quot_ind] {
    if self.contains(n) {
      raise AlreadyDeclared(n)
    }
  }
  let mut env = self
  let u_name = n_("u")
  let v_name = n_("v")
  let g = NameGenerator::new(n_("_quot_fresh"))
  let u = Level::param(u_name)
  let sort_u = Expr::sort(u)
  let lctx = LocalCtx::new()
  let alpha = lctx.mk_local_decl(g.fresh(), n_("α"), sort_u, bi=Implicit)
  let r = lctx.mk_local_decl(
    g.fresh(),
    n_("r"),
    Expr::arrow(alpha, Expr::arrow(alpha, expr_prop)),
  )
  let quot = (n : Name, ps : Array[Name], t : Expr, kind : QuotKind) => {
    QuotInfo({ cv: { name: n, lparams: ps, type_: t, }, kind, })
  }
  // Quot.{u} {α : Sort u} (r : α → α → Prop) : Sort (max 1 u)
  env = env.add_core(
    quot(
      name_quot,
      [u_name],
      lctx.mk_pi([alpha, r], Expr::sort(Level::max(level_one, u))),
      Type,
    ),
  )
  let quot_r = Expr::mk_app(Expr::const_(name_quot, [u]), [alpha, r])
  let a = lctx.mk_local_decl(g.fresh(), n_("a"), alpha)
  // Quot.mk.{u} {α : Sort u} (r : α → α → Prop) (a : α) : @Quot.{u} α r
  env = env.add_core(
    quot(name_quot_mk, [u_name], lctx.mk_pi([alpha, r, a], quot_r), Ctor),
  )
  // From here on `r` is implicit.
  let lctx = LocalCtx::new()
  let alpha = lctx.mk_local_decl(g.fresh(), n_("α"), sort_u, bi=Implicit)
  let r = lctx.mk_local_decl(
    g.fresh(),
    n_("r"),
    Expr::arrow(alpha, Expr::arrow(alpha, expr_prop)),
    bi=Implicit,
  )
  let quot_r = Expr::mk_app(Expr::const_(name_quot, [u]), [alpha, r])
  let a = lctx.mk_local_decl(g.fresh(), n_("a"), alpha)
  let v = Level::param(v_name)
  let beta = lctx.mk_local_decl(g.fresh(), n_("β"), Expr::sort(v), bi=Implicit)
  let f = lctx.mk_local_decl(g.fresh(), n_("f"), Expr::arrow(alpha, beta))
  let b = lctx.mk_local_decl(g.fresh(), n_("b"), alpha)
  let r_a_b = Expr::mk_app(r, [a, b])
  let f_a_eq_f_b = Expr::mk_app(Expr::const_(name_eq, [v]), [
    beta,
    Expr::app(f, a),
    Expr::app(f, b),
  ])
  let sanity = lctx.mk_pi([a, b], Expr::arrow(r_a_b, f_a_eq_f_b))
  // Quot.lift.{u, v} {α} {r} {β : Sort v} (f : α → β) : (∀ a b, r a b → f a = f b) → Quot r → β
  env = env.add_core(
    quot(
      name_quot_lift,
      [u_name, v_name],
      lctx.mk_pi(
        [alpha, r, beta, f],
        Expr::arrow(sanity, Expr::arrow(quot_r, beta)),
      ),
      Lift,
    ),
  )
  // Quot.ind.{u} {α} {r} {β : Quot r → Prop} : (∀ a, β (Quot.mk r a)) → ∀ q, β q
  let beta = lctx.mk_local_decl(
    g.fresh(),
    n_("β"),
    Expr::arrow(quot_r, expr_prop),
    bi=Implicit,
  )
  let quot_mk_a = Expr::mk_app(Expr::const_(name_quot_mk, [u]), [alpha, r, a])
  let all_quot = lctx.mk_pi([a], Expr::app(beta, quot_mk_a))
  let q = lctx.mk_local_decl(g.fresh(), n_("q"), quot_r)
  let beta_q = Expr::app(beta, q)
  env = env.add_core(
    quot(
      name_quot_ind,
      [u_name],
      lctx.mk_pi(
        [alpha, r, beta],
        Expr::pi(n_("mk"), all_quot, lctx.mk_pi([q], beta_q)),
      ),
      Ind,
    ),
  )
  env.mark_quot_initialized()
}
