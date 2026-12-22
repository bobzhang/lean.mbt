// Iota reduction: recursors applied to constructors.
// Port of `inductive_reduce_rec` and helpers from `kernel/inductive.{h,cpp}`.

///|
/// `C params` for the first constructor `C` of `induct_val`, given `type = I params indices`.
fn mk_nullary_cnstr(
  induct_val : InductiveVal,
  type_ : Expr,
  num_params : Int32,
) -> Expr? {
  let (d, args) = type_.get_app_args()
  guard d is Const(_, ls) else { return None }
  guard induct_val.ctors.get(0) is Some(c) else { return None }
  Some(
    Expr::mk_app(
      Expr::const_(c, ls),
      args[:@cmp.minimum(num_params, args.length())],
    ),
  )
}

///|
/// For K-like types, replace `e : I params indices` by the nullary constructor when types agree.
fn TypeChecker::to_cnstr_when_k(
  self : TypeChecker,
  induct_val : InductiveVal,
  num_params : Int32,
  e : Expr,
  cheap_rec : Bool,
  cheap_proj : Bool,
) -> Expr raise KernelError {
  let app_type = self.rec_whnf(self.infer(e), cheap_rec, cheap_proj)
  if !app_type.get_app_fn().is_const_of(induct_val.cv.name) {
    return e
  }
  guard mk_nullary_cnstr(induct_val, app_type, num_params) is Some(new_cnstr) else {
    return e
  }
  let new_type = self.infer(new_cnstr)
  if !self.is_def_eq(app_type, new_type) {
    return e
  }
  new_cnstr
}

///|
/// `mk e.1 ... e.n` for `e` of structure type `e_type`.
fn TypeChecker::expand_eta_struct(
  self : TypeChecker,
  induct_val : InductiveVal,
  e_type : Expr,
  e : Expr,
) -> Expr raise KernelError {
  let (i, args) = e_type.get_app_args()
  guard i is Const(i_name, ls) else { return e }
  guard induct_val.ctors.get(0) is Some(ctor_name) else { return e }
  guard self.env.get(ctor_name) is CtorInfo(ctor_val) else { return e }
  let mut result = Expr::mk_app(
    Expr::const_(ctor_name, ls),
    args[:@cmp.minimum(ctor_val.num_params, args.length())],
  )
  for f in 0..<ctor_val.num_fields {
    result = Expr::app(result, Expr::proj(i_name, f, e))
  }
  result
}

///|
fn TypeChecker::to_cnstr_when_structure(
  self : TypeChecker,
  induct_val : InductiveVal,
  e : Expr,
  cheap_rec : Bool,
  cheap_proj : Bool,
) -> Expr raise KernelError {
  if !induct_val.has_eta || self.env.is_constructor_app(e) is Some(_) {
    return e
  }
  let e_type = self.rec_whnf(self.infer(e), cheap_rec, cheap_proj)
  if !e_type.get_app_fn().is_const_of(induct_val.cv.name) {
    return e
  }
  self.expand_eta_struct(induct_val, e_type, e)
}

///|
/// The normalizer used on major premises.
fn TypeChecker::rec_whnf(
  self : TypeChecker,
  e : Expr,
  cheap_rec : Bool,
  cheap_proj : Bool,
) -> Expr raise KernelError {
  if cheap_rec {
    self.whnf_core(e, cheap_rec~, cheap_proj~)
  } else {
    self.whnf(e)
  }
}

///|
fn get_rec_rule_for(rec_val : RecursorVal, major : Expr) -> RecursorRule? {
  guard major.get_app_fn() is Const(n, _) else { return None }
  for rule in rec_val.rules {
    if rule.ctor == n {
      return Some(rule)
    }
  }
  None
}

///|
/// `I.rec params motives minors indices (C ... fields) extra ↦ rhs[fields] extra`.
fn TypeChecker::inductive_reduce_rec(
  self : TypeChecker,
  e : Expr,
  cheap_rec : Bool,
  cheap_proj : Bool,
) -> Expr? raise KernelError {
  guard e.get_app_fn() is Const(rec_name, rec_levels) else { return None }
  guard self.env.find(rec_name) is Some(RecInfo(rec_val)) else { return None }
  let (_, rec_args) = e.get_app_args()
  if rec_val.rules.is_empty() {
    return None
  }
  guard self.env.find(rec_val.major_induct()) is Some(InductInfo(induct_val)) else {
    return None
  }
  if !induct_val.has_large_elim {
    return None
  }
  let major_idx = rec_val.major_idx()
  if major_idx >= rec_args.length() {
    return None
  }
  let mut major = rec_args[major_idx]
  if rec_val.k {
    major = self.to_cnstr_when_k(
      induct_val,
      rec_val.num_params,
      major,
      cheap_rec,
      cheap_proj,
    )
  }
  if !self.is_prop(self.infer(major)) {
    major = self.rec_whnf(major, cheap_rec, cheap_proj)
  }
  match major {
    Lit(NatVal(v)) => major = nat_lit_to_constructor(v)
    _ =>
      major = self.to_cnstr_when_structure(
        induct_val, major, cheap_rec, cheap_proj,
      )
  }
  guard get_rec_rule_for(rec_val, major) is Some(rule) else { return None }
  let (_, major_args) = major.get_app_args()
  if rule.nfields > major_args.length() {
    return None
  }
  if rec_levels.length() != rec_val.cv.lparams.length() {
    return None
  }
  // The rule's rhs starts with lambdas for params, motives, minors and fields.
  let rhs_args : Array[Expr] = []
  for i in 0..<(rec_val.num_params + rec_val.num_motives + rec_val.num_minors) {
    rhs_args.push(rec_args[i])
  }
  // With nested inductives the constructor may have more params than the recursor.
  let nparams = major_args.length() - rule.nfields
  for i in nparams..<major_args.length() {
    rhs_args.push(major_args[i])
  }
  let mut rhs = rule.rhs
  for _ in 0..<rhs_args.length() {
    guard rhs is Lam(_, _, b, _) else {
      raise Other("ill-formed recursor rule for '\{rule.ctor}'")
    }
    rhs = b
  }
  rhs = rhs
    .instantiate_lparams(rec_val.cv.lparams, rec_levels)
    .instantiate_rev(rhs_args)
  if rec_args.length() > major_idx + 1 {
    rhs = Expr::mk_app(rhs, rec_args[major_idx + 1:])
  }
  Some(rhs)
}
