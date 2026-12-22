// The Lean kernel type checker. Port of `kernel/type_checker.{h,cpp}`.
//
// `infer_type_core(e, infer_only)`: with `infer_only = false` the term is also
// type checked; with `true` only its type is computed (assuming it is well
// typed). `whnf`, `is_def_eq` and their helpers follow the C++ closely,
// including the order in which reductions and shortcuts are tried.

///|
pub struct TypeChecker {
  env : Environment
  lctx : LocalCtx
  ngen : NameGenerator
  safety : DefinitionSafety
  /// When set, `check` rejects universe parameters not in this list.
  mut lparams : Array[Name]?
  /// Set while checking an argument wrapped in `eagerReduce`.
  mut eager_reduce : Bool
  infer_cache_check : Map[Expr, Expr]
  infer_cache_infer : Map[Expr, Expr]
  whnf_core_cache : Map[Expr, Expr]
  whnf_cache : Map[Expr, Expr]
  /// `is_def_eq` positive / negative caches (pairs ordered by hash).
  eqv_success : Set[(Expr, Expr)]
  eqv_failure : Set[(Expr, Expr)]
  unfold_cache : Map[Expr, Expr]
  unit_like_cache : Map[Expr, Bool]
}

///|
pub fn TypeChecker::new(
  env : Environment,
  lctx~ : LocalCtx = LocalCtx::new(),
  safety~ : DefinitionSafety = Safe,
) -> TypeChecker {
  {
    env,
    lctx,
    ngen: NameGenerator::new(name_kernel_fresh),
    safety,
    lparams: None,
    eager_reduce: false,
    infer_cache_check: Map([]),
    infer_cache_infer: Map([]),
    whnf_core_cache: Map([]),
    whnf_cache: Map([]),
    eqv_success: Set([]),
    eqv_failure: Set([]),
    unfold_cache: Map([]),
    unit_like_cache: Map([]),
  }
}

///|
fn TypeChecker::fresh_local(
  self : TypeChecker,
  user_name : Name,
  type_ : Expr,
  bi : BinderInfo,
) -> Expr {
  self.lctx.mk_local_decl(self.ngen.fresh(), user_name, type_, bi~)
}

// ---------------------------------------------------------------------------
// Type inference
// ---------------------------------------------------------------------------

///|
fn TypeChecker::ensure_sort_core(
  self : TypeChecker,
  e : Expr,
  s : Expr,
) -> Expr raise KernelError {
  if e is Sort(_) {
    return e
  }
  let e2 = self.whnf(e)
  if e2 is Sort(_) {
    e2
  } else {
    raise TypeExpected(s)
  }
}

///|
fn TypeChecker::ensure_pi_core(
  self : TypeChecker,
  e : Expr,
  s : Expr,
) -> Expr raise KernelError {
  if e is Pi(_, _, _, _) {
    return e
  }
  let e2 = self.whnf(e)
  if e2 is Pi(_, _, _, _) {
    e2
  } else {
    raise FunctionExpected(s)
  }
}

///|
/// Weak head normalize `e` and make sure it is a sort; `s` is used for errors.
pub fn TypeChecker::ensure_sort(
  self : TypeChecker,
  e : Expr,
  s~ : Expr = e,
) -> Expr raise KernelError {
  self.ensure_sort_core(e, s)
}

///|
fn TypeChecker::check_level(
  self : TypeChecker,
  l : Level,
) -> Unit raise KernelError {
  if self.lparams is Some(ps) && l.get_undef_param(ps) is Some(n) {
    raise Other(
      "invalid reference to undefined universe level parameter '\{n}'",
    )
  }
}

///|
fn TypeChecker::infer_fvar(
  self : TypeChecker,
  e : Expr,
) -> Expr raise KernelError {
  match self.lctx.find(e) {
    Some(d) => d.type_
    None => raise Other("unknown free variable")
  }
}

///|
fn TypeChecker::infer_constant(
  self : TypeChecker,
  e : Expr,
  infer_only : Bool,
) -> Expr raise KernelError {
  guard! e is Const(n, ls)
  let info = self.env.get(n)
  let ps = info.lparams()
  if ps.length() != ls.length() {
    raise Other(
      "incorrect number of universe levels parameters for '\{n}', #\{ps.length()} expected, #\{ls.length()} provided",
    )
  }
  if !infer_only {
    if info.is_unsafe() && !(self.safety is Unsafe) {
      raise Other("invalid declaration, it uses unsafe declaration '\{n}'")
    }
    if info is DefnInfo(v) && v.safety is Partial && self.safety is Safe {
      raise Other(
        "invalid declaration, safe declaration must not contain partial declaration '\{n}'",
      )
    }
    for l in ls {
      self.check_level(l)
    }
  }
  info.instantiate_type_lparams(ls)
}

///|
fn TypeChecker::infer_lambda(
  self : TypeChecker,
  e0 : Expr,
  infer_only : Bool,
) -> Expr raise KernelError {
  let fvars : Array[Expr] = []
  let mut e = e0
  while e is Lam(n, d0, b, bi) {
    let d = d0.instantiate_rev(fvars)
    if !infer_only {
      ignore(self.ensure_sort_core(self.infer_type_core(d, false), d))
    }
    fvars.push(self.fresh_local(n, d, bi))
    e = b
  }
  let r = self
    .infer_type_core(e.instantiate_rev(fvars), infer_only)
    .cheap_beta_reduce()
  self.lctx.mk_pi(fvars, r)
}

///|
fn TypeChecker::infer_pi(
  self : TypeChecker,
  e0 : Expr,
  infer_only : Bool,
) -> Expr raise KernelError {
  let fvars : Array[Expr] = []
  let us : Array[Level] = []
  let mut e = e0
  while e is Pi(n, d0, b, bi) {
    let d = d0.instantiate_rev(fvars)
    let t1 = self.ensure_sort_core(self.infer_type_core(d, infer_only), d)
    guard! t1 is Sort(u)
    us.push(u)
    fvars.push(self.fresh_local(n, d, bi))
    e = b
  }
  let body = e.instantiate_rev(fvars)
  let s = self.ensure_sort_core(self.infer_type_core(body, infer_only), body)
  guard! s is Sort(r0)
  let mut r = r0
  for i = us.length() - 1; i >= 0; i = i - 1 {
    r = Level::imax(us[i], r)
  }
  Expr::sort(r)
}

///|
fn is_eager_reduce(e : Expr) -> Bool {
  e.get_app_fn().is_const_of(name_eager_reduce) && e.get_app_num_args() == 2
}

///|
fn TypeChecker::infer_app(
  self : TypeChecker,
  e : Expr,
  infer_only : Bool,
) -> Expr raise KernelError {
  if !infer_only {
    guard! e is App(f, a)
    let f_type = self.ensure_pi_core(self.infer_type_core(f, false), e)
    let a_type = self.infer_type_core(a, false)
    guard! f_type is Pi(_, d_type, body, _)
    let ok = if is_eager_reduce(a) {
      let saved = self.eager_reduce
      self.eager_reduce = true
      errdefer {
        self.eager_reduce = saved
      }
      let r = self.is_def_eq(a_type, d_type)
      self.eager_reduce = saved
      r
    } else {
      self.is_def_eq(a_type, d_type)
    }
    if !ok {
      raise AppTypeMismatch(e, f_type, a_type)
    }
    body.instantiate1(a)
  } else {
    let (f, args) = e.get_app_args()
    let mut f_type = self.infer_type_core(f, true)
    let mut j = 0
    let nargs = args.length()
    for i in 0..<nargs {
      match f_type {
        Pi(_, _, b, _) => f_type = b
        _ => {
          f_type = f_type.instantiate_rev(args[j:i])
          f_type = self.ensure_pi_core(f_type, e)
          guard! f_type is Pi(_, _, b, _)
          f_type = b
          j = i
        }
      }
    }
    f_type.instantiate_rev(args[j:nargs])
  }
}

///|
fn TypeChecker::infer_let(
  self : TypeChecker,
  e0 : Expr,
  infer_only : Bool,
) -> Expr raise KernelError {
  let fvars : Array[Expr] = []
  let mut e = e0
  while e is Let(n, t0, v0, b, nondep) {
    let t = t0.instantiate_rev(fvars)
    let v = v0.instantiate_rev(fvars)
    if !infer_only {
      ignore(self.ensure_sort_core(self.infer_type_core(t, false), t))
      let v_type = self.infer_type_core(v, false)
      if !self.is_def_eq(v_type, t) {
        raise DefTypeMismatch(n, v_type, t)
      }
    }
    fvars.push(self.lctx.mk_let_decl(self.ngen.fresh(), n, t, v, nondep~))
    e = b
  }
  let r = self
    .infer_type_core(e.instantiate_rev(fvars), infer_only)
    .cheap_beta_reduce()
  self.lctx.mk_pi(fvars, r, remove_dead_let=true)
}

///|
fn TypeChecker::infer_proj(
  self : TypeChecker,
  e : Expr,
  infer_only : Bool,
) -> Expr raise KernelError {
  guard! e is Proj(sname, idx, struct_)
  let type_ = self.whnf(self.infer_type_core(struct_, infer_only))
  let (head, args) = type_.get_app_args()
  guard head is Const(i_name, i_levels) else { raise InvalidProj(e) }
  if i_name != sname {
    raise InvalidProj(e)
  }
  guard self.env.get(i_name) is InductInfo(i_val) else { raise InvalidProj(e) }
  if !i_val.has_projections || args.length() != i_val.num_params {
    raise InvalidProj(e)
  }
  let c_info = self.env.get(i_val.ctors[0])
  let mut r = c_info.instantiate_type_lparams(i_levels)
  for i in 0..<i_val.num_params {
    r = self.whnf(r)
    guard r is Pi(_, _, b, _) else { raise InvalidProj(e) }
    r = b.instantiate1(args[i])
  }
  for i in 0..<idx {
    r = self.whnf(r)
    guard r is Pi(_, _, b, _) else { raise InvalidProj(e) }
    r = if b.has_loose_bvars() {
      b.instantiate1(Expr::proj(i_name, i, struct_))
    } else {
      b
    }
  }
  r = self.whnf(r)
  guard r is Pi(_, d, _, _) else { raise InvalidProj(e) }
  d
}

///|
fn TypeChecker::infer_type_core(
  self : TypeChecker,
  e : Expr,
  infer_only : Bool,
) -> Expr raise KernelError {
  if e.has_loose_bvars() {
    raise Other(
      "type checker does not support loose bound variables, replace them with free variables before invoking it",
    )
  }
  let cache = if infer_only {
    self.infer_cache_infer
  } else {
    self.infer_cache_check
  }
  if cache.get(e) is Some(r) {
    return r
  }
  let r = match e {
    Lit(l) => l.type_()
    MData(_, x) => self.infer_type_core(x, infer_only)
    Proj(_, _, _) => self.infer_proj(e, infer_only)
    FVar(_) => self.infer_fvar(e)
    MVar(_) =>
      raise Other("kernel type checker does not support meta variables")
    BVar(_) => abort("infer_type_core: unexpected bound variable")
    Sort(l) => {
      if !infer_only {
        self.check_level(l)
      }
      Expr::sort(l.succ())
    }
    Const(_, _) => self.infer_constant(e, infer_only)
    Lam(_, _, _, _) => self.infer_lambda(e, infer_only)
    Pi(_, _, _, _) => self.infer_pi(e, infer_only)
    App(_, _) => self.infer_app(e, infer_only)
    Let(_, _, _, _, _) => self.infer_let(e, infer_only)
  }
  cache[e] = r
  r
}

///|
/// The type of `e`, assuming `e` is well typed.
pub fn TypeChecker::infer(
  self : TypeChecker,
  e : Expr,
) -> Expr raise KernelError {
  self.infer_type_core(e, true)
}

///|
/// Type check `e` (universe parameters must be in `lps`) and return its type.
pub fn TypeChecker::check(
  self : TypeChecker,
  e : Expr,
  lps : Array[Name],
) -> Expr raise KernelError {
  let saved = self.lparams
  self.lparams = Some(lps)
  errdefer {
    self.lparams = saved
  }
  let r = self.infer_type_core(e, false)
  self.lparams = saved
  r
}

///|
/// Is `e` a proposition (is its type `Prop`, up to level normalization)?
pub fn TypeChecker::is_prop(
  self : TypeChecker,
  e : Expr,
) -> Bool raise KernelError {
  let s = self.ensure_sort(self.infer(e))
  guard! s is Sort(l)
  l.normalizes_to_zero()
}

// ---------------------------------------------------------------------------
// Weak head normalization
// ---------------------------------------------------------------------------

///|
fn TypeChecker::reduce_recursor(
  self : TypeChecker,
  e : Expr,
  cheap_rec : Bool,
  cheap_proj : Bool,
) -> Expr? raise KernelError {
  if self.env.quot_initialized && self.quot_reduce_rec(e) is Some(r) {
    return Some(r)
  }
  self.inductive_reduce_rec(e, cheap_rec, cheap_proj)
}

///|
fn TypeChecker::whnf_fvar(
  self : TypeChecker,
  e : Expr,
  cheap_rec : Bool,
  cheap_proj : Bool,
) -> Expr raise KernelError {
  match self.lctx.find(e) {
    Some(d) =>
      match d.get_value() {
        Some(v) => self.whnf_core(v, cheap_rec~, cheap_proj~) // zeta
        None => e
      }
    None => e
  }
}

///|
fn TypeChecker::reduce_proj_core(
  self : TypeChecker,
  c : Expr,
  sname : Name,
  idx : Int32,
) -> Expr? raise KernelError {
  match c {
    // `String` and `ByteArray` have eta; a string's second field (a proof) does not reduce.
    Lit(StrVal(s)) =>
      return if sname == name_string && idx == 0 {
        Some(string_lit_bytes(s))
      } else {
        None
      }
    Lit(ByteArrayVal(bs)) =>
      return if sname == name_byte_array && idx == 0 {
        Some(byte_array_lit_data(bs))
      } else {
        None
      }
    _ => ()
  }
  let (mk, args) = c.get_app_args()
  guard mk is Const(mk_name, _) else { return None }
  guard self.env.get(mk_name) is CtorInfo(mk_val) else { return None }
  if mk_val.induct != sname {
    return None
  }
  let i = mk_val.num_params + idx
  if i < args.length() {
    Some(args[i])
  } else {
    None
  }
}

///|
fn TypeChecker::reduce_proj(
  self : TypeChecker,
  e : Expr,
  cheap_rec : Bool,
  cheap_proj : Bool,
) -> Expr? raise KernelError {
  guard! e is Proj(sname, idx, s)
  let c = if cheap_proj {
    self.whnf_core(s, cheap_rec~, cheap_proj~)
  } else {
    self.whnf(s)
  }
  self.reduce_proj_core(c, sname, idx)
}

///|
fn TypeChecker::is_let_fvar(self : TypeChecker, e : Expr) -> Bool {
  match self.lctx.find(e) {
    Some(d) => d.get_value() is Some(_)
    None => false
  }
}

///|
/// Weak head normal form without delta reduction (no unfolding of definitions).
/// `cheap_rec` / `cheap_proj`: use `whnf_core` instead of `whnf` on recursor
/// major premises / projected structures.
pub fn TypeChecker::whnf_core(
  self : TypeChecker,
  e : Expr,
  cheap_rec~ : Bool = false,
  cheap_proj~ : Bool = false,
) -> Expr raise KernelError {
  self.whnf_core_cached(e, cheap_rec, cheap_proj, true)
}

///|
fn TypeChecker::whnf_core_cached(
  self : TypeChecker,
  e : Expr,
  cheap_rec : Bool,
  cheap_proj : Bool,
  update_cache : Bool,
) -> Expr raise KernelError {
  match e {
    BVar(_)
    | Sort(_)
    | MVar(_)
    | Pi(_, _, _, _)
    | Const(_, _)
    | Lam(_, _, _, _)
    | Lit(_) => return e
    MData(_, x) =>
      return self.whnf_core_cached(x, cheap_rec, cheap_proj, update_cache)
    FVar(_) => if !self.is_let_fvar(e) { return e }
    App(_, _) | Let(_, _, _, _, _) | Proj(_, _, _) => ()
  }
  if self.whnf_core_cache.get(e) is Some(r) {
    return r
  }
  let r = match e {
    FVar(_) => return self.whnf_fvar(e, cheap_rec, cheap_proj)
    Proj(_, _, _) =>
      match self.reduce_proj(e, cheap_rec, cheap_proj) {
        Some(m) => self.whnf_core_cached(m, cheap_rec, cheap_proj, true)
        None => e
      }
    App(_, _) => {
      let f0 = e.get_app_fn()
      let f = self.whnf_core(f0, cheap_rec~, cheap_proj~)
      // Common case: the head is already in whnf and not a lambda (a
      // constant, say). Try iota/quotient reduction without collecting the
      // arguments first.
      if physical_equal(f, f0) && !(f is Lam(_, _, _, _)) {
        match self.reduce_recursor(e, cheap_rec, cheap_proj) {
          Some(r) =>
            return self.whnf_core_cached(r, cheap_rec, cheap_proj, false)
          None => return e
        }
      }
      let (_, rev_args) = e.get_app_rev_args()
      if f is Lam(_, _, _, _) {
        // Beta-reduce as many arguments as there are leading lambdas.
        let num_args = rev_args.length()
        let mut body = f
        let mut m = 0
        while m < num_args && body is Lam(_, _, b, _) {
          body = b
          m += 1
        }
        let reduced = body.instantiate(rev_args[num_args - m:])
        self.whnf_core_cached(
          Expr::mk_rev_app(reduced, rev_args[:num_args - m]),
          cheap_rec,
          cheap_proj,
          false,
        )
      } else if f == f0 {
        match self.reduce_recursor(e, cheap_rec, cheap_proj) {
          // iota-reduction and quotient reduction
          Some(r) =>
            return self.whnf_core_cached(r, cheap_rec, cheap_proj, false)
          None => return e
        }
      } else {
        self.whnf_core_cached(
          Expr::mk_rev_app(f, rev_args),
          cheap_rec,
          cheap_proj,
          false,
        )
      }
    }
    Let(_, _, v, b, _) =>
      self.whnf_core_cached(b.instantiate1(v), cheap_rec, cheap_proj, false)
    _ => abort("whnf_core: unreachable")
  }
  if update_cache && !cheap_rec && !cheap_proj {
    self.whnf_core_cache[e] = r
  }
  r
}

///|
/// The definition to unfold if `e`'s head is an unfoldable constant.
fn TypeChecker::is_delta(self : TypeChecker, e : Expr) -> ConstantInfo? {
  match e.get_app_fn() {
    Const(n, ls) =>
      match self.env.find(n) {
        Some(info) if info.has_value() && ls.length() == info.lparams().length() =>
          Some(info)
        _ => None
      }
    _ => None
  }
}

///|
fn TypeChecker::unfold_definition_core(self : TypeChecker, e : Expr) -> Expr? {
  guard e is Const(_, ls) else { return None }
  guard self.is_delta(e) is Some(d) else { return None }
  if ls.is_empty() {
    return Some(d.instantiate_value_lparams(ls))
  }
  if self.unfold_cache.get(e) is Some(r) {
    return Some(r)
  }
  let r = d.instantiate_value_lparams(ls)
  self.unfold_cache[e] = r
  Some(r)
}

///|
/// Unfold the head constant of `e`, if it is a definition.
pub fn TypeChecker::unfold_definition(self : TypeChecker, e : Expr) -> Expr? {
  if e is App(_, _) {
    let (f0, rev_args) = e.get_app_rev_args()
    match self.unfold_definition_core(f0) {
      Some(f) => Some(Expr::mk_rev_app(f, rev_args))
      None => None
    }
  } else {
    self.unfold_definition_core(e)
  }
}

///|
/// Weak head normal form (with delta reduction and `Nat` literal arithmetic).
pub fn TypeChecker::whnf(
  self : TypeChecker,
  e : Expr,
) -> Expr raise KernelError {
  match e {
    BVar(_) | Sort(_) | MVar(_) | Pi(_, _, _, _) | Lit(_) => return e
    MData(_, x) => return self.whnf(x)
    FVar(_) => if !self.is_let_fvar(e) { return e }
    _ => ()
  }
  if self.whnf_cache.get(e) is Some(r) {
    return r
  }
  let mut t = e
  while true {
    let t1 = self.whnf_core(t)
    if self.reduce_nat(t1) is Some(v) {
      self.whnf_cache[e] = v
      return v
    }
    match self.unfold_definition(t1) {
      Some(next) => t = next
      None => {
        self.whnf_cache[e] = t1
        return t1
      }
    }
  }
  abort("unreachable")
}

// ---------------------------------------------------------------------------
// Definitional equality
// ---------------------------------------------------------------------------

///|
fn TypeChecker::is_def_eq_binding(
  self : TypeChecker,
  t0 : Expr,
  s0 : Expr,
) -> Bool raise KernelError {
  let is_lam = t0 is Lam(_, _, _, _)
  let subst : Array[Expr] = []
  let mut t = t0
  let mut s = s0
  while true {
    let (td, tb, sn, sd, sb, sbi) = match (t, s) {
      (Lam(_, td, tb, _), Lam(sn, sd, sb, sbi))
      | (Pi(_, td, tb, _), Pi(sn, sd, sb, sbi)) => (td, tb, sn, sd, sb, sbi)
      _ => break
    }
    if (t is Lam(_, _, _, _)) != is_lam {
      break
    }
    let mut var_s_type : Expr? = None
    if td != sd {
      let st = sd.instantiate_rev(subst)
      var_s_type = Some(st)
      if !self.is_def_eq(td.instantiate_rev(subst), st) {
        return false
      }
    }
    if tb.has_loose_bvars() || sb.has_loose_bvars() {
      let st = match var_s_type {
        Some(st) => st
        None => sd.instantiate_rev(subst)
      }
      subst.push(self.fresh_local(sn, st, sbi))
    } else {
      subst.push(expr_dont_care)
    }
    t = tb
    s = sb
  }
  self.is_def_eq(t.instantiate_rev(subst), s.instantiate_rev(subst))
}

///|
fn levels_def_eq(ls1 : Array[Level], ls2 : Array[Level]) -> Bool {
  if ls1.length() != ls2.length() {
    return false
  }
  for i in 0..<ls1.length() {
    if !Level::is_equivalent(ls1[i], ls2[i]) {
      return false
    }
  }
  true
}

///|
/// The easy cases of `is_def_eq`: `Some(result)` or `None` if undecided.
fn TypeChecker::quick_is_def_eq(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool? raise KernelError {
  if t == s || self.succeeded_before(t, s) {
    return Some(true)
  }
  match (t, s) {
    (Lam(_, _, _, _), Lam(_, _, _, _)) | (Pi(_, _, _, _), Pi(_, _, _, _)) =>
      Some(self.is_def_eq_binding(t, s))
    (Sort(l1), Sort(l2)) => Some(Level::is_equivalent(l1, l2))
    (MData(_, x), MData(_, y)) => Some(self.is_def_eq(x, y))
    (Lit(a), Lit(b)) => Some(a == b)
    _ => None
  }
}

///|
fn TypeChecker::is_def_eq_args(
  self : TypeChecker,
  t0 : Expr,
  s0 : Expr,
) -> Bool raise KernelError {
  let mut t = t0
  let mut s = s0
  while true {
    match (t, s) {
      (App(tf, ta), App(sf, sa)) => {
        if !self.is_def_eq(ta, sa) {
          return false
        }
        t = tf
        s = sf
      }
      _ => break
    }
  }
  !(t is App(_, _)) && !(s is App(_, _))
}

///|
/// For a partially applied recursor of a K-like or structure type, eta-expand
/// up to the major premise and iota-reduce (lean4#12520).
fn TypeChecker::eta_expand_iota_reduce_recursor(
  self : TypeChecker,
  s : Expr,
) -> Expr? raise KernelError {
  let (s_fn, s_args) = s.get_app_args()
  guard s_fn is Const(fn_name, _) else { return None }
  guard self.env.get(fn_name) is RecInfo(rec_val) else { return None }
  if s_args.length() > rec_val.major_idx() {
    return None
  }
  if !rec_val.k && !self.env.has_eta(rec_val.major_induct()) {
    return None
  }
  let n_exps = rec_val.major_idx() + 1 - s_args.length()
  let mut s_type = self.whnf(self.infer(s))
  let fvars : Array[Expr] = []
  for _ in 0..<n_exps {
    guard s_type is Pi(n, d, b, bi) else { return None }
    let fvar = self.fresh_local(n, d, bi)
    fvars.push(fvar)
    s_type = self.whnf(b.instantiate1(fvar))
  }
  match self.inductive_reduce_rec(Expr::mk_app(s, fvars), false, false) {
    Some(r) => Some(self.lctx.mk_lambda(fvars, r))
    None => None
  }
}

///|
fn TypeChecker::try_eta_expansion_core(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  if t is Lam(_, _, _, _) && !(s is Lam(_, _, _, _)) {
    let s_type = self.whnf(self.infer(s))
    guard s_type is Pi(n, d, _, bi) else { return false }
    let new_s = Expr::lam(n, d, Expr::app(s, Expr::bvar(0)), bi~)
    self.is_def_eq(t, new_s)
  } else {
    match self.eta_expand_iota_reduce_recursor(s) {
      Some(new_s) => self.is_def_eq(t, new_s)
      None => false
    }
  }
}

///|
fn TypeChecker::try_eta_expansion(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  self.try_eta_expansion_core(t, s) || self.try_eta_expansion_core(s, t)
}

///|
/// Structure eta: is `s` of the form `mk t.1 ... t.n`?
fn TypeChecker::try_eta_struct_core(
  self : TypeChecker,
  t0 : Expr,
  s0 : Expr,
) -> Bool raise KernelError {
  guard s0.get_app_fn() is Const(sf_name, _) else { return false }
  guard self.env.get(sf_name) is CtorInfo(sf_val) else { return false }
  if !self.env.has_eta(sf_val.induct) {
    return false
  }
  let t_type = self.infer(t0)
  let mut s_type = self.infer(s0)
  if !self.is_def_eq(t_type, s_type) {
    return false
  }
  let mut t = t0
  let mut s = s0
  let num_ctor_args = sf_val.num_params + sf_val.num_fields
  if s.get_app_num_args() < num_ctor_args {
    let fvars : Array[Expr] = []
    while s_type is Pi(n, d, b, bi) {
      let x = self.fresh_local(n, d, bi)
      fvars.push(x)
      s_type = b.instantiate1(x)
    }
    t = Expr::mk_app(t, fvars)
    s = Expr::mk_app(s, fvars)
  }
  let (_, s_args) = s.get_app_args()
  for i in sf_val.num_params..<s_args.length() {
    let proj = Expr::proj(sf_val.induct, i - sf_val.num_params, t)
    if !self.is_def_eq(proj, s_args[i]) {
      return false
    }
  }
  true
}

///|
fn TypeChecker::try_eta_struct(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  self.try_eta_struct_core(t, s) || self.try_eta_struct_core(s, t)
}

///|
fn TypeChecker::is_def_eq_app(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  if !(t is App(_, _)) || !(s is App(_, _)) {
    return false
  }
  let (t_fn, t_args) = t.get_app_args()
  let (s_fn, s_args) = s.get_app_args()
  if t_args.length() != s_args.length() || !self.is_def_eq(t_fn, s_fn) {
    return false
  }
  for i in 0..<t_args.length() {
    if !self.is_def_eq(t_args[i], s_args[i]) {
      return false
    }
  }
  true
}

///|
/// Proof irrelevance: two proofs of the same proposition are equal.
fn TypeChecker::is_def_eq_proof_irrel(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool? raise KernelError {
  let t_type = self.infer(t)
  if !self.is_prop(t_type) {
    return None
  }
  let s_type = self.infer(s)
  Some(self.is_def_eq(t_type, s_type))
}

///|
fn pair_key(t : Expr, s : Expr) -> (Expr, Expr) {
  if t.h() <= s.h() {
    (t, s)
  } else {
    (s, t)
  }
}

///|
fn pair_in(set : Set[(Expr, Expr)], t : Expr, s : Expr) -> Bool {
  if t.h() == s.h() {
    set.contains((t, s)) || set.contains((s, t))
  } else {
    set.contains(pair_key(t, s))
  }
}

///|
fn TypeChecker::failed_before(self : TypeChecker, t : Expr, s : Expr) -> Bool {
  pair_in(self.eqv_failure, t, s)
}

///|
fn TypeChecker::cache_failure(self : TypeChecker, t : Expr, s : Expr) -> Unit {
  self.eqv_failure.insert(pair_key(t, s))
}

///|
fn TypeChecker::succeeded_before(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool {
  pair_in(self.eqv_success, t, s)
}

///|
fn TypeChecker::cache_success(self : TypeChecker, t : Expr, s : Expr) -> Unit {
  self.eqv_success.insert(pair_key(t, s))
}

///|
/// `s.i a ...` that `whnf_core` can reduce.
fn TypeChecker::try_unfold_proj_app(
  self : TypeChecker,
  e : Expr,
) -> Expr? raise KernelError {
  if e.get_app_fn() is Proj(_, _, _) {
    let e_new = self.whnf_core(e)
    if e_new != e {
      return Some(e_new)
    }
  }
  None
}

///|
priv enum ReductionStatus {
  Continue
  DefUnknown
  DefEqual
  DefDiff
}

///|
/// The two sides of a lazy delta reduction, updated in place.
priv struct DeltaPair {
  mut t : Expr
  mut s : Expr
}

///|
fn TypeChecker::unfold_whnf_core(
  self : TypeChecker,
  e : Expr,
) -> Expr raise KernelError {
  guard self.unfold_definition(e) is Some(u) else {
    abort("lazy delta: is_delta succeeded but unfold failed")
  }
  self.whnf_core(u, cheap_proj=true)
}

///|
fn TypeChecker::lazy_delta_reduction_step(
  self : TypeChecker,
  p : DeltaPair,
) -> ReductionStatus raise KernelError {
  let d_t = self.is_delta(p.t)
  let d_s = self.is_delta(p.s)
  match (d_t, d_s) {
    (None, None) => return DefUnknown
    (Some(_), None) =>
      // Prefer unfolding a projection application on the other side.
      match self.try_unfold_proj_app(p.s) {
        Some(s2) => p.s = s2
        None => p.t = self.unfold_whnf_core(p.t)
      }
    (None, Some(_)) =>
      match self.try_unfold_proj_app(p.t) {
        Some(t2) => p.t = t2
        None => p.s = self.unfold_whnf_core(p.s)
      }
    (Some(dt), Some(ds)) => {
      let c = ReducibilityHints::compare_hints(dt.hints(), ds.hints())
      if c < 0 {
        p.t = self.unfold_whnf_core(p.t)
      } else if c > 0 {
        p.s = self.unfold_whnf_core(p.s)
      } else {
        // Same definition with regular hints: try the arguments before unfolding.
        if p.t is App(_, _) &&
          p.s is App(_, _) &&
          dt.name() == ds.name() &&
          dt.hints() is Regular(_) {
          if !self.failed_before(p.t, p.s) {
            guard! p.t.get_app_fn() is Const(_, tls)
            guard! p.s.get_app_fn() is Const(_, sls)
            if levels_def_eq(tls, sls) && self.is_def_eq_args(p.t, p.s) {
              return DefEqual
            } else {
              self.cache_failure(p.t, p.s)
            }
          }
        }
        p.t = self.unfold_whnf_core(p.t)
        p.s = self.unfold_whnf_core(p.s)
      }
    }
  }
  match self.quick_is_def_eq(p.t, p.s) {
    Some(true) => DefEqual
    Some(false) => DefDiff
    None => Continue
  }
}

///|
fn is_nat_zero(t : Expr) -> Bool {
  is_const0(t, name_nat_zero) || (t is Lit(NatVal(v)) && v.is_zero())
}

///|
fn is_nat_succ(t : Expr) -> Expr? {
  if t is Lit(NatVal(v)) && !v.is_zero() {
    return Some(Expr::nat_lit(v - 1N))
  }
  if t is App(f, a) && is_const0(f, name_nat_succ) {
    return Some(a)
  }
  None
}

///|
fn TypeChecker::is_def_eq_offset(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool? raise KernelError {
  if is_nat_zero(t) && is_nat_zero(s) {
    return Some(true)
  }
  match (is_nat_succ(t), is_nat_succ(s)) {
    (Some(pt), Some(ps)) => Some(self.is_def_eq_core(pt, ps))
    _ => None
  }
}

///|
fn TypeChecker::lazy_delta_reduction(
  self : TypeChecker,
  p : DeltaPair,
) -> Bool? raise KernelError {
  while true {
    if self.is_def_eq_offset(p.t, p.s) is Some(r) {
      return Some(r)
    }
    if (!p.t.has_fvar() && !p.s.has_fvar()) || self.eager_reduce {
      if self.reduce_nat(p.t) is Some(tv) {
        return Some(self.is_def_eq_core(tv, p.s))
      } else if self.reduce_nat(p.s) is Some(sv) {
        return Some(self.is_def_eq_core(p.t, sv))
      }
    }
    match self.lazy_delta_reduction_step(p) {
      Continue => ()
      DefUnknown => return None
      DefEqual => return Some(true)
      DefDiff => return Some(false)
    }
  }
  None
}

///|
/// `t.idx =?= s.idx`: lazily unfold `t` and `s` before projecting.
fn TypeChecker::lazy_delta_proj_reduction(
  self : TypeChecker,
  p : DeltaPair,
  sname : Name,
  idx : Int32,
) -> Bool raise KernelError {
  while true {
    match self.lazy_delta_reduction_step(p) {
      Continue => ()
      DefEqual => return true
      DefUnknown | DefDiff => {
        if self.reduce_proj_core(p.t, sname, idx) is Some(t) &&
          self.reduce_proj_core(p.s, sname, idx) is Some(s) {
          return self.is_def_eq_core(t, s)
        }
        return self.is_def_eq_core(p.t, p.s)
      }
    }
  }
  false
}

///|
fn TypeChecker::is_unit_like(
  self : TypeChecker,
  t : Expr,
) -> Bool raise KernelError {
  if self.unit_like_cache.get(t) is Some(r) {
    return r
  }
  let r = self.is_unit_like_core(t)
  self.unit_like_cache[t] = r
  r
}

///|
/// `t` is `A1 -> ... -> An -> I As` where `I` is a structure all of whose
/// fields are propositions or themselves unit-like.
fn TypeChecker::is_unit_like_core(
  self : TypeChecker,
  t : Expr,
) -> Bool raise KernelError {
  let mut i_type = self.whnf(t)
  while i_type is Pi(n, d, b, bi) {
    let x = self.fresh_local(n, d, bi)
    i_type = self.whnf(b.instantiate1(x))
  }
  let (head, args) = i_type.get_app_args()
  guard head is Const(i_name, i_levels) else { return false }
  if !self.env.has_eta(i_name) {
    return false
  }
  guard! self.env.get(i_name) is InductInfo(i_val)
  let ctor = self.env.get(i_val.ctors[0])
  let mut ctor_ty = ctor.type_().instantiate_lparams(ctor.lparams(), i_levels)
  for _ in 0..<args.length() {
    guard ctor_ty is Pi(_, _, b, _) else { return false }
    ctor_ty = b
  }
  ctor_ty = ctor_ty.instantiate_rev(args)
  while ctor_ty is Pi(n, d, b, bi) {
    if !self.is_prop(d) && !self.is_unit_like(d) {
      return false
    }
    let x = self.fresh_local(n, d, bi)
    ctor_ty = self.whnf(b.instantiate1(x))
  }
  true
}

///|
fn TypeChecker::is_def_eq_unit_like(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  let t_type = self.whnf(self.infer(t))
  if !self.is_unit_like(t_type) {
    return false
  }
  self.is_def_eq_core(t_type, self.infer(s))
}

///|
fn TypeChecker::is_def_eq_core(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  if self.quick_is_def_eq(t, s) is Some(r) {
    return r
  }
  // Proofs by reflection (`decide`): fully reduce a closed `t` against `Bool.true`.
  if (!t.has_fvar() || self.eager_reduce) && s.is_const_of(name_bool_true) {
    if self.whnf(t).is_const_of(name_bool_true) {
      return true
    }
  }
  if self.is_def_eq_proof_irrel(t, s) is Some(r) {
    return r
  }
  // `whnf_core` with cheap projections, so `a.i =?= b.i` first tries `a =?= b`.
  let t_n = self.whnf_core(t, cheap_proj=true)
  let s_n = self.whnf_core(s, cheap_proj=true)
  if !physical_equal(t_n, t) || !physical_equal(s_n, s) {
    if self.quick_is_def_eq(t_n, s_n) is Some(r) {
      return r
    }
  }
  let p = { t: t_n, s: s_n, }
  if self.lazy_delta_reduction(p) is Some(r) {
    return r
  }
  let t_n = p.t
  let s_n = p.s
  match (t_n, s_n) {
    (Const(n1, ls1), Const(n2, ls2)) if n1 == n2 && levels_def_eq(ls1, ls2) =>
      return true
    (FVar(n1), FVar(n2)) if n1 == n2 => return true
    (Proj(sn1, i1, tc), Proj(sn2, i2, sc)) if sn1 == sn2 && i1 == i2 =>
      if self.lazy_delta_proj_reduction({ t: tc, s: sc, }, sn1, i1) {
        return true
      }
    _ => ()
  }
  // `whnf_core` again, now using `whnf` on projected structures.
  let t_nn = self.whnf_core(t_n)
  let s_nn = self.whnf_core(s_n)
  if !physical_equal(t_nn, t_n) || !physical_equal(s_nn, s_n) {
    return self.is_def_eq_core(t_nn, s_nn)
  }
  self.is_def_eq_app(t_n, s_n) ||
  self.try_eta_expansion(t_n, s_n) ||
  self.try_eta_struct(t_n, s_n) ||
  self.is_def_eq_unit_like(t_n, s_n)
}

///|
/// Are `t` and `s` definitionally equal?
pub fn TypeChecker::is_def_eq(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  let r = self.is_def_eq_core(t, s)
  if r {
    self.cache_success(t, s)
  }
  r
}
