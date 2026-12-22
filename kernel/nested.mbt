// Nested inductive types, and the entry point `Environment::add_inductive`.
// Port of `elim_nested_inductive_fn`, `elim_nested_inductive_result` and
// `environment::add_inductive` in `kernel/inductive.cpp`.
//
// A nested occurrence `I Ds is` (with `I` an existing inductive whose
// parameters `Ds` mention the types being declared) is replaced by an
// auxiliary type `_nested.I_k As is` added to the mutual declaration. After
// that declaration is checked, the auxiliary types are translated back.

///|
let name_nested : Name = n_("_nested")

///|
/// `a ++ b` as names: `x.y ++ z.w = x.y.z.w`.
pub fn Name::append(self : Name, other : Name) -> Name {
  match other.node {
    Anonymous => self
    Str(p, s) => self.append(p).str(s)
    Num(p, i) => self.append(p).num(i)
  }
}

///|
/// `Expr::replace` with a callback that may fail.
fn replace_or_raise(
  e : Expr,
  f : (Expr, Int32) -> Expr? raise KernelError,
) -> Expr raise KernelError {
  let mut err : KernelError? = None
  let r = e.replace((t, offset) => {
    if err is Some(_) {
      return Some(t)
    }
    f(t, offset) catch {
      ex => {
        err = Some(ex)
        Some(t)
      }
    }
  })
  if err is Some(ex) {
    raise ex
  }
  r
}

///|
fn strip_mdata(e : Expr) -> Expr {
  e.replace((t, _) => {
    match t {
      MData(_, b) => Some(strip_mdata(b))
      _ => None
    }
  })
}

///|
fn check_no_loose_bvars(e : Expr) -> Unit raise KernelError {
  if e.has_loose_bvars() {
    raise Other("invalid declaration, it contains loose bound variables")
  }
}

///|
fn check_no_nested_aux(n : Name, e : Expr) -> Unit raise KernelError {
  let found = e.find((t, _) => {
    match t {
      Const(c, _) => name_nested.is_prefix_of(c)
      Proj(s, _, _) => name_nested.is_prefix_of(s)
      _ => false
    }
  })
  if found is Some(_) {
    raise Other(
      "invalid declaration '\{n}', it uses the reserved prefix '\{name_nested}'",
    )
  }
}

///|
priv struct ElimNested {
  env : Environment
  nparams : Int32
  ngen : NameGenerator
  params_lctx : LocalCtx
  params : Array[Expr]
  /// `(I Ds, auxI_name)`; the expressions mention the free variables `params`.
  nested_aux : Array[(Expr, Name)]
  lvls : Array[Level]
  new_types : Array[InductiveType]
  mut next_idx : Int32
}

///|
fn ElimNested::mk_unique_name(self : ElimNested, n : Name) -> Name {
  while true {
    let r = n.append_index_after(self.next_idx)
    self.next_idx += 1
    if !self.env.contains(r) {
      return r
    }
  }
  abort("unreachable")
}

///|
fn ElimNested::replace_params(
  self : ElimNested,
  e : Expr,
  as_ : Array[Expr],
) -> Expr {
  e.abstract_(as_).instantiate_rev(self.params)
}

///|
/// If `e` is `I Ds is` with `I` an existing inductive and `Ds` mentioning the
/// new types, return `I`'s value.
fn ElimNested::is_nested_inductive_app(
  self : ElimNested,
  e : Expr,
) -> InductiveVal? raise KernelError {
  guard e is App(_, _) else { return None }
  guard e.get_app_fn() is Const(fn_name, _) else { return None }
  guard self.env.find(fn_name) is Some(InductInfo(info)) else { return None }
  let (_, args) = e.get_app_args()
  if info.num_params > args.length() {
    return None
  }
  let mut is_nested = false
  let mut loose_bvars = false
  for i in 0..<info.num_params {
    if args[i].has_loose_bvars() {
      loose_bvars = true
    }
    let occ = args[i].find((t, _) => {
      t is Const(c, _) && self.new_types.iter().any(it => it.name == c)
    })
    if occ is Some(_) {
      is_nested = true
    }
  }
  if !is_nested {
    return None
  }
  if loose_bvars {
    raise Other(
      "invalid nested inductive datatype '\{fn_name}', nested inductive datatypes parameters cannot contain local variables.",
    )
  }
  Some(info)
}

///|
fn ElimNested::instantiate_pi_params(
  e0 : Expr,
  nparams : Int32,
  params : ArrayView[Expr],
) -> Expr raise KernelError {
  let mut e = e0
  for _ in 0..<nparams {
    guard e is Pi(_, _, b, _) else {
      raise Other("invalid nested inductive datatype, ill-formed declaration")
    }
    e = b
  }
  e.instantiate_rev(params)
}

///|
/// If `e` is a nested occurrence `I Ds is`, return `Iaux As is`, creating the
/// auxiliary types for `I`'s whole mutual block on first use.
fn ElimNested::replace_if_nested(
  self : ElimNested,
  lctx : LocalCtx,
  as_ : Array[Expr],
  e : Expr,
) -> Expr? raise KernelError {
  guard self.is_nested_inductive_app(e) is Some(i_val) else { return None }
  let (fn_, args) = e.get_app_args()
  guard! fn_ is Const(i_name, i_lvls)
  let i_nparams = i_val.num_params
  // Occurrences differing only in `mdata` share one auxiliary type.
  for i in 0..<i_nparams {
    args[i] = strip_mdata(args[i])
  }
  let i_as = Expr::mk_app(fn_, args[:i_nparams])
  let i_params = self.replace_params(i_as, as_)
  for p in self.nested_aux {
    if p.0.is_equal(i_params, compare_binders=true) {
      let aux_i = Expr::mk_app(Expr::const_(p.1, self.lvls), as_)
      return Some(Expr::mk_app(aux_i, args[i_nparams:]))
    }
  }
  let mut result : Expr? = None
  for j_name in i_val.all {
    guard self.env.get(j_name) is InductInfo(j_info) else {
      raise Other("'\{j_name}' is not an inductive type")
    }
    let j_as = Expr::mk_app(Expr::const_(j_name, i_lvls), args[:i_nparams])
    let aux_j_name = self.mk_unique_name(name_nested.append(j_name))
    let aux_j_type = lctx.mk_pi(
      as_,
      ElimNested::instantiate_pi_params(
        j_info.cv.type_.instantiate_lparams(j_info.cv.lparams, i_lvls),
        i_nparams,
        args[:i_nparams],
      ),
    )
    self.nested_aux.push((self.replace_params(j_as, as_), aux_j_name))
    if j_name == i_name {
      let aux_i = Expr::mk_app(Expr::const_(aux_j_name, self.lvls), as_)
      result = Some(Expr::mk_app(aux_i, args[i_nparams:]))
    }
    let aux_ctors = []
    for j_ctor_name in j_info.ctors {
      let j_ctor_info = self.env.get(j_ctor_name)
      // Still mentions `J`; fixed when this new type is processed in turn.
      let t = lctx.mk_pi(
        as_,
        ElimNested::instantiate_pi_params(
          j_ctor_info.type_().instantiate_lparams(j_ctor_info.lparams(), i_lvls),
          i_nparams,
          args[:i_nparams],
        ),
      )
      aux_ctors.push(Constructor::{
        name: j_ctor_name.replace_prefix(j_name, aux_j_name),
        type_: t,
      })
    }
    // Eta and projections are turned off in the translation, and the
    // impredicativity / large elimination flags follow the outer type.
    self.new_types.push(
      InductiveType::new(
        aux_j_name,
        aux_j_type,
        aux_ctors,
        is_impredicative=self.new_types[0].is_impredicative ||
          j_info.is_impredicative,
        is_k=j_info.is_k,
        has_projections=false,
        has_eta=false,
        has_large_elim=self.new_types[0].has_large_elim && j_info.has_large_elim,
      ),
    )
  }
  result
}

///|
fn ElimNested::get_params(
  self : ElimNested,
  type0 : Expr,
  lctx : LocalCtx,
  params : Array[Expr],
) -> Expr raise KernelError {
  let mut type_ = type0
  for _ in 0..<self.nparams {
    guard type_ is Pi(n, d, b, bi) else {
      raise Other(
        "invalid inductive datatype declaration, incorrect number of parameters",
      )
    }
    let p = lctx.mk_local_decl(self.ngen.fresh(), n, d, bi~)
    params.push(p)
    type_ = b.instantiate1(p)
  }
  type_
}

///|
fn ElimNested::run(self : ElimNested) -> Unit raise KernelError {
  if self.new_types.is_empty() {
    raise Other(
      "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type.",
    )
  }
  ignore(
    self.get_params(self.new_types[0].type_, self.params_lctx, self.params),
  )
  let mut qhead = 0
  while qhead < self.new_types.length() {
    let ind_type = self.new_types[qhead]
    let new_ctors = []
    for ctor in ind_type.ctors {
      // Parameters are re-created per constructor to keep its binder infos.
      let lctx = LocalCtx::new()
      let as_ = []
      let t = self.get_params(ctor.type_, lctx, as_)
      let new_t = replace_or_raise(t, (e, _) => {
        self.replace_if_nested(lctx, as_, e)
      })
      new_ctors.push(Constructor::{
        name: ctor.name,
        type_: lctx.mk_pi(as_, new_t),
      })
    }
    self.new_types[qhead] = { ..ind_type, ctors: new_ctors, }
    qhead += 1
  }
}

///|
fn ElimNested::aux2nested(self : ElimNested, n : Name) -> Expr? {
  for p in self.nested_aux {
    if p.1 == n {
      return Some(p.0)
    }
  }
  None
}

///|
/// If `c` is a constructor of an auxiliary type, return the nested occurrence
/// and the auxiliary type's name.
fn ElimNested::get_nested_if_aux_ctor(
  self : ElimNested,
  aux_env : Environment,
  c : Name,
) -> (Expr, Name)? {
  guard aux_env.find(c) is Some(CtorInfo(cv)) else { return None }
  guard self.aux2nested(cv.induct) is Some(nested) else { return None }
  Some((nested, cv.induct))
}

///|
fn ElimNested::restore_ctor_name(
  self : ElimNested,
  aux_env : Environment,
  ctor_name : Name,
) -> Name raise KernelError {
  guard self.get_nested_if_aux_ctor(aux_env, ctor_name) is Some((nested, aux_i)) else {
    raise Other(
      "failed to restore nested inductive types, '\{ctor_name}' is not a constructor of an auxiliary type",
    )
  }
  guard nested.get_app_fn() is Const(i, _) else {
    raise Other(
      "failed to restore nested inductive types, nested occurrence is not an inductive type application",
    )
  }
  ctor_name.replace_prefix(aux_i, i)
}

///|
/// Replace auxiliary types, their constructors and recursors by the original
/// nested occurrences in `e` (a type or rule under the parameter binders).
fn ElimNested::restore_nested(
  self : ElimNested,
  e0 : Expr,
  aux_env : Environment,
  aux_rec_name_map : Map[Name, Name],
) -> Expr raise KernelError {
  let lctx = LocalCtx::new()
  let as_ = []
  let pi = e0 is Pi(_, _, _, _)
  let mut e = e0
  for _ in 0..<self.params.length() {
    match e {
      Pi(n, d, b, bi) | Lam(n, d, b, bi) => {
        let a = lctx.mk_local_decl(self.ngen.fresh(), n, d, bi~)
        as_.push(a)
        e = b.instantiate1(a)
      }
      _ =>
        raise Other(
          "failed to restore nested inductive types, fewer binders than parameters",
        )
    }
  }
  let np = self.params.length()
  e = replace_or_raise(e, (t, _) => {
    if t is Const(c, ls) && aux_rec_name_map.get(c) is Some(rec_name) {
      return Some(Expr::const_(rec_name, ls))
    }
    guard t.get_app_fn() is Const(fn_name, fn_lvls) else { return None }
    if self.aux2nested(fn_name) is Some(nested) {
      let (_, args) = t.get_app_args()
      if args.length() < np {
        raise Other(
          "failed to restore nested inductive types, auxiliary type is not applied to all parameters",
        )
      }
      let new_t = nested.abstract_(self.params).instantiate_rev(as_)
      return Some(Expr::mk_app(new_t, args[np:]))
    }
    if self.get_nested_if_aux_ctor(aux_env, fn_name)
      is Some((nested, aux_i_name)) {
      let (_, args) = t.get_app_args()
      if args.length() < np {
        raise Other(
          "failed to restore nested inductive types, auxiliary constructor is not applied to all parameters",
        )
      }
      let new_nested = nested.abstract_(self.params).instantiate_rev(as_)
      let (i, i_args) = new_nested.get_app_args()
      guard i is Const(i_name, i_lvls) else {
        raise Other(
          "failed to restore nested inductive types, nested occurrence is not an inductive type application",
        )
      }
      ignore(fn_lvls)
      let new_fn = Expr::const_(
        fn_name.replace_prefix(aux_i_name, i_name),
        i_lvls,
      )
      return Some(Expr::mk_app(Expr::mk_app(new_fn, i_args), args[np:]))
    }
    None
  })
  if pi {
    lctx.mk_pi(as_, e)
  } else {
    lctx.mk_lambda(as_, e)
  }
}

///|
/// Names of the auxiliary recursors and their new names `<main>.rec_<i>`.
fn mk_aux_rec_name_map(
  aux_env : Environment,
  types : Array[InductiveType],
) -> (Array[Name], Map[Name, Name]) raise KernelError {
  let main_name = types[0].name
  guard aux_env.get(main_name) is InductInfo(main_info) else {
    abort("mk_aux_rec_name_map")
  }
  let old_rec_names = []
  let rec_map = Map([])
  let mut next_idx = 1
  for i, ind_name in main_info.all {
    if i >= types.length() {
      let old = mk_rec_name(ind_name)
      old_rec_names.push(old)
      rec_map[old] = mk_rec_name(main_name).append_index_after(next_idx)
      next_idx += 1
    }
  }
  (old_rec_names, rec_map)
}

///|
/// Check a (mutual, possibly nested) inductive declaration and add the types,
/// constructors and recursors.
pub fn Environment::add_inductive(
  self : Environment,
  lparams : Array[Name],
  nparams : Int32,
  types : Array[InductiveType],
  is_unsafe : Bool,
) -> Environment raise KernelError {
  for ind_type in types {
    check_no_mvar_no_fvar(ind_type.name, ind_type.type_)
    check_no_loose_bvars(ind_type.type_)
    check_no_nested_aux(ind_type.name, ind_type.type_)
    for ctor in ind_type.ctors {
      check_no_mvar_no_fvar(ctor.name, ctor.type_)
      check_no_loose_bvars(ctor.type_)
      check_no_nested_aux(ctor.name, ctor.type_)
    }
  }
  check_uniform_ind_occs(nparams, lparams, types)
  let elim : ElimNested = {
    env: self,
    nparams,
    ngen: NameGenerator::new(n_("_nested_fresh")),
    params_lctx: LocalCtx::new(),
    params: [],
    nested_aux: [],
    lvls: lparams_to_levels(lparams),
    new_types: types.copy(),
    next_idx: 1,
  }
  elim.run()
  let nnested = elim.nested_aux.length()
  let aux_env = AddInductive::new(
    self,
    lparams,
    nparams,
    elim.new_types,
    is_unsafe,
    nnested,
  ).run()
  if nnested == 0 {
    return aux_env
  }
  // Translate the auxiliary types back to nested occurrences.
  let all_ind_names = types.map(t => t.name)
  let (aux_rec_names, aux_rec_name_map) = mk_aux_rec_name_map(aux_env, types)
  let safety : DefinitionSafety = if is_unsafe { Unsafe } else { Safe }
  let mut new_env = self
  let new_rec_names = []
  let process_rec = (rec_name : Name) => {
    let new_rec_name = aux_rec_name_map.get(rec_name).unwrap_or(rec_name)
    guard aux_env.get(rec_name) is RecInfo(rec_val) else {
      abort("process_rec")
    }
    let new_rec_type = elim.restore_nested(
      rec_val.cv.type_,
      aux_env,
      aux_rec_name_map,
    )
    let new_rules = []
    for rule in rec_val.rules {
      let new_rhs = elim.restore_nested(rule.rhs, aux_env, aux_rec_name_map)
      let new_ctor = if new_rec_name != rec_name {
        elim.restore_ctor_name(aux_env, rule.ctor)
      } else {
        rule.ctor
      }
      new_rules.push({ ctor: new_ctor, nfields: rule.nfields, rhs: new_rhs, })
    }
    new_env.check_name(new_rec_name)
    new_env = new_env.add_core(
      RecInfo({
        ..rec_val,
        cv: { ..rec_val.cv, name: new_rec_name, type_: new_rec_type, },
        all: all_ind_names,
        rules: new_rules,
      }),
    )
    new_rec_names.push(new_rec_name)
  }
  for ind_type in types {
    guard aux_env.get(ind_type.name) is InductInfo(ind_val) else {
      abort("add_inductive")
    }
    new_env.check_name(ind_type.name)
    new_env = new_env.add_core(InductInfo({ ..ind_val, all: all_ind_names, }))
  }
  // The parameters `Ds` of nested occurrences do not appear in the auxiliary
  // declaration, so check them here.
  let tc = TypeChecker::new(new_env, lctx=elim.params_lctx, safety~)
  for p in elim.nested_aux {
    ignore(tc.check(p.0, lparams))
  }
  for ind_type in types {
    guard aux_env.get(ind_type.name) is InductInfo(ind_val) else {
      abort("add_inductive")
    }
    for ctor_name in ind_val.ctors {
      guard aux_env.get(ctor_name) is CtorInfo(ctor_val) else {
        abort("add_inductive")
      }
      let new_type = elim.restore_nested(ctor_val.cv.type_, aux_env, Map([]))
      new_env.check_name(ctor_name)
      new_env = new_env.add_core(
        CtorInfo({ ..ctor_val, cv: { ..ctor_val.cv, type_: new_type, }, }),
      )
    }
    process_rec(mk_rec_name(ind_type.name))
  }
  for aux_rec in aux_rec_names {
    process_rec(aux_rec)
  }
  // Defensive re-check of everything `restore_nested` rewrote.
  let tc = TypeChecker::new(new_env, safety~)
  for ind_type in types {
    for ctor in ind_type.ctors {
      ignore(tc.check(new_env.get(ctor.name).type_(), lparams))
    }
  }
  for rec_name in new_rec_names {
    guard new_env.get(rec_name) is RecInfo(rec_val) else { abort("recheck") }
    ignore(tc.check(rec_val.cv.type_, rec_val.cv.lparams))
    for rule in rec_val.rules {
      ignore(tc.check(rule.rhs, rec_val.cv.lparams))
    }
  }
  new_env
}
