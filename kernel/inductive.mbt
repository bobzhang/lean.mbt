// Checking (mutual) inductive declarations and generating their recursors.
// Port of `add_inductive_fn` in `kernel/inductive.cpp`.

///|
fn mk_rec_name(i : Name) -> Name {
  i.str("rec")
}

///|
fn lparams_to_levels(ps : Array[Name]) -> Array[Level] {
  ps.map(Level::param)
}

///|
priv struct RecInfo {
  /// The motive for this type.
  motive : Expr
  minors : Array[Expr]
  indices : Array[Expr]
  major : Expr
}

///|
priv struct AddInductive {
  mut env : Environment
  ngen : NameGenerator
  lctx : LocalCtx
  lparams : Array[Name]
  levels : Array[Level]
  nparams : Int32
  is_unsafe : Bool
  ind_types : Array[InductiveType]
  nindices : Array[Int32]
  mut result_level : Level
  /// The resulting universe is nonzero for every instantiation.
  mut is_not_zero : Bool
  mut is_impredicative : Bool
  mut has_large_elim : Bool
  /// A free variable for each parameter.
  params : Array[Expr]
  /// `I.{levels}` for each type being declared.
  ind_consts : Array[Expr]
  has_projs : Array[Bool]
  has_eta : Array[Bool]
  mut elim_level : Level
  mut k_target : Bool
  nnested : Int32
  rec_infos : Array[RecInfo]
}

///|
fn AddInductive::new(
  env : Environment,
  lparams : Array[Name],
  nparams : Int32,
  types : Array[InductiveType],
  is_unsafe : Bool,
  nnested : Int32,
) -> AddInductive {
  {
    env,
    ngen: NameGenerator::new(n_("_ind_fresh")),
    lctx: LocalCtx::new(),
    lparams,
    levels: lparams_to_levels(lparams),
    nparams,
    is_unsafe,
    ind_types: types,
    nindices: [],
    result_level: level_zero,
    is_not_zero: false,
    is_impredicative: false,
    has_large_elim: false,
    params: [],
    ind_consts: [],
    has_projs: [],
    has_eta: [],
    elim_level: level_zero,
    k_target: false,
    nnested,
    rec_infos: [],
  }
}

///|
fn kerr(msg : String) -> KernelError {
  Other(msg)
}

///|
fn AddInductive::tc(self : AddInductive) -> TypeChecker {
  TypeChecker::new(
    self.env,
    lctx=self.lctx,
    safety=if self.is_unsafe { Unsafe } else { Safe },
  )
}

///|
fn AddInductive::mk_local_decl(
  self : AddInductive,
  n : Name,
  t : Expr,
  bi~ : BinderInfo = Default,
) -> Expr {
  self.lctx.mk_local_decl(
    self.ngen.fresh(),
    n,
    t.consume_type_annotations(),
    bi~,
  )
}

///|
/// A loc for the binder of the Pi type `t`.
fn AddInductive::mk_local_decl_for(self : AddInductive, t : Expr) -> Expr {
  guard t is Pi(n, d, _, bi) else { abort("mk_local_decl_for: Pi expected") }
  self.mk_local_decl(n, d, bi~)
}

///|
fn AddInductive::whnf(self : AddInductive, t : Expr) -> Expr raise KernelError {
  self.tc().whnf(t)
}

///|
fn AddInductive::is_def_eq(
  self : AddInductive,
  a : Expr,
  b : Expr,
) -> Bool raise KernelError {
  self.tc().is_def_eq(a, b)
}

///|
fn AddInductive::get_param_type(self : AddInductive, i : Int32) -> Expr {
  match self.lctx.find(self.params[i]) {
    Some(d) => d.type_
    None => abort("get_param_type: unknown parameter")
  }
}

///|
/// Check the types of the inductive datatypes: well typed, same parameters,
/// same result universe. Initializes `params`, `nindices`, `result_level`,
/// `ind_consts` and the impredicativity / large-elimination flags.
fn AddInductive::check_inductive_types(
  self : AddInductive,
) -> Unit raise KernelError {
  let mut first = true
  for ind_type in self.ind_types {
    let mut type_ = ind_type.type_
    self.env.check_name(ind_type.name)
    self.env.check_name(mk_rec_name(ind_type.name))
    check_no_mvar_no_fvar(ind_type.name, type_)
    ignore(self.tc().check(type_, self.lparams))
    let mut nindices = 0
    let mut i = 0
    type_ = self.whnf(type_)
    while type_ is Pi(_, d, b, _) {
      if i < self.nparams {
        if first {
          let param = self.mk_local_decl_for(type_)
          self.params.push(param)
          type_ = b.instantiate1(param)
        } else {
          if !self.is_def_eq(d, self.get_param_type(i)) {
            raise kerr("parameters of all inductive datatypes must match")
          }
          type_ = b.instantiate1(self.params[i])
        }
        i += 1
      } else {
        let loc = self.mk_local_decl_for(type_)
        type_ = b.instantiate1(loc)
        nindices += 1
      }
      type_ = self.whnf(type_)
    }
    if i != self.nparams {
      raise kerr(
        "number of parameters mismatch in inductive datatype declaration",
      )
    }
    self.nindices.push(nindices)
    let s = self.tc().ensure_sort(type_)
    guard s is Sort(lvl) else { abort("ensure_sort") }
    if first {
      self.result_level = lvl
      self.is_not_zero = lvl.is_not_zero()
      self.has_large_elim = ind_type.has_large_elim
      self.is_impredicative = ind_type.is_impredicative
      if self.is_impredicative && !lvl.normalizes_to_zero() {
        raise kerr(
          "inductive datatype marked as impredicative must always live in Prop",
        )
      }
    } else {
      if !Level::is_equivalent(lvl, self.result_level) {
        raise kerr(
          "mutually defined inductive types must live in the same universe",
        )
      }
      if ind_type.is_impredicative != self.is_impredicative {
        raise kerr(
          "mutually defined inductive types must all have the same impredicativity tag",
        )
      }
      if ind_type.has_large_elim != self.has_large_elim {
        raise kerr(
          "mutually defined inductive types must all have the same large elimination tag",
        )
      }
    }
    self.ind_consts.push(Expr::const_(ind_type.name, self.levels))
    first = false
  }
}

///|
fn AddInductive::is_ind_name(self : AddInductive, n : Name) -> Bool {
  self.ind_types.iter().any(t => t.name == n)
}

///|
/// Does a constructor argument mention one of the types being declared?
fn AddInductive::is_rec(self : AddInductive) -> Bool {
  for ind_type in self.ind_types {
    for ctor in ind_type.ctors {
      let mut t = ctor.type_
      while t is Pi(_, d, b, _) {
        let found = d.find((e, _) => e is Const(n, _) && self.is_ind_name(n))
        if found is Some(_) {
          return true
        }
        t = b
      }
    }
  }
  false
}

///|
fn AddInductive::all_names(self : AddInductive) -> Array[Name] {
  self.ind_types.map(t => t.name)
}

///|
fn AddInductive::declare_inductive_types(
  self : AddInductive,
) -> Unit raise KernelError {
  let rec_ = self.is_rec()
  let all = self.all_names()
  for idx, ind_type in self.ind_types {
    self.env.check_name(ind_type.name)
    self.env = self.env.add_core(
      InductInfo({
        cv: {
          name: ind_type.name,
          lparams: self.lparams,
          type_: ind_type.type_,
        },
        num_params: self.nparams,
        num_indices: self.nindices[idx],
        all,
        ctors: ind_type.ctors.map(c => c.name),
        num_nested: self.nnested,
        is_rec: rec_,
        is_unsafe: self.is_unsafe,
        is_impredicative: self.is_impredicative,
        is_k: self.k_target,
        has_projections: self.has_projs[idx],
        has_eta: self.has_eta[idx],
        has_large_elim: self.has_large_elim,
      }),
    )
  }
}

///|
fn AddInductive::has_ind_occ(self : AddInductive, t : Expr) -> Bool {
  t.find((e, _) => e is Const(n, _) && self.is_ind_name(n)) is Some(_)
}

///|
/// Is `t` of the form `I_i params indices`, with no declared type in the indices?
fn AddInductive::is_valid_ind_app_at(
  self : AddInductive,
  t : Expr,
  i : Int32,
) -> Bool {
  let (head, args) = t.get_app_args()
  if head != self.ind_consts[i] ||
    args.length() != self.nparams + self.nindices[i] {
    return false
  }
  for p in 0..<self.nparams {
    if self.params[p] != args[p] {
      return false
    }
  }
  // Occurrences in the indices are unsound in general (lean4#2125).
  for j in self.nparams..<args.length() {
    if self.has_ind_occ(args[j]) {
      return false
    }
  }
  true
}

///|
fn AddInductive::is_valid_ind_app(self : AddInductive, t : Expr) -> Int32? {
  for i in 0..<self.ind_types.length() {
    if self.is_valid_ind_app_at(t, i) {
      return Some(i)
    }
  }
  None
}

///|
/// If `t` is (a function type returning) a declared type, return its index.
fn AddInductive::is_rec_argument(
  self : AddInductive,
  t0 : Expr,
) -> Int32? raise KernelError {
  let mut t = self.whnf(t0)
  while t is Pi(_, _, b, _) {
    let loc = self.mk_local_decl_for(t)
    t = self.whnf(b.instantiate1(loc))
  }
  self.is_valid_ind_app(t)
}

///|
fn AddInductive::check_positivity(
  self : AddInductive,
  t0 : Expr,
  ctor_name : Name,
  arg_idx : Int32,
) -> Unit raise KernelError {
  let t = self.whnf(t0)
  if !self.has_ind_occ(t) {
    return // non-recursive argument
  }
  match t {
    Pi(_, d, b, _) => {
      if self.has_ind_occ(d) {
        raise kerr(
          "arg #\{arg_idx + 1} of '\{ctor_name}' has a non positive occurrence of the datatypes being declared",
        )
      }
      let loc = self.mk_local_decl_for(t)
      self.check_positivity(b.instantiate1(loc), ctor_name, arg_idx)
    }
    _ =>
      if self.is_valid_ind_app(t) is None {
        raise kerr(
          "arg #\{arg_idx + 1} of '\{ctor_name}' contains a non valid occurrence of the datatypes being declared",
        )
      }
  }
}

///|
/// Check constructor types: parameters, universe levels of fields,
/// positivity, and result type. The types being declared are visible only as
/// axioms here, not as inductives.
fn AddInductive::check_constructors(
  self : AddInductive,
) -> Unit raise KernelError {
  let saved_env = self.env
  errdefer {
    self.env = saved_env
  }
  for ind_type in self.ind_types {
    self.env.check_name(ind_type.name)
    self.env = self.env.add_core(
      AxiomInfo({
        cv: {
          name: ind_type.name,
          lparams: self.lparams,
          type_: ind_type.type_,
        },
        is_unsafe: self.is_unsafe,
      }),
    )
  }
  for idx, ind_type in self.ind_types {
    let found : Set[Name] = Set([])
    for ctor in ind_type.ctors {
      let n = ctor.name
      if !found.insert_and_check(n) {
        raise kerr("duplicate constructor name '\{n}'")
      }
      let mut t = ctor.type_
      self.env.check_name(n)
      check_no_mvar_no_fvar(n, t)
      ignore(self.tc().check(t, self.lparams))
      let mut i = 0
      while t is Pi(_, d, b, _) {
        if i < self.nparams {
          if !self.is_def_eq(d, self.get_param_type(i)) {
            raise kerr(
              "arg #\{i + 1} of '\{n}' does not match inductive datatypes parameters'",
            )
          }
          t = b.instantiate1(self.params[i])
        } else {
          let tc = self.tc()
          let s = tc.ensure_sort(tc.infer(d), s=d)
          guard s is Sort(sl) else { abort("ensure_sort") }
          // Fields must live in a universe <= the type's, unless it is impredicative.
          if !(self.is_impredicative || Level::is_geq(self.result_level, sl)) {
            raise kerr(
              "universe level of type_of(arg #\{i + 1}) of '\{n}' is too big for the corresponding inductive datatype",
            )
          }
          if !self.is_unsafe {
            self.check_positivity(d, n, i)
          }
          let loc = self.mk_local_decl_for(t)
          t = b.instantiate1(loc)
        }
        i += 1
      }
      if !self.is_valid_ind_app_at(t, idx) {
        raise kerr("invalid return type for '\{n}'")
      }
    }
  }
  self.env = saved_env
}

///|
fn AddInductive::declare_constructors(
  self : AddInductive,
) -> Unit raise KernelError {
  for ind_type in self.ind_types {
    for cidx, ctor in ind_type.ctors {
      let mut arity = 0
      let mut it = ctor.type_
      while it is Pi(_, _, b, _) {
        it = b
        arity += 1
      }
      self.env.check_name(ctor.name)
      self.env = self.env.add_core(
        CtorInfo({
          cv: { name: ctor.name, lparams: self.lparams, type_: ctor.type_, },
          induct: ind_type.name,
          cidx,
          num_params: self.nparams,
          num_fields: arity - self.nparams,
          is_unsafe: self.is_unsafe,
        }),
      )
    }
  }
}

///|
/// Validate the `has_large_elim` flag. Large elimination is allowed when the
/// type never lives in `Prop`, or it is not mutual and either has no
/// constructor, has eta, or is K-like.
fn AddInductive::check_large_elim(
  self : AddInductive,
) -> Unit raise KernelError {
  if !self.has_large_elim {
    return
  }
  let prefix = "type is incorrectly marked as having large elimination: "
  if self.is_impredicative {
    raise kerr(prefix + "impredicative types only eliminate to Prop")
  }
  if self.is_not_zero {
    return
  }
  if self.ind_types.length() > 1 {
    raise kerr(
      prefix + "mutually recursive inductive predicates only eliminate to Prop",
    )
  }
  let num_intros = self.ind_types[0].ctors.length()
  if num_intros == 0 {
    return
  }
  if num_intros == 1 {
    if self.has_eta[0] || self.k_target {
      return
    }
    raise kerr(
      prefix +
      "It can live in Prop and has one constructor, but is neither a K-like type or eta-expandable",
    )
  }
  raise kerr(prefix + "It can live in Prop but has more than one constructor")
}

///|
fn AddInductive::init_elim_level(self : AddInductive) -> Unit {
  if !self.has_large_elim {
    self.elim_level = level_zero
    return
  }
  let mut u = n_("u")
  let mut i = 1
  while self.lparams.contains(u) {
    u = n_("u").append_index_after(i)
    i += 1
  }
  self.elim_level = Level::param(u)
}

///|
fn AddInductive::init_k_target(self : AddInductive) -> Unit raise KernelError {
  let prefix = "type is incorrectly marked as K-like: "
  self.k_target = self.ind_types[0].is_k
  if !self.k_target {
    for i in 1..<self.ind_types.length() {
      if self.ind_types[i].is_k {
        raise kerr(
          prefix +
          "not all types in the mutual blog have the same `is_k` flag value",
        )
      }
    }
    return
  }
  if self.ind_types.length() != 1 {
    raise kerr(prefix + "mutual types cannot be K-like")
  }
  if !self.result_level.normalizes_to_zero() {
    raise kerr(prefix + "It doesn't always live in Prop")
  }
  if self.ind_types[0].ctors.length() != 1 {
    raise kerr(prefix + "It does not have exactly 1 constructor")
  }
  let mut it = self.ind_types[0].ctors[0].type_
  let mut i = 0
  while it is Pi(_, _, b, _) {
    if i >= self.nparams {
      raise kerr(prefix + "Its constructor has arguments")
    }
    it = b
    i += 1
  }
}

///|
fn AddInductive::init_projs_eta(self : AddInductive) -> Unit raise KernelError {
  for idx, ind_type in self.ind_types {
    if !ind_type.has_projections {
      if ind_type.has_eta {
        raise kerr("type cannot have eta with no projections")
      }
      self.has_projs.push(false)
      self.has_eta.push(false)
      continue
    }
    if ind_type.ctors.length() != 1 {
      raise kerr(
        "type cannot have projections: it doesn't have exactly one constructor",
      )
    }
    if self.nindices[idx] != 0 {
      raise kerr("types cannot have projections: it has indices")
    }
    if self.is_impredicative {
      raise kerr("impredicative types cannot have projections")
    }
    self.has_projs.push(true)
    if ind_type.has_eta {
      if self.is_rec() {
        raise kerr("recursive types cannot be eta-expandable")
      }
      self.has_eta.push(true)
    } else {
      self.has_eta.push(false)
    }
  }
}

///|
/// For `t = I params indices`, return the index of `I` and the indices.
fn AddInductive::get_i_indices(
  self : AddInductive,
  t : Expr,
) -> (Int32, Array[Expr]) {
  guard self.is_valid_ind_app(t) is Some(r) else {
    abort("get_i_indices: invalid inductive application")
  }
  let (_, args) = t.get_app_args()
  (r, args[self.nparams:].to_owned())
}

///|
/// Instantiate a constructor type's parameters, then introduce a loc for
/// each field. Returns the fields, the recursive fields, and the result type.
fn AddInductive::open_ctor(
  self : AddInductive,
  ctor : Constructor,
) -> (Array[Expr], Array[Expr], Expr) raise KernelError {
  let b_u = []
  let u = []
  let mut t = ctor.type_
  let mut i = 0
  while t is Pi(_, d, b, _) {
    if i < self.nparams {
      t = b.instantiate1(self.params[i])
    } else {
      let l = self.mk_local_decl_for(t)
      b_u.push(l)
      if self.is_rec_argument(d) is Some(_) {
        u.push(l)
      }
      t = b.instantiate1(l)
    }
    i += 1
  }
  (b_u, u, t)
}

///|
/// For a recursive field `u_i : (xs) -> I params indices`, return `xs`, the
/// index of `I` and the indices.
fn AddInductive::open_rec_field(
  self : AddInductive,
  u_i : Expr,
) -> (Array[Expr], Int32, Array[Expr]) raise KernelError {
  let mut u_i_ty = self.whnf(self.tc().infer(u_i))
  let xs = []
  while u_i_ty is Pi(_, _, b, _) {
    let x = self.mk_local_decl_for(u_i_ty)
    xs.push(x)
    u_i_ty = self.whnf(b.instantiate1(x))
  }
  let (it_idx, it_indices) = self.get_i_indices(u_i_ty)
  (xs, it_idx, it_indices)
}

///|
fn AddInductive::mk_rec_infos(self : AddInductive) -> Unit raise KernelError {
  // Motives, indices and major premises.
  for d_idx, ind_type in self.ind_types {
    let indices = []
    let mut t = self.whnf(ind_type.type_)
    let mut i = 0
    while t is Pi(_, _, b, _) {
      if i < self.nparams {
        t = b.instantiate1(self.params[i])
      } else {
        let idx = self.mk_local_decl_for(t)
        indices.push(idx)
        t = b.instantiate1(idx)
      }
      i += 1
      t = self.whnf(t)
    }
    let major = self.mk_local_decl(
      n_("t"),
      Expr::mk_app(Expr::mk_app(self.ind_consts[d_idx], self.params), indices),
    )
    let motive_ty = self.lctx.mk_pi(
      indices,
      self.lctx.mk_pi([major], Expr::sort(self.elim_level)),
    )
    let motive_name = if self.ind_types.length() > 1 {
      n_("motive").append_index_after(d_idx + 1)
    } else {
      n_("motive")
    }
    let motive = self.mk_local_decl(motive_name, motive_ty)
    self.rec_infos.push({ motive, minors: [], indices, major, })
  }
  // Minor premises.
  for d_idx, ind_type in self.ind_types {
    for ctor in ind_type.ctors {
      let (b_u, u, t) = self.open_ctor(ctor)
      let (it_idx, it_indices) = self.get_i_indices(t)
      let intro_app = Expr::mk_app(
        Expr::mk_app(Expr::const_(ctor.name, self.levels), self.params),
        b_u,
      )
      let c_app = Expr::app(
        Expr::mk_app(self.rec_infos[it_idx].motive, it_indices),
        intro_app,
      )
      let v = []
      for u_i in u {
        let (xs, it_idx, it_indices) = self.open_rec_field(u_i)
        let c_app = Expr::app(
          Expr::mk_app(self.rec_infos[it_idx].motive, it_indices),
          Expr::mk_app(u_i, xs),
        )
        let v_i_ty = self.lctx.mk_pi(xs, c_app)
        guard self.lctx.find(u_i) is Some(u_i_decl) else {
          abort("unknown field")
        }
        v.push(
          self.mk_local_decl(u_i_decl.user_name.append_after("_ih"), v_i_ty),
        )
      }
      let minor_ty = self.lctx.mk_pi(b_u, self.lctx.mk_pi(v, c_app))
      let minor_name = ctor.name.replace_prefix(ind_type.name, anonymous)
      self.rec_infos[d_idx].minors.push(
        self.mk_local_decl(minor_name, minor_ty),
      )
    }
  }
}

///|
fn AddInductive::rec_levels(self : AddInductive) -> Array[Level] {
  if self.elim_level.is_param() {
    [self.elim_level, ..self.levels]
  } else {
    self.levels
  }
}

///|
fn AddInductive::rec_lparams(self : AddInductive) -> Array[Name] {
  match self.elim_level.node {
    Param(u) => [u, ..self.lparams]
    _ => self.lparams
  }
}

///|
fn AddInductive::collect_motives(self : AddInductive) -> Array[Expr] {
  self.rec_infos[:self.ind_types.length()].to_owned().map(r => r.motive)
}

///|
fn AddInductive::collect_minors(self : AddInductive) -> Array[Expr] {
  let ms = []
  for i in 0..<self.ind_types.length() {
    ms.append(self.rec_infos[i].minors)
  }
  ms
}

///|
fn AddInductive::mk_rec_rules(
  self : AddInductive,
  d_idx : Int32,
  motives : Array[Expr],
  minors : Array[Expr],
  minor_idx : Ref[Int32],
) -> Array[RecursorRule] raise KernelError {
  let lvls = self.rec_levels()
  let rules = []
  if !self.has_large_elim {
    return rules
  }
  for ctor in self.ind_types[d_idx].ctors {
    let (b_u, u, _) = self.open_ctor(ctor)
    let v = []
    for u_i in u {
      let (xs, it_idx, it_indices) = self.open_rec_field(u_i)
      let rec_app = Expr::mk_app(
        Expr::const_(mk_rec_name(self.ind_types[it_idx].name), lvls),
        [
          ..self.params,
          ..motives,
          ..minors,
          ..it_indices,
          Expr::mk_app(u_i, xs),
        ],
      )
      v.push(self.lctx.mk_lambda(xs, rec_app))
    }
    let e_app = Expr::mk_app(Expr::mk_app(minors[minor_idx.val], b_u), v)
    let comp_rhs = self.lctx.mk_lambda(
      self.params,
      self.lctx.mk_lambda(
        motives,
        self.lctx.mk_lambda(minors, self.lctx.mk_lambda(b_u, e_app)),
      ),
    )
    rules.push({ ctor: ctor.name, nfields: b_u.length(), rhs: comp_rhs, })
    minor_idx.val += 1
  }
  rules
}

///|
fn AddInductive::declare_recursors(
  self : AddInductive,
) -> Unit raise KernelError {
  let motives = self.collect_motives()
  let minors = self.collect_minors()
  let all = self.all_names()
  let minor_idx = Ref(0)
  for d_idx in 0..<self.ind_types.length() {
    let info = self.rec_infos[d_idx]
    let c_app = Expr::app(Expr::mk_app(info.motive, info.indices), info.major)
    let mut rec_ty = self.lctx.mk_pi([info.major], c_app)
    rec_ty = self.lctx.mk_pi(info.indices, rec_ty)
    rec_ty = self.lctx.mk_pi(minors, rec_ty)
    rec_ty = self.lctx.mk_pi(motives, rec_ty)
    rec_ty = self.lctx.mk_pi(self.params, rec_ty)
    rec_ty = rec_ty.infer_implicit(2147483647, true)
    let rules = self.mk_rec_rules(d_idx, motives, minors, minor_idx)
    let rec_name = mk_rec_name(self.ind_types[d_idx].name)
    self.env.check_name(rec_name)
    self.env = self.env.add_core(
      RecInfo({
        cv: { name: rec_name, lparams: self.rec_lparams(), type_: rec_ty, },
        all,
        num_params: self.nparams,
        num_indices: self.nindices[d_idx],
        num_motives: motives.length(),
        num_minors: minors.length(),
        rules,
        k: self.k_target,
        is_unsafe: self.is_unsafe,
      }),
    )
  }
}

///|
/// Defensive check of the generated recursors: each type is well typed and
/// each computation rule preserves types.
fn AddInductive::check_recursors(self : AddInductive) -> Unit raise KernelError {
  let motives = self.collect_motives()
  let minors = self.collect_minors()
  for d_idx, ind_type in self.ind_types {
    let rec_name = mk_rec_name(ind_type.name)
    let rec_ci = self.env.get(rec_name)
    ignore(self.tc().check(rec_ci.type_(), self.rec_lparams()))
    let rec_pre = Expr::mk_app(
      Expr::const_(rec_name, self.rec_levels()),
      [..self.params, ..motives, ..minors],
    )
    for ctor in self.ind_types[d_idx].ctors {
      let b_u = []
      let mut t = ctor.type_
      let mut i = 0
      while t is Pi(_, _, b, _) {
        if i < self.nparams {
          t = b.instantiate1(self.params[i])
        } else {
          let l = self.mk_local_decl_for(t)
          b_u.push(l)
          t = b.instantiate1(l)
        }
        i += 1
      }
      let (_, it_indices) = self.get_i_indices(t)
      let intro_app = Expr::mk_app(
        Expr::mk_app(Expr::const_(ctor.name, self.levels), self.params),
        b_u,
      )
      let lhs = Expr::app(Expr::mk_app(rec_pre, it_indices), intro_app)
      let tc = self.tc()
      let expected = tc.infer(lhs)
      let reduct = tc.whnf(lhs)
      let actual = tc.infer(reduct)
      if !tc.is_def_eq(actual, expected) {
        raise kerr(
          "generated recursor computation rule for '\{ctor.name}' is not type-preserving",
        )
      }
    }
  }
}

///|
fn AddInductive::run(self : AddInductive) -> Environment raise KernelError {
  check_duplicated_univ_params(self.lparams)
  self.check_inductive_types()
  self.init_projs_eta()
  self.init_k_target()
  self.check_large_elim()
  self.init_elim_level()
  self.check_constructors()
  self.declare_inductive_types()
  self.declare_constructors()
  self.mk_rec_infos()
  self.declare_recursors()
  self.check_recursors()
  self.env
}

///|
/// Every occurrence of a type being declared in a constructor type must be
/// applied to the declaration's universe levels and parameters.
fn check_uniform_ind_occs(
  nparams : Int32,
  lparams : Array[Name],
  types : Array[InductiveType],
) -> Unit raise KernelError {
  let lvls = lparams_to_levels(lparams)
  let names = types.map(t => t.name)
  for ind_type in types {
    for ctor in ind_type.ctors {
      let mut bad : Name? = None
      ctor.type_.for_each((t, offset) => {
        if bad is Some(_) {
          return false
        }
        let (f, args) = t.get_app_args()
        guard f is Const(fname, fls) && names.contains(fname) else {
          return true
        }
        // Over-applied: descend so that occurrences in the indices are checked too.
        if args.length() > nparams {
          return true
        }
        let mut ok = args.length() == nparams &&
          offset >= nparams &&
          fls.length() == lvls.length() &&
          fls.iter().zip(lvls.iter()).all(p => p.0 == p.1)
        for i in 0..<nparams {
          if !ok {
            break
          }
          ok = args[i] is BVar(v) && v == offset - 1 - i
        }
        if !ok {
          bad = Some(fname)
        }
        false
      })
      if bad is Some(fname) {
        raise kerr(
          "invalid occurrence of datatype '\{fname}' being declared: it must be applied to the parameters and universe levels of the mutual declaration",
        )
      }
    }
  }
}
