// Generic traversals and de Bruijn index manipulation.
// Ports `kernel/replace_fn.*`, `for_each_fn.*`, `instantiate.cpp`,
// `abstract.cpp` and the loose-bvar helpers of `expr.cpp`.

///|
/// Results are cached by (node id, binder offset). Only composite nodes are
/// cached: leaves are cheaper to recompute than to look up.
fn replace_rec(
  e : Expr,
  offset : Int32,
  f : (Expr, Int32) -> Expr?,
  skip : (Expr, Int32) -> Bool,
  cache : IdExprTable,
) -> Expr {
  if skip(e, offset) {
    return e
  }
  let cacheable = e.depth() > 0 && cache.warm()
  if cacheable && cache.get(e.id(), offset.to_int64()) is Some(r) {
    return r
  }
  let r = match f(e, offset) {
    Some(r) => r
    None =>
      match e {
        Const(_, _) | Sort(_) | BVar(_) | Lit(_) | MVar(_) | FVar(_) => e
        MData(_, x) => e.update_mdata(replace_rec(x, offset, f, skip, cache))
        Proj(_, _, x) => e.update_proj(replace_rec(x, offset, f, skip, cache))
        App(g, a) =>
          e.update_app(
            replace_rec(g, offset, f, skip, cache),
            replace_rec(a, offset, f, skip, cache),
          )
        Lam(_, t, b, _) | Pi(_, t, b, _) =>
          e.update_binding(
            replace_rec(t, offset, f, skip, cache),
            replace_rec(b, offset + 1, f, skip, cache),
          )
        Let(_, t, v, b, _) =>
          e.update_let(
            replace_rec(t, offset, f, skip, cache),
            replace_rec(v, offset, f, skip, cache),
            replace_rec(b, offset + 1, f, skip, cache),
          )
      }
  }
  if cacheable {
    cache.set(e.id(), offset.to_int64(), r)
  }
  r
}

///|
/// `replace_tpl`: rebuild `self` bottom-up. `f(e, offset)` returning `Some(r)`
/// replaces `e` (and stops the descent); `offset` counts enclosing binders.
/// `skip(e, offset)` returning true leaves the subterm untouched.
pub fn Expr::replace(
  self : Expr,
  f : (Expr, Int32) -> Expr?,
  skip~ : (Expr, Int32) -> Bool = (_, _) => false,
) -> Expr {
  replace_rec(self, 0, f, skip, IdExprTable::new())
}

///|
fn for_each_rec(
  e : Expr,
  offset : Int32,
  f : (Expr, Int32) -> Bool,
  visited : IdSet,
) -> Unit {
  if e.depth() > 0 &&
    visited.warm() &&
    !visited.insert_and_check(e.id(), offset.to_int64()) {
    return
  }
  if !f(e, offset) {
    return
  }
  match e {
    Const(_, _) | Sort(_) | BVar(_) | Lit(_) | MVar(_) | FVar(_) => ()
    MData(_, x) | Proj(_, _, x) => for_each_rec(x, offset, f, visited)
    App(g, a) => {
      for_each_rec(g, offset, f, visited)
      for_each_rec(a, offset, f, visited)
    }
    Lam(_, t, b, _) | Pi(_, t, b, _) => {
      for_each_rec(t, offset, f, visited)
      for_each_rec(b, offset + 1, f, visited)
    }
    Let(_, t, v, b, _) => {
      for_each_rec(t, offset, f, visited)
      for_each_rec(v, offset, f, visited)
      for_each_rec(b, offset + 1, f, visited)
    }
  }
}

///|
/// `for_each_fn`: pre-order visit; `f(e, offset)` returning false skips children.
/// Shared composite subterms are visited once per offset.
pub fn Expr::for_each(self : Expr, f : (Expr, Int32) -> Bool) -> Unit {
  for_each_rec(self, 0, f, IdSet::new())
}

///|
/// Does `self` contain the loose bound variable `#idx`?
pub fn Expr::has_loose_bvar(self : Expr, idx : Int32) -> Bool {
  if idx >= self.lbr() {
    return false
  }
  let mut found = false
  self.for_each((e, offset) => {
    if found {
      return false
    }
    let n_i = idx + offset
    if n_i >= e.lbr() {
      return false
    }
    if e is BVar(v) && v == n_i {
      found = true
    }
    true
  })
  found
}

///|
/// Lift loose bound variables `>= start` by `d`.
pub fn Expr::lift_loose_bvars(self : Expr, start : Int32, d : Int32) -> Expr {
  if d == 0 || start >= self.lbr() {
    return self
  }
  self.replace(
    (e, offset) => {
      match e {
        BVar(v) if v >= start + offset => Some(Expr::bvar(v + d))
        _ => None
      }
    },
    skip=(e, offset) => start + offset >= e.lbr(),
  )
}

///|
/// Lower loose bound variables `>= start` by `d` (requires `start >= d`).
pub fn Expr::lower_loose_bvars(self : Expr, start : Int32, d : Int32) -> Expr {
  if d == 0 || start >= self.lbr() {
    return self
  }
  self.replace(
    (e, offset) => {
      match e {
        BVar(v) if v >= start + offset => Some(Expr::bvar(v - d))
        _ => None
      }
    },
    skip=(e, offset) => start + offset >= e.lbr(),
  )
}

///|
/// Nodes shallower than this are re-traversed instead of memoised: an
/// uncached subterm of depth `< d` has at most `3^d` nodes, so sharing costs a
/// bounded factor there while saving most table operations.
const INSTANTIATE_CACHE_DEPTH : Int32 = 3

///|
/// Shared worker of `instantiate_range` and `instantiate_rev`, specialised
/// (no closures) because it is the kernel's hottest traversal. Loose variable
/// `#(start + offset + k)` with `k < n` becomes `subst[k]` (or `subst[n - k - 1]`
/// when `rev`), lifted over the `offset` binders crossed so far; loose
/// variables above the substituted range are lowered by `n`.
fn instantiate_rec(
  e : Expr,
  offset : Int32,
  start : Int32,
  subst : ArrayView[Expr],
  rev : Bool,
  cache : IdExprTable,
) -> Expr {
  let s1 = start + offset
  if s1 >= e.lbr() {
    return e
  }
  // Every node below has a loose variable `>= s1`, so it is not a closed leaf.
  if e is BVar(v) {
    let n = subst.length()
    return if v < s1 + n {
      let k = v - s1
      let x = if rev { subst[n - k - 1] } else { subst[k] }
      x.lift_loose_bvars(0, offset)
    } else {
      Expr::bvar(v - n)
    }
  }
  let key = offset.to_int64()
  let cacheable = e.depth() >= INSTANTIATE_CACHE_DEPTH && cache.warm()
  if cacheable && cache.get(e.id(), key) is Some(r) {
    return r
  }
  let r = match e {
    App(g, a) =>
      e.update_app(
        instantiate_rec(g, offset, start, subst, rev, cache),
        instantiate_rec(a, offset, start, subst, rev, cache),
      )
    Lam(_, t, b, _) | Pi(_, t, b, _) =>
      e.update_binding(
        instantiate_rec(t, offset, start, subst, rev, cache),
        instantiate_rec(b, offset + 1, start, subst, rev, cache),
      )
    Let(_, t, v, b, _) =>
      e.update_let(
        instantiate_rec(t, offset, start, subst, rev, cache),
        instantiate_rec(v, offset, start, subst, rev, cache),
        instantiate_rec(b, offset + 1, start, subst, rev, cache),
      )
    MData(_, x) =>
      e.update_mdata(instantiate_rec(x, offset, start, subst, rev, cache))
    Proj(_, _, x) =>
      e.update_proj(instantiate_rec(x, offset, start, subst, rev, cache))
    BVar(_) | Const(_, _) | Sort(_) | Lit(_) | MVar(_) | FVar(_) => e
  }
  if cacheable {
    cache.set(e.id(), key, r)
  }
  r
}

///|
/// Replace `#(start + i)` by `subst[i]` for `i < n` and lower the remaining
/// loose variables `>= start + n` by `n`.
pub fn Expr::instantiate_range(
  self : Expr,
  start : Int32,
  subst : ArrayView[Expr],
) -> Expr {
  if start >= self.lbr() || subst.length() == 0 {
    return self
  }
  instantiate_rec(self, 0, start, subst, false, IdExprTable::new())
}

///|
/// Replace `#i` by `subst[i]`.
pub fn Expr::instantiate(self : Expr, subst : ArrayView[Expr]) -> Expr {
  self.instantiate_range(0, subst)
}

///|
/// Replace `#0` by `s` (the body of a binder applied to `s`).
pub fn Expr::instantiate1(self : Expr, s : Expr) -> Expr {
  self.instantiate_range(0, [s])
}

///|
/// Replace `#i` by `subst[n - i - 1]`; useful when `subst` holds the free
/// variables of a telescope in the order they were introduced.
pub fn Expr::instantiate_rev(self : Expr, subst : ArrayView[Expr]) -> Expr {
  if !self.has_loose_bvars() || subst.length() == 0 {
    return self
  }
  instantiate_rec(self, 0, 0, subst, true, IdExprTable::new())
}

///|
/// Inverse of `instantiate_rev`: replace the free variable `fvars[i]` by
/// `#(offset + n - i - 1)`. `fvars` must be closed `FVar`s.
pub fn Expr::abstract_(self : Expr, fvars : ArrayView[Expr]) -> Expr {
  if !self.has_fvar() {
    return self
  }
  let n = fvars.length()
  self.replace(
    (m, offset) => {
      match m {
        FVar(name) => {
          for i = n - 1; i >= 0; i = i - 1 {
            if fvars[i] is FVar(other) && other == name {
              return Some(Expr::bvar(offset + n - i - 1))
            }
          }
          None
        }
        _ => None
      }
    },
    skip=(m, _) => !m.has_fvar(),
  )
}

///|
fn apply_beta_rec(
  e : Expr,
  i : Int32,
  rev_args : ArrayView[Expr],
  preserve_data : Bool,
  zeta : Bool,
) -> Expr {
  let num = rev_args.length()
  let stop = () => {
    let n = num - i
    Expr::mk_rev_app(e.instantiate(rev_args[n:]), rev_args[:n])
  }
  match e {
    Lam(_, _, b, _) =>
      if i + 1 < num {
        apply_beta_rec(b, i + 1, rev_args, preserve_data, zeta)
      } else {
        b.instantiate(rev_args)
      }
    Let(_, _, v, b, _) if zeta && i < num =>
      apply_beta_rec(b.instantiate1(v), i, rev_args, preserve_data, zeta)
    MData(_, x) if !preserve_data =>
      apply_beta_rec(x, i, rev_args, preserve_data, zeta)
    _ => stop()
  }
}

///|
/// Beta-reduce `f` applied to the arguments `rev_args` (given in reverse order).
pub fn Expr::apply_beta(
  f : Expr,
  rev_args : ArrayView[Expr],
  preserve_data~ : Bool = true,
  zeta~ : Bool = false,
) -> Expr {
  if rev_args.is_empty() {
    f
  } else {
    apply_beta_rec(f, 0, rev_args, preserve_data, zeta)
  }
}

///|
/// Head beta reduction: `(fun x => b) a ...` ↦ `b[x := a] ...`.
pub fn Expr::head_beta(self : Expr) -> Expr {
  if !(self.get_app_fn() is Lam(_, _, _, _)) {
    return self
  }
  let (f, rev_args) = self.get_app_rev_args()
  Expr::apply_beta(f, rev_args)
}

///|
/// `cheap_beta_reduce`: beta-reduce only when the result needs no substitution.
pub fn Expr::cheap_beta_reduce(self : Expr) -> Expr {
  if !(self is App(_, _)) {
    return self
  }
  let mut f = self.get_app_fn()
  if !(f is Lam(_, _, _, _)) {
    return self
  }
  let (_, args) = self.get_app_args()
  let mut i = 0
  while i < args.length() && f is Lam(_, _, b, _) {
    i += 1
    f = b
  }
  if !f.has_loose_bvars() {
    Expr::mk_app(f, args[i:])
  } else if f is BVar(v) {
    Expr::mk_app(args[i - v - 1], args[i:])
  } else {
    self
  }
}

///|
/// Substitute universe parameters `ps[i] := ls[i]` throughout `self`.
pub fn Expr::instantiate_lparams(
  self : Expr,
  ps : ArrayView[Name],
  ls : ArrayView[Level],
) -> Expr {
  if !self.has_level_param() || ps.is_empty() {
    return self
  }
  self.replace(
    (e, _) => {
      match e {
        Const(_, cls) =>
          Some(e.update_const(cls.map(l => l.instantiate(ps, ls))))
        Sort(l) => Some(e.update_sort(l.instantiate(ps, ls)))
        _ => None
      }
    },
    skip=(e, _) => !e.has_level_param(),
  )
}

///|
/// First subterm (pre-order) satisfying `pred(e, offset)`.
pub fn Expr::find(self : Expr, pred : (Expr, Int32) -> Bool) -> Expr? {
  let mut r : Expr? = None
  self.for_each((e, offset) => {
    if r is Some(_) {
      return false
    }
    if pred(e, offset) {
      r = Some(e)
      return false
    }
    true
  })
  r
}

///|
/// Strip `outParam`, `semiOutParam`, `optParam` and `autoParam` wrappers
/// (Lean `Expr.consumeTypeAnnotations`).
pub fn Expr::consume_type_annotations(self : Expr) -> Expr {
  match self {
    App(f, a) =>
      match f {
        Const(c, _) if c == name_out_param || c == name_semi_out_param =>
          a.consume_type_annotations()
        App(g, a2) =>
          match g {
            Const(c, _) if c == name_opt_param || c == name_auto_param =>
              a2.consume_type_annotations()
            _ => self
          }
        _ => self
      }
    _ => self
  }
}

///|
fn has_loose_bvars_in_domain(b : Expr, vidx : Int32, strict : Bool) -> Bool {
  match b {
    Pi(_, d, body, bi) => {
      if d.has_loose_bvar(vidx) {
        if bi.is_explicit() {
          return true
        } else if has_loose_bvars_in_domain(body, 0, strict) {
          // `vidx` occurs in an implicit argument that occurs later.
          return true
        }
      }
      has_loose_bvars_in_domain(body, vidx + 1, strict)
    }
    _ => !strict && b.has_loose_bvar(vidx)
  }
}

///|
/// Mark the first `num_params` binders of `t` implicit when they occur in a
/// later explicit domain (or, if not `strict`, in the result type).
pub fn Expr::infer_implicit(
  self : Expr,
  num_params : Int32,
  strict : Bool,
) -> Expr {
  if num_params == 0 {
    return self
  }
  match self {
    Pi(n, d, b, bi) => {
      let new_body = b.infer_implicit(num_params - 1, strict)
      if !bi.is_explicit() {
        self.update_binding(d, new_body)
      } else if has_loose_bvars_in_domain(new_body, 0, strict) {
        Expr::pi(n, d, new_body, bi=Implicit)
      } else {
        self.update_binding(d, new_body)
      }
    }
    _ => self
  }
}
