// Local contexts and fresh names. Port of `kernel/local_ctx.{h,cpp}`.

///|
/// Generates `prefix.0`, `prefix.1`, ... (C++ `name_generator`).
pub struct NameGenerator {
  prefix : Name
  mut next : UInt64
}

///|
pub fn NameGenerator::new(prefix : Name) -> NameGenerator {
  { prefix, next: 0, }
}

///|
pub fn NameGenerator::fresh(self : NameGenerator) -> Name {
  // A process-wide counter keeps names unique across generators, since
  // checkers created for the same declaration share one local context.
  let n = self.prefix.num(fresh_name_counter.val)
  fresh_name_counter.val += 1
  self.next += 1
  n
}

///|
let fresh_name_counter : Ref[UInt64] = Ref(0)

///|
/// A local hypothesis `x : T` or local definition `x : T := v`.
pub struct LocalDecl {
  index : Int32
  name : Name
  user_name : Name
  type_ : Expr
  value : Expr?
  /// A `have`: its value is hidden from reduction.
  nondep : Bool
  bi : BinderInfo
}

///|
/// The value of a `let`; a `have` (`nondep`) hides it unless `allow_nondep`.
pub fn LocalDecl::get_value(
  self : LocalDecl,
  allow_nondep~ : Bool = false,
) -> Expr? {
  if self.nondep && !allow_nondep {
    None
  } else {
    self.value
  }
}

///|
/// Free variables in scope. Names are globally unique, so entries are never
/// removed: an fvar created in an inner scope cannot be confused with another.
pub struct LocalCtx {
  decls : Map[Name, LocalDecl]
  mut next_index : Int32
}

///|
pub fn LocalCtx::new() -> LocalCtx {
  { decls: Map([]), next_index: 0, }
}

///|
pub fn LocalCtx::mk_local_decl(
  self : LocalCtx,
  name : Name,
  user_name : Name,
  type_ : Expr,
  bi~ : BinderInfo = Default,
) -> Expr {
  self.decls[name] = {
    index: self.next_index,
    name,
    user_name,
    type_,
    value: None,
    nondep: false,
    bi,
  }
  self.next_index += 1
  Expr::fvar(name)
}

///|
pub fn LocalCtx::mk_let_decl(
  self : LocalCtx,
  name : Name,
  user_name : Name,
  type_ : Expr,
  value : Expr,
  nondep~ : Bool = false,
) -> Expr {
  self.decls[name] = {
    index: self.next_index,
    name,
    user_name,
    type_,
    value: Some(value),
    nondep,
    bi: Default,
  }
  self.next_index += 1
  Expr::fvar(name)
}

///|
pub fn LocalCtx::find(self : LocalCtx, fvar : Expr) -> LocalDecl? {
  match fvar {
    FVar(n) => self.decls.get(n)
    _ => None
  }
}

///|
fn LocalCtx::get(self : LocalCtx, fvar : Expr) -> LocalDecl {
  match self.find(fvar) {
    Some(d) => d
    None => abort("unknown free variable: \{fvar}")
  }
}

///|
fn LocalCtx::mk_binding(
  self : LocalCtx,
  is_lambda : Bool,
  fvars : ArrayView[Expr],
  b : Expr,
  remove_dead_let : Bool,
) -> Expr {
  let mut r = b.abstract_(fvars)
  for i = fvars.length() - 1; i >= 0; i = i - 1 {
    let decl = self.get(fvars[i])
    let prefix = fvars[:i]
    match decl.get_value(allow_nondep=true) {
      Some(v) =>
        if !remove_dead_let || r.has_loose_bvar(0) {
          r = Expr::let_(
            decl.user_name,
            decl.type_.abstract_(prefix),
            v.abstract_(prefix),
            r,
            nondep=decl.nondep,
          )
        } else {
          r = r.lower_loose_bvars(1, 1)
        }
      None => {
        let t = decl.type_.abstract_(prefix)
        r = if is_lambda {
          Expr::lam(decl.user_name, t, r, bi=decl.bi)
        } else {
          Expr::pi(decl.user_name, t, r, bi=decl.bi)
        }
      }
    }
  }
  r
}

///|
/// `fun fvars => e` (let-bound fvars become `let`s).
pub fn LocalCtx::mk_lambda(
  self : LocalCtx,
  fvars : ArrayView[Expr],
  e : Expr,
  remove_dead_let~ : Bool = false,
) -> Expr {
  self.mk_binding(true, fvars, e, remove_dead_let)
}

///|
/// `(fvars) -> e` (let-bound fvars become `let`s).
pub fn LocalCtx::mk_pi(
  self : LocalCtx,
  fvars : ArrayView[Expr],
  e : Expr,
  remove_dead_let~ : Bool = false,
) -> Expr {
  self.mk_binding(false, fvars, e, remove_dead_let)
}
