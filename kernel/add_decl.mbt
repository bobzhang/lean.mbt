// Checking and adding declarations. Port of `environment::add_*` in
// `kernel/environment.cpp`.

///|
fn check_no_mvar_no_fvar(n : Name, e : Expr) -> Unit raise KernelError {
  if e.has_mvar() {
    raise DeclHasMVars(n, e)
  }
  if e.has_fvar() {
    raise DeclHasFVars(n, e)
  }
}

///|
fn Environment::check_name(
  self : Environment,
  n : Name,
) -> Unit raise KernelError {
  if self.contains(n) {
    raise AlreadyDeclared(n)
  }
}

///|
fn check_duplicated_univ_params(ls : Array[Name]) -> Unit raise KernelError {
  for i in 0..<ls.length() {
    for j in (i + 1)..<ls.length() {
      if ls[i] == ls[j] {
        raise Other(
          "failed to add declaration to environment, duplicate universe level parameter: '\{ls[i]}'",
        )
      }
    }
  }
}

///|
/// Check the name, universe parameters and that the type is a well-formed type.
fn Environment::check_constant_val(
  self : Environment,
  v : ConstantVal,
  checker : TypeChecker,
) -> Unit raise KernelError {
  self.check_name(v.name)
  check_duplicated_univ_params(v.lparams)
  check_no_mvar_no_fvar(v.name, v.type_)
  let sort = checker.check(v.type_, v.lparams)
  ignore(checker.ensure_sort(sort, s=v.type_))
}

///|
/// Check that `value` has type `v.type_`.
fn check_value(
  checker : TypeChecker,
  v : ConstantVal,
  value : Expr,
) -> Unit raise KernelError {
  check_no_mvar_no_fvar(v.name, value)
  let val_type = checker.check(value, v.lparams)
  if !checker.is_def_eq(val_type, v.type_) {
    raise DefinitionTypeMismatch(v.name, val_type, v.type_)
  }
}

///|
fn Environment::add_axiom(
  self : Environment,
  v : AxiomVal,
  check : Bool,
) -> Environment raise KernelError {
  if check {
    let checker = TypeChecker::new(
      self,
      safety=if v.is_unsafe { Unsafe } else { Safe },
    )
    self.check_constant_val(v.cv, checker)
  }
  self.add_core(AxiomInfo(v))
}

///|
fn Environment::add_definition(
  self : Environment,
  v : DefinitionVal,
  check : Bool,
) -> Environment raise KernelError {
  if v.safety is Unsafe {
    // Unsafe definitions may be recursive: check the header, add, then check the body.
    if check {
      self.check_constant_val(v.cv, TypeChecker::new(self, safety=Unsafe))
    }
    let new_env = self.add_core(DefnInfo(v))
    if check {
      check_value(TypeChecker::new(new_env, safety=Unsafe), v.cv, v.value)
    }
    new_env
  } else {
    if check {
      let checker = TypeChecker::new(self, safety=v.safety)
      self.check_constant_val(v.cv, checker)
      check_value(checker, v.cv, v.value)
    }
    self.add_core(DefnInfo(v))
  }
}

///|
fn Environment::add_theorem(
  self : Environment,
  v : TheoremVal,
  check : Bool,
) -> Environment raise KernelError {
  if check {
    let checker = TypeChecker::new(self)
    self.check_constant_val(v.cv, checker)
    if !checker.is_prop(v.cv.type_) {
      raise TheoremTypeNotProp(v.cv.name, v.cv.type_)
    }
    check_value(checker, v.cv, v.value)
  }
  self.add_core(ThmInfo(v))
}

///|
fn Environment::add_opaque(
  self : Environment,
  v : OpaqueVal,
  check : Bool,
) -> Environment raise KernelError {
  if check {
    let checker = TypeChecker::new(self)
    self.check_constant_val(v.cv, checker)
    check_value(checker, v.cv, v.value)
  }
  self.add_core(OpaqueInfo(v))
}

///|
fn Environment::add_mutual(
  self : Environment,
  vs : Array[DefinitionVal],
  check : Bool,
) -> Environment raise KernelError {
  if vs.is_empty() {
    raise Other("invalid empty mutual definition")
  }
  let safety = vs[0].safety
  if safety is Safe {
    raise Other(
      "invalid mutual definition, declaration is not tagged as unsafe/partial",
    )
  }
  let lparams = vs[0].cv.lparams
  if check {
    let checker = TypeChecker::new(self, safety~)
    let found : Set[Name] = Set([])
    for v in vs {
      if v.safety != safety {
        raise Other(
          "invalid mutual definition, declarations must have the same safety annotation",
        )
      }
      if v.cv.lparams != lparams {
        raise Other(
          "invalid mutual definition, declarations must have the same universe level parameters",
        )
      }
      if !found.insert_and_check(v.cv.name) {
        raise Other(
          "invalid mutual definition, duplicate declaration name '\{v.cv.name}'",
        )
      }
      self.check_constant_val(v.cv, checker)
    }
  }
  let mut new_env = self
  for v in vs {
    new_env = new_env.add_core(DefnInfo(v))
  }
  if check {
    let checker = TypeChecker::new(new_env, safety~)
    for v in vs {
      check_value(checker, v.cv, v.value)
    }
  }
  new_env
}

///|
/// Type check `d` (unless `check` is false) and return the extended environment.
pub fn Environment::add(
  self : Environment,
  d : Declaration,
  check~ : Bool = true,
) -> Environment raise KernelError {
  match d {
    AxiomDecl(v) => self.add_axiom(v, check)
    DefnDecl(v) => self.add_definition(v, check)
    ThmDecl(v) => self.add_theorem(v, check)
    OpaqueDecl(v) => self.add_opaque(v, check)
    MutualDefnDecl(vs) => self.add_mutual(vs, check)
    QuotDecl => self.add_quot()
    InductDecl(lparams, nparams, types, is_unsafe) =>
      self.add_inductive(lparams, nparams, types, is_unsafe)
  }
}
