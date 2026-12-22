// The kernel environment: an immutable map from names to constants.
// Port of the data part of `kernel/environment.{h,cpp}`; checking and adding
// declarations lives in `add_decl.mbt`.

///|
/// Persistent, so adding a declaration returns a new environment and a failed
/// check leaves the old one untouched (as in Lean).
pub struct Environment {
  constants : @phashmap.HashMap[Name, ConstantInfo]
  quot_initialized : Bool
}

///|
pub fn Environment::new() -> Environment {
  { constants: @phashmap.HashMap::empty(), quot_initialized: false, }
}

///|
pub fn Environment::find(self : Environment, n : Name) -> ConstantInfo? {
  self.constants.get(n)
}

///|
pub fn Environment::get(
  self : Environment,
  n : Name,
) -> ConstantInfo raise KernelError {
  match self.constants.get(n) {
    Some(c) => c
    None => raise UnknownConstant(n)
  }
}

///|
pub fn Environment::contains(self : Environment, n : Name) -> Bool {
  self.constants.contains(n)
}

///|
pub fn Environment::length(self : Environment) -> Int32 {
  self.constants.length()
}

///|
/// Add a constant without any checking.
pub fn Environment::add_core(
  self : Environment,
  info : ConstantInfo,
) -> Environment {
  { ..self, constants: self.constants.insert(info.name(), info), }
}

///|
fn Environment::mark_quot_initialized(self : Environment) -> Environment {
  { ..self, quot_initialized: true, }
}

///|
/// Is `n` the name of an inductive type with structure eta?
pub fn Environment::has_eta(self : Environment, n : Name) -> Bool {
  match self.find(n) {
    Some(InductInfo(v)) => v.has_eta
    _ => false
  }
}

///|
pub fn Environment::is_constructor(self : Environment, n : Name) -> Bool {
  self.find(n) is Some(CtorInfo(_))
}

///|
/// If `e` is `C ...` for a constructor `C`, return `C`.
pub fn Environment::is_constructor_app(self : Environment, e : Expr) -> Name? {
  match e.get_app_fn() {
    Const(n, _) if self.is_constructor(n) => Some(n)
    _ => None
  }
}
