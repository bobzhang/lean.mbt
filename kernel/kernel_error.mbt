///|
/// Errors raised by the kernel. Port of `kernel/kernel_exception.h`.
pub(all) suberror KernelError {
  UnknownConstant(Name)
  AlreadyDeclared(Name)
  /// `(decl name, inferred type of the value, declared type)`
  DefinitionTypeMismatch(Name, Expr, Expr)
  DeclHasMVars(Name, Expr)
  DeclHasFVars(Name, Expr)
  TheoremTypeNotProp(Name, Expr)
  FunctionExpected(Expr)
  TypeExpected(Expr)
  /// `(application, function type, argument type)`
  AppTypeMismatch(Expr, Expr, Expr)
  /// `let` value type mismatch: `(binder name, value type, declared type)`
  DefTypeMismatch(Name, Expr, Expr)
  InvalidProj(Expr)
  Other(String)
}

///|
pub impl Show for KernelError with fn output(self, logger) {
  let msg = match self {
    UnknownConstant(n) => "unknown constant '\{n}'"
    AlreadyDeclared(n) => "already declared '\{n}'"
    DefinitionTypeMismatch(n, given, expected) =>
      "declaration type mismatch, '\{n}' has type\n  \{given}\nbut is expected to have type\n  \{expected}"
    DeclHasMVars(n, _) => "declaration '\{n}' has metavariables"
    DeclHasFVars(n, _) => "declaration '\{n}' has free variables"
    TheoremTypeNotProp(n, t) =>
      "type of theorem '\{n}' is not a proposition\n  \{t}"
    FunctionExpected(e) => "function expected\n  \{e}"
    TypeExpected(e) => "type expected\n  \{e}"
    AppTypeMismatch(e, f_type, a_type) =>
      "application type mismatch\n  \{e}\nfunction type\n  \{f_type}\nargument type\n  \{a_type}"
    DefTypeMismatch(n, v, t) =>
      "invalid let declaration '\{n}', value has type\n  \{v}\nbut is expected to have type\n  \{t}"
    InvalidProj(e) => "invalid projection\n  \{e}"
    Other(s) => s
  }
  logger.write_string("(kernel) ")
  logger.write_string(msg)
}
