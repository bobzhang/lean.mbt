// Declarations and constant information.
// Port of `Lean/Declaration.lean` and `kernel/declaration.{h,cpp}`.

///|
/// Hints for lazy delta reduction: which side of `f ... =?= g ...` to unfold first.
#derive(Eq, Debug)
pub(all) enum ReducibilityHints {
  Opaque
  Abbrev
  Regular(Int32)
}

///|
/// Lean `ReducibilityHints.compare`: `abbrev < regular (higher first) < opaque`.
/// A negative result means "unfold the left side first".
pub fn ReducibilityHints::compare_hints(
  a : ReducibilityHints,
  b : ReducibilityHints,
) -> Int32 {
  match (a, b) {
    (Abbrev, Abbrev) => 0
    (Abbrev, _) => -1
    (Regular(_), Abbrev) => 1
    (Regular(d1), Regular(d2)) => d2.compare(d1)
    (Regular(_), Opaque) => -1
    (Opaque, Opaque) => 0
    (Opaque, _) => 1
  }
}

///|
#derive(Eq, Debug)
pub(all) enum DefinitionSafety {
  Unsafe
  Safe
  Partial
}

///|
/// Fields shared by every kind of constant.
pub(all) struct ConstantVal {
  name : Name
  lparams : Array[Name]
  type_ : Expr
}

///|
pub(all) struct AxiomVal {
  cv : ConstantVal
  is_unsafe : Bool
}

///|
pub(all) struct DefinitionVal {
  cv : ConstantVal
  value : Expr
  hints : ReducibilityHints
  safety : DefinitionSafety
  all : Array[Name]
}

///|
pub(all) struct TheoremVal {
  cv : ConstantVal
  value : Expr
  all : Array[Name]
}

///|
pub(all) struct OpaqueVal {
  cv : ConstantVal
  value : Expr
  is_unsafe : Bool
  all : Array[Name]
}

///|
pub(all) struct Constructor {
  name : Name
  type_ : Expr
}

///|
/// One type of a (mutual) inductive declaration, as sent to the kernel.
pub(all) struct InductiveType {
  name : Name
  type_ : Expr
  ctors : Array[Constructor]
  // Flags computed by the elaborator; the kernel validates each of them.
  is_impredicative : Bool
  is_k : Bool
  has_projections : Bool
  has_eta : Bool
  has_large_elim : Bool
}

///|
pub fn InductiveType::new(
  name : Name,
  type_ : Expr,
  ctors : Array[Constructor],
  is_impredicative~ : Bool = false,
  is_k~ : Bool = false,
  has_projections~ : Bool = false,
  has_eta~ : Bool = false,
  has_large_elim~ : Bool = true,
) -> InductiveType {
  {
    name,
    type_,
    ctors,
    is_impredicative,
    is_k,
    has_projections,
    has_eta,
    has_large_elim,
  }
}

///|
pub(all) struct InductiveVal {
  cv : ConstantVal
  num_params : Int32
  num_indices : Int32
  /// All inductive types of the mutual declaration containing this one.
  all : Array[Name]
  ctors : Array[Name]
  /// Number of auxiliary types produced from nested occurrences.
  num_nested : Int32
  is_rec : Bool
  is_unsafe : Bool
  is_impredicative : Bool
  is_k : Bool
  has_projections : Bool
  has_eta : Bool
  has_large_elim : Bool
}

///|
pub(all) struct ConstructorVal {
  cv : ConstantVal
  induct : Name
  cidx : Int32
  num_params : Int32
  num_fields : Int32
  is_unsafe : Bool
}

///|
pub(all) struct RecursorRule {
  ctor : Name
  nfields : Int32
  rhs : Expr
}

///|
pub(all) struct RecursorVal {
  cv : ConstantVal
  all : Array[Name]
  num_params : Int32
  num_indices : Int32
  num_motives : Int32
  num_minors : Int32
  rules : Array[RecursorRule]
  k : Bool
  is_unsafe : Bool
}

///|
pub fn RecursorVal::major_idx(self : RecursorVal) -> Int32 {
  self.num_params + self.num_motives + self.num_minors + self.num_indices
}

///|
/// The inductive type of the major premise.
pub fn RecursorVal::major_induct(self : RecursorVal) -> Name {
  let mut t = self.cv.type_
  for _ in 0..<self.major_idx() {
    guard t is Pi(_, _, b, _) else { abort("major_induct: bad recursor type") }
    t = b
  }
  guard t is Pi(_, d, _, _) else { abort("major_induct: bad recursor type") }
  guard d.get_app_fn() is Const(n, _) else {
    abort("major_induct: bad recursor type")
  }
  n
}

///|
#derive(Eq, Debug)
pub(all) enum QuotKind {
  Type
  Ctor
  Lift
  Ind
}

///|
pub(all) struct QuotVal {
  cv : ConstantVal
  kind : QuotKind
}

///|
/// A constant in the environment.
pub(all) enum ConstantInfo {
  AxiomInfo(AxiomVal)
  DefnInfo(DefinitionVal)
  ThmInfo(TheoremVal)
  OpaqueInfo(OpaqueVal)
  QuotInfo(QuotVal)
  InductInfo(InductiveVal)
  CtorInfo(ConstructorVal)
  RecInfo(RecursorVal)
}

///|
pub fn ConstantInfo::cv(self : ConstantInfo) -> ConstantVal {
  match self {
    AxiomInfo(v) => v.cv
    DefnInfo(v) => v.cv
    ThmInfo(v) => v.cv
    OpaqueInfo(v) => v.cv
    QuotInfo(v) => v.cv
    InductInfo(v) => v.cv
    CtorInfo(v) => v.cv
    RecInfo(v) => v.cv
  }
}

///|
pub fn ConstantInfo::name(self : ConstantInfo) -> Name {
  self.cv().name
}

///|
pub fn ConstantInfo::lparams(self : ConstantInfo) -> Array[Name] {
  self.cv().lparams
}

///|
pub fn ConstantInfo::type_(self : ConstantInfo) -> Expr {
  self.cv().type_
}

///|
/// Only definitions are unfolded by the kernel; theorems and opaque constants are not.
pub fn ConstantInfo::has_value(self : ConstantInfo) -> Bool {
  self is DefnInfo(_)
}

///|
/// The value of a definition, theorem or opaque constant.
pub fn ConstantInfo::value(self : ConstantInfo) -> Expr? {
  match self {
    DefnInfo(v) => Some(v.value)
    ThmInfo(v) => Some(v.value)
    OpaqueInfo(v) => Some(v.value)
    _ => None
  }
}

///|
pub fn ConstantInfo::hints(self : ConstantInfo) -> ReducibilityHints {
  match self {
    DefnInfo(v) => v.hints
    _ => Opaque
  }
}

///|
pub fn ConstantInfo::is_unsafe(self : ConstantInfo) -> Bool {
  match self {
    AxiomInfo(v) => v.is_unsafe
    DefnInfo(v) => v.safety is Unsafe
    ThmInfo(_) | QuotInfo(_) => false
    OpaqueInfo(v) => v.is_unsafe
    InductInfo(v) => v.is_unsafe
    CtorInfo(v) => v.is_unsafe
    RecInfo(v) => v.is_unsafe
  }
}

///|
/// Instantiate the constant's type with universe levels `ls` (caller checks the arity).
pub fn ConstantInfo::instantiate_type_lparams(
  self : ConstantInfo,
  ls : Array[Level],
) -> Expr {
  let t = self.type_()
  if ls.is_empty() || !t.has_level_param() {
    t
  } else {
    t.instantiate_lparams(self.lparams(), ls)
  }
}

///|
/// Instantiate the definition's value with universe levels `ls`.
pub fn ConstantInfo::instantiate_value_lparams(
  self : ConstantInfo,
  ls : Array[Level],
) -> Expr {
  guard self.value() is Some(v) else {
    abort("instantiate_value_lparams: constant has no value")
  }
  if ls.is_empty() || !v.has_level_param() {
    v
  } else {
    v.instantiate_lparams(self.lparams(), ls)
  }
}

///|
/// A declaration sent to the kernel to be checked and added.
pub(all) enum Declaration {
  AxiomDecl(AxiomVal)
  DefnDecl(DefinitionVal)
  ThmDecl(TheoremVal)
  OpaqueDecl(OpaqueVal)
  QuotDecl
  /// All definitions must be `unsafe` or `partial`.
  MutualDefnDecl(Array[DefinitionVal])
  /// `InductDecl(lparams, nparams, types, is_unsafe)`
  InductDecl(Array[Name], Int32, Array[InductiveType], Bool)
}

///|
/// Constructor helper for the common case of a safe definition.
pub fn DefinitionVal::new(
  name : Name,
  lparams : Array[Name],
  type_ : Expr,
  value : Expr,
  hints~ : ReducibilityHints = Regular(1),
  safety~ : DefinitionSafety = Safe,
) -> DefinitionVal {
  { cv: { name, lparams, type_, }, value, hints, safety, all: [name], }
}
