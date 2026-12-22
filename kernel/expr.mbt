///|
/// Binder annotations. Port of `Lean.BinderInfo`.
#derive(Eq, Hash, Debug)
pub(all) enum BinderInfo {
  Default
  Implicit
  StrictImplicit
  InstImplicit
}

///|
pub fn BinderInfo::is_explicit(self : BinderInfo) -> Bool {
  self is Default
}

///|
/// Literals. Port of `Lean.Literal`. The kernel evaluates `Nat` operations,
/// `String` and `ByteArray` primitives natively on these.
#derive(Eq, Hash)
pub(all) enum Literal {
  NatVal(BigInt)
  StrVal(String)
  ByteArrayVal(Bytes)
}

///|
/// Values stored in `mdata` annotations (`Lean.DataValue`). The kernel never
/// looks inside them; it only compares them for structural equality.
#derive(Eq)
pub(all) enum DataValue {
  OfString(String)
  OfBool(Bool)
  OfName(Name)
  OfNat(BigInt)
  OfInt(BigInt)
  /// `Syntax` values are kept as their printed form.
  OfSyntax(String)
}

///|
#derive(Eq)
pub(all) struct MData {
  entries : Array[(Name, DataValue)]
}

///|
/// Kernel expressions. Port of `Lean.Expr` / `kernel/expr.h`.
///
/// Every node caches the data Lean keeps in `Expr.Data` in its leading
/// labelled fields: hash `h`, loose bound variable range `lbr`, approximate
/// depth and four flags (read them with the accessor methods). `id` is unique
/// per allocated node; it stands in for pointer identity in caches (MoonBit
/// has `physical_equal` but no pointer hashing).
///
/// The data lives inline in each constructor, before the positional fields,
/// so a node is a single heap object and the accessors read the same offset
/// whatever the constructor. Patterns may omit the labelled fields, as in
/// `App(f, a)`. Build nodes with `Expr::app` and friends, which compute the
/// data; the constructors are read-only outside this package.
pub enum Expr {
  BVar(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Int32,
  )
  FVar(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Name,
  )
  MVar(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Name,
  )
  Sort(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Level,
  )
  Const(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Name,
    Array[Level],
  )
  App(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Expr,
    Expr,
  )
  Lam(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Name,
    Expr,
    Expr,
    BinderInfo,
  )
  Pi(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Name,
    Expr,
    Expr,
    BinderInfo,
  )
  /// `Let(name, type, value, body, nondep)`; `nondep` marks a `have`.
  Let(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Name,
    Expr,
    Expr,
    Expr,
    Bool,
  )
  Lit(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Literal,
  )
  MData(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    MData,
    Expr,
  )
  Proj(
    id~ : Int64,
    h~ : Int32,
    lbr~ : Int32,
    depth~ : Int32,
    flags~ : Int32,
    Name,
    Int32,
    Expr,
  )
}

///|
/// Unique allocation number of this node.
pub fn Expr::id(self : Expr) -> Int64 {
  match self {
    BVar(_, id~, ..) => id
    FVar(_, id~, ..) => id
    MVar(_, id~, ..) => id
    Sort(_, id~, ..) => id
    Const(_, _, id~, ..) => id
    App(_, _, id~, ..) => id
    Lam(_, _, _, _, id~, ..) => id
    Pi(_, _, _, _, id~, ..) => id
    Let(_, _, _, _, _, id~, ..) => id
    Lit(_, id~, ..) => id
    MData(_, _, id~, ..) => id
    Proj(_, _, _, id~, ..) => id
  }
}

///|
/// Structural hash (binder names and infos are ignored).
pub fn Expr::h(self : Expr) -> Int32 {
  match self {
    BVar(_, h~, ..) => h
    FVar(_, h~, ..) => h
    MVar(_, h~, ..) => h
    Sort(_, h~, ..) => h
    Const(_, _, h~, ..) => h
    App(_, _, h~, ..) => h
    Lam(_, _, _, _, h~, ..) => h
    Pi(_, _, _, _, h~, ..) => h
    Let(_, _, _, _, _, h~, ..) => h
    Lit(_, h~, ..) => h
    MData(_, _, h~, ..) => h
    Proj(_, _, _, h~, ..) => h
  }
}

///|
/// Loose bound variable range (C++ `get_loose_bvar_range`): one more than
/// the largest loose bound variable index, 0 if closed.
pub fn Expr::lbr(self : Expr) -> Int32 {
  match self {
    BVar(_, lbr~, ..) => lbr
    FVar(_, lbr~, ..) => lbr
    MVar(_, lbr~, ..) => lbr
    Sort(_, lbr~, ..) => lbr
    Const(_, _, lbr~, ..) => lbr
    App(_, _, lbr~, ..) => lbr
    Lam(_, _, _, _, lbr~, ..) => lbr
    Pi(_, _, _, _, lbr~, ..) => lbr
    Let(_, _, _, _, _, lbr~, ..) => lbr
    Lit(_, lbr~, ..) => lbr
    MData(_, _, lbr~, ..) => lbr
    Proj(_, _, _, lbr~, ..) => lbr
  }
}

///|
/// Approximate depth (C++ `get_approx_depth`): 0 for leaves.
pub fn Expr::depth(self : Expr) -> Int32 {
  match self {
    BVar(_, depth~, ..) => depth
    FVar(_, depth~, ..) => depth
    MVar(_, depth~, ..) => depth
    Sort(_, depth~, ..) => depth
    Const(_, _, depth~, ..) => depth
    App(_, _, depth~, ..) => depth
    Lam(_, _, _, _, depth~, ..) => depth
    Pi(_, _, _, _, depth~, ..) => depth
    Let(_, _, _, _, _, depth~, ..) => depth
    Lit(_, depth~, ..) => depth
    MData(_, _, depth~, ..) => depth
    Proj(_, _, _, depth~, ..) => depth
  }
}

///|
/// `FLAG_*` bits: has free variables, metavariables, level parameters.
pub fn Expr::flags(self : Expr) -> Int32 {
  match self {
    BVar(_, flags~, ..) => flags
    FVar(_, flags~, ..) => flags
    MVar(_, flags~, ..) => flags
    Sort(_, flags~, ..) => flags
    Const(_, _, flags~, ..) => flags
    App(_, _, flags~, ..) => flags
    Lam(_, _, _, _, flags~, ..) => flags
    Pi(_, _, _, _, flags~, ..) => flags
    Let(_, _, _, _, _, flags~, ..) => flags
    Lit(_, flags~, ..) => flags
    MData(_, _, flags~, ..) => flags
    Proj(_, _, _, flags~, ..) => flags
  }
}

///|
const FLAG_FVAR : Int32 = 1

///|
const FLAG_EXPR_MVAR : Int32 = 2

///|
const FLAG_LEVEL_MVAR : Int32 = 4

///|
const FLAG_LEVEL_PARAM : Int32 = 8

///|
let expr_counter : Ref[Int64] = Ref(0)

///|
fn next_expr_id() -> Int64 {
  let id = expr_counter.val
  expr_counter.val = id + 1
  id
}

///|
pub fn Expr::has_fvar(self : Expr) -> Bool {
  (self.flags() & FLAG_FVAR) != 0
}

///|
pub fn Expr::has_expr_mvar(self : Expr) -> Bool {
  (self.flags() & FLAG_EXPR_MVAR) != 0
}

///|
pub fn Expr::has_level_mvar(self : Expr) -> Bool {
  (self.flags() & FLAG_LEVEL_MVAR) != 0
}

///|
pub fn Expr::has_mvar(self : Expr) -> Bool {
  (self.flags() & (FLAG_EXPR_MVAR | FLAG_LEVEL_MVAR)) != 0
}

///|
pub fn Expr::has_level_param(self : Expr) -> Bool {
  (self.flags() & FLAG_LEVEL_PARAM) != 0
}

///|
pub fn Expr::has_loose_bvars(self : Expr) -> Bool {
  self.lbr() > 0
}

///|
fn level_flags(l : Level) -> Int32 {
  (if l.has_mvar { FLAG_LEVEL_MVAR } else { 0 }) |
  (if l.has_param { FLAG_LEVEL_PARAM } else { 0 })
}

// ---------------------------------------------------------------------------
// Constructors
// ---------------------------------------------------------------------------

///|
pub fn Expr::bvar(idx : Int32) -> Expr {
  BVar(
    id=next_expr_id(),
    h=mix_hash(7, idx),
    lbr=idx + 1,
    depth=0,
    flags=0,
    idx,
  )
}

///|
pub fn Expr::fvar(n : Name) -> Expr {
  FVar(
    id=next_expr_id(),
    h=mix_hash(13, n.h),
    lbr=0,
    depth=0,
    flags=FLAG_FVAR,
    n,
  )
}

///|
pub fn Expr::mvar(n : Name) -> Expr {
  MVar(
    id=next_expr_id(),
    h=mix_hash(17, n.h),
    lbr=0,
    depth=0,
    flags=FLAG_EXPR_MVAR,
    n,
  )
}

///|
pub fn Expr::sort(l : Level) -> Expr {
  Sort(
    id=next_expr_id(),
    h=mix_hash(11, l.h),
    lbr=0,
    depth=0,
    flags=level_flags(l),
    l,
  )
}

///|
pub fn Expr::const_(n : Name, ls : Array[Level]) -> Expr {
  let mut lh = 17
  let mut flags = 0
  for l in ls {
    lh = mix_hash(lh, l.h)
    flags = flags | level_flags(l)
  }
  Const(
    id=next_expr_id(),
    h=mix_hash(5, mix_hash(n.h, lh)),
    lbr=0,
    depth=0,
    flags~,
    n,
    ls,
  )
}

///|
pub fn Expr::app(f : Expr, a : Expr) -> Expr {
  App(
    id=next_expr_id(),
    h=mix_hash(f.h(), a.h()),
    lbr=max_int(f.lbr(), a.lbr()),
    depth=max_int(f.depth(), a.depth()) + 1,
    flags=f.flags() | a.flags(),
    f,
    a,
  )
}

///|
fn binder_range(t : Expr, b : Expr) -> Int32 {
  max_int(t.lbr(), max_int(b.lbr() - 1, 0))
}

///|
pub fn Expr::lam(
  n : Name,
  t : Expr,
  b : Expr,
  bi~ : BinderInfo = Default,
) -> Expr {
  Lam(
    id=next_expr_id(),
    h=mix_hash(mix_hash(29, t.h()), b.h()),
    lbr=binder_range(t, b),
    depth=max_int(t.depth(), b.depth()) + 1,
    flags=t.flags() | b.flags(),
    n,
    t,
    b,
    bi,
  )
}

///|
pub fn Expr::pi(
  n : Name,
  t : Expr,
  b : Expr,
  bi~ : BinderInfo = Default,
) -> Expr {
  Pi(
    id=next_expr_id(),
    h=mix_hash(mix_hash(31, t.h()), b.h()),
    lbr=binder_range(t, b),
    depth=max_int(t.depth(), b.depth()) + 1,
    flags=t.flags() | b.flags(),
    n,
    t,
    b,
    bi,
  )
}

///|
/// Non-dependent arrow `t → b` (`b` must not mention bvar 0).
pub fn Expr::arrow(t : Expr, b : Expr) -> Expr {
  Expr::pi(Name::from_string("a"), t, b)
}

///|
pub fn Expr::let_(
  n : Name,
  t : Expr,
  v : Expr,
  b : Expr,
  nondep~ : Bool = false,
) -> Expr {
  Let(
    id=next_expr_id(),
    h=mix_hash(
      mix_hash(mix_hash(if nondep { 41 } else { 37 }, t.h()), v.h()),
      b.h(),
    ),
    lbr=max_int(max_int(t.lbr(), v.lbr()), max_int(b.lbr() - 1, 0)),
    depth=max_int(max_int(t.depth(), v.depth()), b.depth()) + 1,
    flags=t.flags() | v.flags() | b.flags(),
    n,
    t,
    v,
    b,
    nondep,
  )
}

///|
pub fn Expr::lit(l : Literal) -> Expr {
  Lit(
    id=next_expr_id(),
    h=mix_hash(3, Hash::hash(l)),
    lbr=0,
    depth=0,
    flags=0,
    l,
  )
}

///|
pub fn Expr::nat_lit(n : BigInt) -> Expr {
  Expr::lit(NatVal(n))
}

///|
pub fn Expr::str_lit(s : String) -> Expr {
  Expr::lit(StrVal(s))
}

///|
pub fn Expr::mdata(d : MData, e : Expr) -> Expr {
  MData(
    id=next_expr_id(),
    h=mix_hash(19, e.h()),
    lbr=e.lbr(),
    depth=e.depth() + 1,
    flags=e.flags(),
    d,
    e,
  )
}

///|
pub fn Expr::proj(s : Name, idx : Int32, e : Expr) -> Expr {
  Proj(
    id=next_expr_id(),
    h=mix_hash(mix_hash(23, mix_hash(s.h, idx)), e.h()),
    lbr=e.lbr(),
    depth=e.depth() + 1,
    flags=e.flags(),
    s,
    idx,
    e,
  )
}

///|
pub let expr_prop : Expr = Expr::sort(level_zero)

// ---------------------------------------------------------------------------
// Applications
// ---------------------------------------------------------------------------

///|
/// `f a_1 ... a_n`
pub fn Expr::mk_app(f : Expr, args : ArrayView[Expr]) -> Expr {
  let mut r = f
  for a in args {
    r = Expr::app(r, a)
  }
  r
}

///|
/// `f a_n ... a_1` given `[a_1, ..., a_n]` (C++ `mk_rev_app`).
pub fn Expr::mk_rev_app(f : Expr, rev_args : ArrayView[Expr]) -> Expr {
  let mut r = f
  for i = rev_args.length() - 1; i >= 0; i = i - 1 {
    r = Expr::app(r, rev_args[i])
  }
  r
}

///|
/// Head of an application spine.
pub fn Expr::get_app_fn(self : Expr) -> Expr {
  let mut e = self
  while e is App(f, _) {
    e = f
  }
  e
}

///|
/// Head and arguments in order: `f a_1 ... a_n` ↦ `(f, [a_1, ..., a_n])`.
pub fn Expr::get_app_args(self : Expr) -> (Expr, Array[Expr]) {
  let (f, args) = self.get_app_rev_args()
  args.rev_in_place()
  (f, args)
}

///|
/// Head and arguments in reverse: `f a_1 ... a_n` ↦ `(f, [a_n, ..., a_1])`.
pub fn Expr::get_app_rev_args(self : Expr) -> (Expr, Array[Expr]) {
  let args = []
  let mut e = self
  while e is App(f, a) {
    args.push(a)
    e = f
  }
  (e, args)
}

///|
pub fn Expr::get_app_num_args(self : Expr) -> Int32 {
  let mut e = self
  let mut n = 0
  while e is App(f, _) {
    e = f
    n += 1
  }
  n
}

///|
pub fn Expr::is_const_of(self : Expr, n : Name) -> Bool {
  self is Const(c, _) && c == n
}

///|
/// Type of a literal: `Nat`, `String` or `ByteArray`.
pub fn Literal::type_(self : Literal) -> Expr {
  match self {
    NatVal(_) => expr_nat
    StrVal(_) => expr_string
    ByteArrayVal(_) => expr_byte_array
  }
}

// ---------------------------------------------------------------------------
// Update helpers: rebuild only when a child changed (by identity).
// ---------------------------------------------------------------------------

///|
pub fn Expr::update_app(self : Expr, f : Expr, a : Expr) -> Expr {
  match self {
    App(f0, a0) if physical_equal(f0, f) && physical_equal(a0, a) => self
    _ => Expr::app(f, a)
  }
}

///|
pub fn Expr::update_binding(self : Expr, t : Expr, b : Expr) -> Expr {
  match self {
    Lam(_, t0, b0, _) | Pi(_, t0, b0, _) if physical_equal(t0, t) &&
      physical_equal(b0, b) => self
    Lam(n, _, _, bi) => Expr::lam(n, t, b, bi~)
    Pi(n, _, _, bi) => Expr::pi(n, t, b, bi~)
    _ => abort("update_binding: not a binder")
  }
}

///|
pub fn Expr::update_let(self : Expr, t : Expr, v : Expr, b : Expr) -> Expr {
  match self {
    Let(n, t0, v0, b0, nondep) =>
      if physical_equal(t0, t) && physical_equal(v0, v) && physical_equal(b0, b) {
        self
      } else {
        Expr::let_(n, t, v, b, nondep~)
      }
    _ => abort("update_let: not a let")
  }
}

///|
pub fn Expr::update_sort(self : Expr, l : Level) -> Expr {
  match self {
    Sort(l0) if physical_equal(l0, l) => self
    _ => Expr::sort(l)
  }
}

///|
pub fn Expr::update_const(self : Expr, ls : Array[Level]) -> Expr {
  match self {
    Const(_, ls0) if physical_equal(ls0, ls) => self
    Const(n, _) => Expr::const_(n, ls)
    _ => abort("update_const: not a constant")
  }
}

///|
pub fn Expr::update_mdata(self : Expr, e : Expr) -> Expr {
  match self {
    MData(_, e0) if physical_equal(e0, e) => self
    MData(d, _) => Expr::mdata(d, e)
    _ => abort("update_mdata: not an mdata")
  }
}

///|
pub fn Expr::update_proj(self : Expr, e : Expr) -> Expr {
  match self {
    Proj(_, _, e0) if physical_equal(e0, e) => self
    Proj(s, i, _) => Expr::proj(s, i, e)
    _ => abort("update_proj: not a projection")
  }
}

// ---------------------------------------------------------------------------
// Structural equality (`kernel/expr_eq_fn.cpp`)
// ---------------------------------------------------------------------------

///|
/// Pairs of node ids already known to be equal, so shared sub-DAGs are compared once.
priv struct EqCache {
  seen : IdSet
}

///|
fn EqCache::check(self : EqCache, a : Expr, b : Expr) -> Bool {
  self.seen.warm() && !self.seen.insert_and_check(a.id(), b.id())
}

///|
fn levels_equal(a : Array[Level], b : Array[Level]) -> Bool {
  if a.length() != b.length() {
    return false
  }
  for i in 0..<a.length() {
    if a[i] != b[i] {
      return false
    }
  }
  true
}

///|
fn expr_eq(
  a : Expr,
  b : Expr,
  compare_binders : Bool,
  cache : EqCache,
  root : Bool,
) -> Bool {
  if physical_equal(a, b) {
    return true
  }
  if a.h() != b.h() {
    return false
  }
  match (a, b) {
    (BVar(i), BVar(j)) => return i == j
    (Lit(x), Lit(y)) => return x == y
    (MVar(x), MVar(y)) | (FVar(x), FVar(y)) => return x == y
    (Sort(x), Sort(y)) => return x == y
    _ => ()
  }
  // Only cache composite nodes deep enough for sharing to matter.
  if !root && a.depth() > 2 && cache.check(a, b) {
    return true
  }
  match (a, b) {
    (MData(d1, e1), MData(d2, e2)) =>
      expr_eq(e1, e2, compare_binders, cache, false) && d1 == d2
    (Proj(s1, i1, e1), Proj(s2, i2, e2)) =>
      expr_eq(e1, e2, compare_binders, cache, false) && s1 == s2 && i1 == i2
    (Const(n1, ls1), Const(n2, ls2)) => n1 == n2 && levels_equal(ls1, ls2)
    (App(_, _), App(_, _)) => {
      // Walk the spine iteratively to avoid deep recursion on long applications.
      let mut x = a
      let mut y = b
      while true {
        match (x, y) {
          (App(f1, a1), App(f2, a2)) => {
            if !expr_eq(a1, a2, compare_binders, cache, false) {
              return false
            }
            x = f1
            y = f2
          }
          (App(_, _), _) | (_, App(_, _)) => return false
          _ => break
        }
      }
      expr_eq(x, y, compare_binders, cache, false)
    }
    (Lam(n1, t1, b1, bi1), Lam(n2, t2, b2, bi2))
    | (Pi(n1, t1, b1, bi1), Pi(n2, t2, b2, bi2)) =>
      expr_eq(t1, t2, compare_binders, cache, false) &&
      expr_eq(b1, b2, compare_binders, cache, false) &&
      (!compare_binders || (n1 == n2 && bi1 == bi2))
    (Let(n1, t1, v1, b1, nd1), Let(n2, t2, v2, b2, nd2)) =>
      expr_eq(t1, t2, compare_binders, cache, false) &&
      expr_eq(v1, v2, compare_binders, cache, false) &&
      expr_eq(b1, b2, compare_binders, cache, false) &&
      nd1 == nd2 &&
      (!compare_binders || n1 == n2)
    _ => false
  }
}

///|
/// Structural equality. Binder names and binder info are ignored unless
/// `compare_binders` is set (C++ `is_equal`).
pub fn Expr::is_equal(
  a : Expr,
  b : Expr,
  compare_binders~ : Bool = false,
) -> Bool {
  expr_eq(a, b, compare_binders, { seen: IdSet::new(), }, true)
}

///|
pub impl Eq for Expr with fn equal(a, b) {
  Expr::is_equal(a, b)
}

///|
pub impl Hash for Expr with fn hash_combine(self, hasher) {
  hasher.combine_int(self.h())
}

// ---------------------------------------------------------------------------
// Printing (low-level, de Bruijn indices shown as `#i`)
// ---------------------------------------------------------------------------

///|
fn Expr::is_atomic(self : Expr) -> Bool {
  match self {
    BVar(_) | FVar(_) | MVar(_) | Sort(_) | Const(_, _) | Lit(_) => true
    _ => false
  }
}

///|
fn Expr::output_child(self : Expr, logger : &Logger) -> Unit {
  if self.is_atomic() {
    Show::output(self, logger)
  } else {
    logger.write_char('(')
    Show::output(self, logger)
    logger.write_char(')')
  }
}

///|
fn output_binder(logger : &Logger, n : Name, t : Expr, bi : BinderInfo) -> Unit {
  let (l, r) = match bi {
    Default => ("(", ")")
    Implicit => ("{", "}")
    StrictImplicit => ("⦃", "⦄")
    InstImplicit => ("[", "]")
  }
  logger.write_string(l)
  Show::output(n, logger)
  logger.write_string(" : ")
  Show::output(t, logger)
  logger.write_string(r)
}

///|
pub impl Show for Expr with fn output(self, logger) {
  match self {
    BVar(i) => logger.write_string("#\{i}")
    FVar(n) => Show::output(n, logger)
    MVar(n) => {
      logger.write_char('?')
      Show::output(n, logger)
    }
    Sort(l) =>
      if l.is_zero() {
        logger.write_string("Prop")
      } else if l == level_one {
        logger.write_string("Type")
      } else {
        logger.write_string("Sort ")
        l.output_child(logger)
      }
    Const(n, ls) => {
      Show::output(n, logger)
      if !ls.is_empty() {
        logger.write_string(".{")
        for i, l in ls {
          if i > 0 {
            logger.write_string(", ")
          }
          Show::output(l, logger)
        }
        logger.write_char('}')
      }
    }
    App(_, _) => {
      let (f, args) = self.get_app_args()
      f.output_child(logger)
      for a in args {
        logger.write_char(' ')
        a.output_child(logger)
      }
    }
    Lam(n, t, b, bi) => {
      logger.write_string("fun ")
      output_binder(logger, n, t, bi)
      logger.write_string(" => ")
      Show::output(b, logger)
    }
    Pi(n, t, b, bi) => {
      output_binder(logger, n, t, bi)
      logger.write_string(" -> ")
      Show::output(b, logger)
    }
    Let(n, t, v, b, nondep) => {
      logger.write_string(if nondep { "have " } else { "let " })
      Show::output(n, logger)
      logger.write_string(" : ")
      Show::output(t, logger)
      logger.write_string(" := ")
      Show::output(v, logger)
      logger.write_string("; ")
      Show::output(b, logger)
    }
    Lit(NatVal(v)) => logger.write_string(v.to_string())
    Lit(StrVal(s)) => logger.write_string(s.escape())
    Lit(ByteArrayVal(bs)) => logger.write_string("<bytes:\{bs.length()}>")
    MData(_, e) => Show::output(e, logger)
    Proj(s, i, e) => {
      e.output_child(logger)
      logger.write_string(".")
      Show::output(s, logger)
      logger.write_string(".\{i + 1}")
    }
  }
}

///|
pub impl @debug.Debug for Expr with fn to_repr(self) {
  @debug.Repr::literal(Show::to_string(self))
}
