///|
/// Universe levels. Port of `Lean.Level` / `kernel/level.{h,cpp}`.
///
/// ```text
/// inductive level
/// | zero | succ l | max l1 l2 | imax l1 l2 | param n | mvar n
/// ```
///
/// Like Lean's `Level.Data` computed field, every node caches its hash, depth
/// and whether it contains parameters / metavariables.
pub struct Level {
  node : LevelNode
  h : Int32
  depth : Int32
  has_mvar : Bool
  has_param : Bool
}

///|
pub(all) enum LevelNode {
  Zero
  Succ(Level)
  Max(Level, Level)
  IMax(Level, Level)
  Param(Name)
  MVar(Name)
}

///|
pub let level_zero : Level = {
  node: Zero,
  h: 2221,
  depth: 0,
  has_mvar: false,
  has_param: false,
}

///|
pub let level_one : Level = Level::succ(level_zero)

///|
pub fn Level::succ(l : Level) -> Level {
  {
    node: Succ(l),
    h: mix_hash(2243, l.h),
    depth: l.depth + 1,
    has_mvar: l.has_mvar,
    has_param: l.has_param,
  }
}

///|
/// `mk_max_core`: build `max l1 l2` without simplification.
pub fn Level::max_core(l1 : Level, l2 : Level) -> Level {
  {
    node: Max(l1, l2),
    h: mix_hash(2251, mix_hash(l1.h, l2.h)),
    depth: max_int(l1.depth, l2.depth) + 1,
    has_mvar: l1.has_mvar || l2.has_mvar,
    has_param: l1.has_param || l2.has_param,
  }
}

///|
/// `mk_imax_core`: build `imax l1 l2` without simplification.
pub fn Level::imax_core(l1 : Level, l2 : Level) -> Level {
  {
    node: IMax(l1, l2),
    h: mix_hash(2267, mix_hash(l1.h, l2.h)),
    depth: max_int(l1.depth, l2.depth) + 1,
    has_mvar: l1.has_mvar || l2.has_mvar,
    has_param: l1.has_param || l2.has_param,
  }
}

///|
pub fn Level::param(n : Name) -> Level {
  {
    node: Param(n),
    h: mix_hash(2239, n.h),
    depth: 0,
    has_mvar: false,
    has_param: true,
  }
}

///|
pub fn Level::mvar(n : Name) -> Level {
  {
    node: MVar(n),
    h: mix_hash(2237, n.h),
    depth: 0,
    has_mvar: true,
    has_param: false,
  }
}

///|
/// `succ^k l`
pub fn Level::add_offset(self : Level, k : Int32) -> Level {
  let mut l = self
  for _ in 0..<k {
    l = l.succ()
  }
  l
}

///|
pub fn Level::of_int(n : Int32) -> Level {
  level_zero.add_offset(n)
}

///|
pub fn Level::is_zero(self : Level) -> Bool {
  self.node is Zero
}

///|
pub fn Level::is_succ(self : Level) -> Bool {
  self.node is Succ(_)
}

///|
pub fn Level::is_max(self : Level) -> Bool {
  self.node is Max(_, _)
}

///|
pub fn Level::is_imax(self : Level) -> Bool {
  self.node is IMax(_, _)
}

///|
pub fn Level::is_param(self : Level) -> Bool {
  self.node is Param(_)
}

///|
pub fn Level::is_mvar(self : Level) -> Bool {
  self.node is MVar(_)
}

///|
fn Level::kind_index(self : Level) -> Int32 {
  match self.node {
    Zero => 0
    Succ(_) => 1
    Max(_, _) => 2
    IMax(_, _) => 3
    Param(_) => 4
    MVar(_) => 5
  }
}

///|
/// C++ `operator==` on levels: structural equality with hash / depth shortcuts.
pub impl Eq for Level with fn equal(l1, l2) {
  if physical_equal(l1, l2) {
    return true
  }
  if l1.h != l2.h || l1.depth != l2.depth {
    return false
  }
  match (l1.node, l2.node) {
    (Zero, Zero) => true
    (Param(a), Param(b)) | (MVar(a), MVar(b)) => a == b
    (Succ(a), Succ(b)) => a == b
    (Max(a1, a2), Max(b1, b2)) | (IMax(a1, a2), IMax(b1, b2)) =>
      a1 == b1 && a2 == b2
    _ => false
  }
}

///|
pub impl Hash for Level with fn hash_combine(self, hasher) {
  hasher.combine_int(self.h)
}

///|
/// C++ `is_explicit`: `succ^k zero`.
pub fn Level::is_explicit(self : Level) -> Bool {
  match self.node {
    Zero => true
    Succ(l) => l.is_explicit()
    _ => false
  }
}

///|
/// Lean `getLevelOffset`: strip all outer `succ`s.
pub fn Level::get_level_offset(self : Level) -> Level {
  let mut l = self
  while l.node is Succ(inner) {
    l = inner
  }
  l
}

///|
/// Lean `getOffset`: number of outer `succ`s.
pub fn Level::get_offset(self : Level) -> Int32 {
  let mut l = self
  let mut k = 0
  while l.node is Succ(inner) {
    l = inner
    k += 1
  }
  k
}

///|
/// C++ `to_offset`: `succ^k l` ↦ `(l, k)`.
pub fn Level::to_offset(self : Level) -> (Level, Int32) {
  (self.get_level_offset(), self.get_offset())
}

///|
/// C++ `is_not_zero` / Lean `isNeverZero`: true when the level is nonzero
/// under every assignment of its parameters.
pub fn Level::is_not_zero(self : Level) -> Bool {
  match self.node {
    Zero | Param(_) | MVar(_) => false
    Succ(_) => true
    Max(a, b) => a.is_not_zero() || b.is_not_zero()
    IMax(_, b) => b.is_not_zero()
  }
}

///|
/// C++ `normalizes_to_zero` / Lean `isAlwaysZero`.
pub fn Level::normalizes_to_zero(self : Level) -> Bool {
  match self.node {
    Zero => true
    Param(_) | MVar(_) | Succ(_) => false
    Max(a, b) => a.normalizes_to_zero() && b.normalizes_to_zero()
    IMax(_, b) => b.normalizes_to_zero()
  }
}

///|
/// C++ `mk_max`: `max l1 l2` with cheap simplifications.
pub fn Level::max(l1 : Level, l2 : Level) -> Level {
  if l1.is_explicit() && l2.is_explicit() {
    return if l1.depth >= l2.depth { l1 } else { l2 }
  }
  if l1 == l2 {
    return l1
  }
  if l1.is_zero() {
    return l2
  }
  if l2.is_zero() {
    return l1
  }
  if l2.node is Max(a, b) && (a == l1 || b == l1) {
    return l2 // max l1 (max l1 l') == max l1 l'
  }
  if l1.node is Max(a, b) && (a == l2 || b == l2) {
    return l1
  }
  let (b1, k1) = l1.to_offset()
  let (b2, k2) = l2.to_offset()
  if b1 == b2 {
    return if k1 > k2 { l1 } else { l2 }
  }
  Level::max_core(l1, l2)
}

///|
/// C++ `mk_imax`: `imax l1 l2` with cheap simplifications.
pub fn Level::imax(l1 : Level, l2 : Level) -> Level {
  if l2.is_not_zero() {
    Level::max(l1, l2)
  } else if l2.is_zero() {
    l2 // imax u 0 = 0
  } else if l1.is_zero() || l1 == level_one {
    l2 // imax 0 u = imax 1 u = u
  } else if l1 == l2 {
    l1 // imax u u = u
  } else {
    Level::imax_core(l1, l2)
  }
}

///|
/// `update_succ`: rebuild only if the child changed.
fn Level::update_succ(self : Level, new_arg : Level) -> Level {
  match self.node {
    Succ(a) if physical_equal(a, new_arg) => self
    _ => new_arg.succ()
  }
}

///|
/// `update_max`: rebuild `max`/`imax` only if a child changed, re-simplifying.
fn Level::update_max(self : Level, new_lhs : Level, new_rhs : Level) -> Level {
  match self.node {
    Max(a, b) | IMax(a, b) if physical_equal(a, new_lhs) &&
      physical_equal(b, new_rhs) => self
    Max(_, _) => Level::max(new_lhs, new_rhs)
    _ => Level::imax(new_lhs, new_rhs)
  }
}

///|
/// `replace_level_fn`: rewrite bottom-up; `f` returning `Some(r)` stops the descent.
pub fn Level::replace(self : Level, f : (Level) -> Level?) -> Level {
  match f(self) {
    Some(r) => r
    None =>
      match self.node {
        Succ(a) => self.update_succ(a.replace(f))
        Max(a, b) | IMax(a, b) => self.update_max(a.replace(f), b.replace(f))
        Zero | Param(_) | MVar(_) => self
      }
  }
}

///|
/// `for_each_level_fn`: pre-order visit; `f` returning false skips the children.
pub fn Level::for_each(self : Level, f : (Level) -> Bool) -> Unit {
  if !f(self) {
    return
  }
  match self.node {
    Succ(a) => a.for_each(f)
    Max(a, b) | IMax(a, b) => {
      a.for_each(f)
      b.for_each(f)
    }
    Zero | Param(_) | MVar(_) => ()
  }
}

///|
/// Substitute universe parameters `ps[i] := ls[i]`.
pub fn Level::instantiate(
  self : Level,
  ps : ArrayView[Name],
  ls : ArrayView[Level],
) -> Level {
  self.replace(l => {
    if !l.has_param {
      return Some(l)
    }
    match l.node {
      Param(id) => {
        let n = min_int(ps.length(), ls.length())
        for i in 0..<n {
          if ps[i] == id {
            return Some(ls[i])
          }
        }
        Some(l)
      }
      _ => None
    }
  })
}

///|
/// First universe parameter of `self` that is not in `ps`, if any.
pub fn Level::get_undef_param(self : Level, ps : ArrayView[Name]) -> Name? {
  let mut r : Name? = None
  self.for_each(l => {
    if !l.has_param || r is Some(_) {
      return false
    }
    if l.node is Param(id) && !ps.contains(id) {
      r = Some(id)
    }
    true
  })
  r
}

///|
/// C++ `is_lt`: total order used for sorting levels.
pub fn Level::is_lt(a : Level, b : Level, use_hash : Bool) -> Bool {
  if physical_equal(a, b) {
    return false
  }
  if a.depth != b.depth {
    return a.depth < b.depth
  }
  if a.kind_index() != b.kind_index() {
    return a.kind_index() < b.kind_index()
  }
  if use_hash && a.h != b.h {
    return a.h.reinterpret_as_uint() < b.h.reinterpret_as_uint()
  }
  if a == b {
    return false
  }
  match (a.node, b.node) {
    (Param(x), Param(y)) | (MVar(x), MVar(y)) => x.cmp(y) < 0
    (Max(a1, a2), Max(b1, b2)) | (IMax(a1, a2), IMax(b1, b2)) =>
      if a1 != b1 {
        Level::is_lt(a1, b1, use_hash)
      } else {
        Level::is_lt(a2, b2, use_hash)
      }
    (Succ(x), Succ(y)) => Level::is_lt(x, y, use_hash)
    _ => false
  }
}

///|
fn Level::output_child(self : Level, logger : &Logger) -> Unit {
  if self.is_explicit() || self.is_param() || self.is_mvar() {
    Show::output(self, logger)
  } else {
    logger.write_char('(')
    Show::output(self, logger)
    logger.write_char(')')
  }
}

///|
/// Same rendering as the C++ kernel's printer.
pub impl Show for Level with fn output(self, logger) {
  if self.is_explicit() {
    logger.write_string(self.depth.to_string())
    return
  }
  match self.node {
    Zero => logger.write_string("0")
    Param(n) => Show::output(n, logger)
    MVar(n) => {
      logger.write_char('?')
      Show::output(n, logger)
    }
    Succ(a) => {
      logger.write_string("succ ")
      a.output_child(logger)
    }
    Max(_, _) | IMax(_, _) => {
      let is_max = self.is_max()
      logger.write_string(if is_max { "max " } else { "imax " })
      let mut l = self
      // max and imax are right associative
      while true {
        match l.node {
          Max(a, b) | IMax(a, b) => {
            a.output_child(logger)
            logger.write_char(' ')
            if b.is_max() == is_max && b.is_imax() == !is_max {
              l = b
            } else {
              b.output_child(logger)
              break
            }
          }
          _ => break
        }
      }
    }
  }
}

///|
fn max_int(a : Int32, b : Int32) -> Int32 {
  if a >= b {
    a
  } else {
    b
  }
}

///|
fn min_int(a : Int32, b : Int32) -> Int32 {
  if a <= b {
    a
  } else {
    b
  }
}

///|
pub impl @debug.Debug for Level with fn to_repr(self) {
  @debug.Repr::literal(Show::to_string(self))
}
