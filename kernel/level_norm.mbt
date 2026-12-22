// Universe level normalization, equivalence and `≥`.
//
// The C++ kernel calls back into Lean for these (`lean_level_is_equiv`,
// `lean_level_geq`), so this file ports `Lean/Level.lean` rather than C++:
//   * `Level.normalize`              — cheap syntactic normal form
//   * `Level.Canonical.*`            — complete canonical form (Géran)
//   * `Level.isEquiv`, `Level.geq`   — what the kernel actually uses
//
// Lean's `mkLevelMax` / `mkLevelIMax` are raw constructors, so they map to
// `max_core` / `imax_core` here, not to the simplifying `Level::max`.

///|
fn ctor_to_nat(l : Level) -> Int32 {
  match l.node {
    Zero => 0
    Param(_) => 1
    MVar(_) => 2
    Succ(_) => 3
    Max(_, _) => 4
    IMax(_, _) => 5
  }
}

///|
fn norm_lt_aux(l1 : Level, k1 : Int32, l2 : Level, k2 : Int32) -> Bool {
  match (l1.node, l2.node) {
    (Succ(a), _) => norm_lt_aux(a, k1 + 1, l2, k2)
    (_, Succ(b)) => norm_lt_aux(l1, k1, b, k2 + 1)
    (Max(a1, a2), Max(b1, b2)) | (IMax(a1, a2), IMax(b1, b2)) =>
      if l1 == l2 {
        k1 < k2
      } else if a1 != b1 {
        norm_lt_aux(a1, 0, b1, 0)
      } else {
        norm_lt_aux(a2, 0, b2, 0)
      }
    // `Name.lt` (lexicographic), so the order is stable under renaming of hashes.
    (Param(n1), Param(n2)) | (MVar(n1), MVar(n2)) =>
      if n1 == n2 {
        k1 < k2
      } else {
        n1.cmp(n2) < 0
      }
    _ => if l1 == l2 { k1 < k2 } else { ctor_to_nat(l1) < ctor_to_nat(l2) }
  }
}

///|
/// Lean `normLt`: total order where `succ l` immediately follows `l` and `zero` is least.
pub fn Level::norm_lt(l1 : Level, l2 : Level) -> Bool {
  norm_lt_aux(l1, 0, l2, 0)
}

///|
fn is_already_normalized_cheap(l : Level) -> Bool {
  match l.node {
    Zero | Param(_) | MVar(_) => true
    Succ(u) => is_already_normalized_cheap(u)
    _ => false
  }
}

///|
fn mk_imax_aux(u1 : Level, u2 : Level) -> Level {
  if u2.is_zero() {
    level_zero
  } else if u1.is_zero() {
    u2
  } else if u1.node is Succ(z) && z.is_zero() {
    u2
  } else if u1 == u2 {
    u1
  } else {
    Level::imax_core(u1, u2)
  }
}

///|
fn get_max_args(
  l : Level,
  already_normalized : Bool,
  out : Array[Level],
) -> Unit {
  match l.node {
    Max(a, b) => {
      get_max_args(a, already_normalized, out)
      get_max_args(b, already_normalized, out)
    }
    _ =>
      if already_normalized {
        out.push(l)
      } else {
        get_max_args(l.normalize(), true, out)
      }
  }
}

///|
fn acc_max(result : Level, prev : Level, offset : Int32) -> Level {
  if result.is_zero() {
    prev.add_offset(offset)
  } else {
    Level::max_core(result, prev.add_offset(offset))
  }
}

///|
/// `lvls` is sorted by `norm_lt`; `extra_k` is the outer offset pushed inside the `max`.
fn mk_max_aux(
  lvls : Array[Level],
  extra_k : Int32,
  start : Int32,
  prev0 : Level,
  prev_k0 : Int32,
) -> Level {
  let mut prev = prev0
  let mut prev_k = prev_k0
  let mut result = level_zero
  for i in start..<lvls.length() {
    let lvl = lvls[i]
    let curr = lvl.get_level_offset()
    let curr_k = lvl.get_offset()
    if curr != prev {
      result = acc_max(result, prev, extra_k + prev_k)
    }
    prev = curr
    prev_k = curr_k
  }
  acc_max(result, prev, extra_k + prev_k)
}

///|
/// Index of the first level in `lvls` that is not `succ^k zero`.
fn skip_explicit(lvls : Array[Level]) -> Int32 {
  let mut i = 0
  while i < lvls.length() && lvls[i].get_level_offset().is_zero() {
    i += 1
  }
  i
}

///|
/// Is the largest explicit level dominated by the offset of some non-explicit one?
fn is_explicit_subsumed(
  lvls : Array[Level],
  first_non_explicit : Int32,
) -> Bool {
  if first_non_explicit == 0 {
    return false
  }
  let max_explicit = lvls[first_non_explicit - 1].get_offset()
  for i in first_non_explicit..<lvls.length() {
    if lvls[i].get_offset() >= max_explicit {
      return true
    }
  }
  false
}

///|
/// Lean `Level.normalize`.
pub fn Level::normalize(self : Level) -> Level {
  if is_already_normalized_cheap(self) {
    return self
  }
  let k = self.get_offset()
  let u = self.get_level_offset()
  match u.node {
    Max(l1, l2) => {
      let lvls : Array[Level] = []
      get_max_args(l1, false, lvls)
      get_max_args(l2, false, lvls)
      lvls.sort_by((a, b) => {
        if Level::norm_lt(a, b) {
          -1
        } else if Level::norm_lt(b, a) {
          1
        } else {
          0
        }
      })
      let fne = skip_explicit(lvls)
      // Lean computes `firstNonExplicit - 1` on `Nat`, which saturates at 0.
      let i = if is_explicit_subsumed(lvls, fne) {
        fne
      } else if fne == 0 {
        0
      } else {
        fne - 1
      }
      let lvl1 = lvls[i]
      mk_max_aux(lvls, k, i + 1, lvl1.get_level_offset(), lvl1.get_offset())
    }
    IMax(l1, l2) =>
      if l2.is_not_zero() {
        Level::max_core(l1, l2).normalize().add_offset(k)
      } else {
        mk_imax_aux(l1.normalize(), l2.normalize()).add_offset(k)
      }
    _ => abort("Level::normalize: unreachable")
  }
}

// ---------------------------------------------------------------------------
// Canonical form (Yoan Géran, "A Canonical Form for Universe Levels in
// Impredicative Type Theory"), `Lean.Level.Canonical`.
// ---------------------------------------------------------------------------

///|
/// `v + offset`
#derive(Eq)
priv struct VarNode {
  name : Name
  offset : Int32
}

///|
/// `{ const, var }` at condition set `vs`: max of `C(vs, const)` and `V(vs, v, n)` for each `v+n`.
#derive(Eq)
priv struct Node {
  cst : Int32
  vars : Array[VarNode]
}

///|
fn Node::is_empty(self : Node) -> Bool {
  self.cst == 0 && self.vars.is_empty()
}

///|
/// A sorted set of names (Lean uses `List Name` ordered by `Name.cmp`).
#derive(Eq)
priv struct NamePath {
  names : Array[Name]
}

///|
/// Lexicographic list order, `[] < x :: xs`, as Lean's `Ord (List α)`.
impl Compare for NamePath with fn compare(a, b) {
  let n = min_int(a.names.length(), b.names.length())
  for i in 0..<n {
    let c = a.names[i].cmp(b.names[i])
    if c != 0 {
      return c
    }
  }
  a.names.length().compare(b.names.length())
}

///|
/// `subset Name.cmp xs ys` for sorted lists: is `xs ⊆ ys`?
fn path_subset(xs : NamePath, ys : NamePath) -> Bool {
  let xs = xs.names
  let ys = ys.names
  let mut i = 0
  let mut j = 0
  while i < xs.length() {
    if j >= ys.length() {
      return false
    }
    let c = xs[i].cmp(ys[j])
    if c < 0 {
      return false
    } else if c == 0 {
      i += 1
      j += 1
    } else {
      j += 1
    }
  }
  true
}

///|
/// `orderedInsert`: `None` if `v` is already present.
fn ordered_insert(v : Name, path : NamePath) -> NamePath? {
  let names = path.names
  for i in 0..<names.length() {
    let c = v.cmp(names[i])
    if c == 0 {
      return None
    }
    if c < 0 {
      let out = names.copy()
      out.insert(i, v)
      return Some({ names: out, })
    }
  }
  let out = names.copy()
  out.push(v)
  Some({ names: out, })
}

///|
/// `VarNode.addVar`: sorted insert by name, keeping the larger offset on collision.
fn add_var_node(v : Name, k : Int32, vars : Array[VarNode]) -> Array[VarNode] {
  let out = vars.copy()
  for i in 0..<out.length() {
    let c = v.cmp(out[i].name)
    if c < 0 {
      out.insert(i, { name: v, offset: k, })
      return out
    }
    if c == 0 {
      out[i] = { name: v, offset: max_int(out[i].offset, k), }
      return out
    }
  }
  out.push({ name: v, offset: k, })
  out
}

///|
type NormLevel = @sorted_map.SortedMap[NamePath, Node]

///|
fn norm_add_var(self : NormLevel, v : Name, k : Int32, path : NamePath) -> Unit {
  if self.get(path) is Some(n) {
    self.set(path, { ..n, vars: add_var_node(v, k, n.vars), })
  }
}

///|
fn norm_add_node(
  self : NormLevel,
  v : Name,
  k : Int32,
  path : NamePath,
) -> Unit {
  match self.get(path) {
    None => self.set(path, { cst: 0, vars: [{ name: v, offset: k, }], })
    Some(n) => self.set(path, { ..n, vars: add_var_node(v, k, n.vars), })
  }
}

///|
fn norm_add_const(self : NormLevel, k : Int32, path : NamePath) -> Unit {
  if k == 0 || (k == 1 && !path.names.is_empty()) {
    return
  }
  match self.get(path) {
    None => self.set(path, { cst: k, vars: [], })
    Some(n) => self.set(path, { ..n, cst: max_int(k, n.cst), })
  }
}

///|
fn norm_add_param(
  self : NormLevel,
  v : Name,
  path : NamePath,
  k : Int32,
) -> NamePath? {
  match ordered_insert(v, path) {
    Some(path2) => {
      norm_add_const(self, k, path)
      norm_add_node(self, v, k, path2)
      Some(path2)
    }
    None => {
      if k != 0 {
        norm_add_var(self, v, k, path)
      }
      None
    }
  }
}

///|
fn normalize_aux(
  l : Level,
  path : NamePath,
  k : Int32,
  acc : NormLevel,
) -> Unit {
  match l.node {
    Zero => norm_add_const(acc, k, path)
    Succ(u) => normalize_aux(u, path, k + 1, acc)
    Max(u, v) => {
      normalize_aux(u, path, k, acc)
      normalize_aux(v, path, k, acc)
    }
    Param(v) | MVar(v) => ignore(norm_add_param(acc, v, path, k))
    IMax(u, rhs) =>
      match rhs.node {
        Zero => norm_add_const(acc, k, path)
        Succ(v) => {
          normalize_aux(u, path, k, acc)
          normalize_aux(v, path, k + 1, acc)
        }
        Max(v, w) => {
          normalize_aux(Level::imax_core(u, v), path, k, acc)
          normalize_aux(Level::imax_core(u, w), path, k, acc)
        }
        IMax(v, w) => {
          normalize_aux(Level::imax_core(u, w), path, k, acc)
          normalize_aux(Level::imax_core(v, w), path, k, acc)
        }
        Param(v) | MVar(v) =>
          match norm_add_param(acc, v, path, k) {
            Some(path2) => normalize_aux(u, path2, k, acc)
            None => normalize_aux(u, path, k, acc)
          }
      }
  }
}

///|
fn subsume_vars(xs : Array[VarNode], ys : Array[VarNode]) -> Array[VarNode] {
  let out = []
  let mut i = 0
  let mut j = 0
  while i < xs.length() {
    if j >= ys.length() {
      for t in i..<xs.length() {
        out.push(xs[t])
      }
      break
    }
    let x = xs[i]
    let y = ys[j]
    let c = x.name.cmp(y.name)
    if c < 0 {
      out.push(x)
      i += 1
    } else if c == 0 {
      if x.offset > y.offset {
        out.push(x)
      }
      i += 1
      j += 1
    } else {
      j += 1
    }
  }
  out
}

///|
/// Remove from `n1` the sublevels dominated by `n2` (whose condition set is a subset of `n1`'s).
/// `same`: both nodes sit at the same condition set.
fn Node::subsume_by(n1 : Node, same : Bool, n2 : Node) -> Node {
  let max_var = n2.vars.fold(init=0, (acc, v) => max_int(acc, v.offset))
  let n1 = if n1.cst == 0 ||
    ((same || n1.cst > n2.cst) && (n2.vars.is_empty() || n1.cst > max_var + 1)) {
    n1
  } else {
    { ..n1, cst: 0, }
  }
  if same || n2.vars.is_empty() {
    n1
  } else {
    { ..n1, vars: subsume_vars(n1.vars, n2.vars), }
  }
}

///|
fn Node::subsume(n1 : Node, p1 : NamePath, p2 : NamePath, n2 : Node) -> Node {
  if path_subset(p2, p1) {
    n1.subsume_by(p1.names.length() == p2.names.length(), n2)
  } else {
    n1
  }
}

///|
fn norm_subsumption(self : NormLevel) -> NormLevel {
  // Lean folds over the original (persistent) map while updating a copy.
  for entry in self.to_array() {
    let (p1, n1) = entry
    let mut n = n1
    for p2, n2 in self {
      n = n.subsume(p1, p2, n2)
    }
    if n.is_empty() {
      self.remove(p1)
    } else {
      self.set(p1, n)
    }
  }
  self
}

///|
fn canonical(l : Level) -> NormLevel {
  let acc : NormLevel = @sorted_map.SortedMap([])
  normalize_aux(l, { names: [], }, 0, acc)
  norm_subsumption(acc)
}

///|
fn norm_equal(self : NormLevel, other : NormLevel) -> Bool {
  if self.length() != other.length() {
    return false
  }
  for p, n in self {
    match other.get(p) {
      Some(m) if m == n => ()
      _ => return false
    }
  }
  true
}

///|
/// Sublevel comparison (Theorem 39): every sublevel of `self` is dominated by some sublevel of `other`.
fn norm_le(self : NormLevel, other : NormLevel) -> Bool {
  for p1, n1 in self {
    let mut n = n1
    let mut discharged = false
    for p2, n2 in other {
      if path_subset(p2, p1) {
        n = n.subsume_by(false, n2)
        if n.is_empty() {
          discharged = true
          break
        }
      }
    }
    if !discharged {
      return false
    }
  }
  true
}

///|
/// Lean `Level.isEquiv`: do `u` and `v` denote the same level? (No metavariables assumed.)
pub fn Level::is_equivalent(u : Level, v : Level) -> Bool {
  if u == v {
    return true
  }
  let un = u.normalize()
  let vn = v.normalize()
  un == vn || norm_equal(canonical(un), canonical(vn))
}

///|
fn geq_go(u : Level, v : Level) -> Bool {
  if u == v {
    return true
  }
  let k = () => {
    match v.node {
      IMax(v1, v2) => geq_go(u, v1) && geq_go(u, v2)
      _ => {
        let v2 = v.get_level_offset()
        (u.get_level_offset() == v2 || v2.is_zero()) &&
        u.get_offset() >= v.get_offset()
      }
    }
  }
  match (u.node, v.node) {
    (_, Zero) => true
    (_, Max(v1, v2)) => geq_go(u, v1) && geq_go(u, v2)
    (Max(u1, u2), _) => geq_go(u1, v) || geq_go(u2, v) || k()
    (IMax(_, u2), _) => geq_go(u2, v)
    (Succ(u1), Succ(v1)) => geq_go(u1, v1)
    _ => k()
  }
}

///|
/// Lean `Level.geq`: is `u ≥ v` under every parameter assignment?
pub fn Level::is_geq(u : Level, v : Level) -> Bool {
  u == v ||
  geq_go(u.normalize(), v.normalize()) ||
  norm_le(canonical(v), canonical(u))
}
