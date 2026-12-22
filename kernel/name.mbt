///|
/// Hierarchical names such as `Nat.add` or `_private.Foo.0.bar`.
///
/// Port of `Lean.Name` (`Init/Prelude.lean`). The hash is cached in `h`, like
/// Lean's runtime does, so equality checks and map lookups stay cheap.
pub struct Name {
  node : NameNode
  h : Int32
}

///|
pub(all) enum NameNode {
  Anonymous
  Str(Name, String)
  Num(Name, UInt64)
}

///|
/// Combine two hashes (boost `hash_combine` style).
/// Not bit-compatible with Lean's `mixHash`; see ROADMAP.md.
pub fn mix_hash(h1 : Int32, h2 : Int32) -> Int32 {
  let a = h1.reinterpret_as_uint()
  let b = h2.reinterpret_as_uint()
  (a ^ (b + 0x9e3779b9U + (a << 6) + (a >> 2))).reinterpret_as_int()
}

///|
pub let anonymous : Name = { node: Anonymous, h: 1723, }

///|
pub fn Name::str(prefix : Name, s : String) -> Name {
  { node: Str(prefix, s), h: mix_hash(prefix.h, s.hash()), }
}

///|
pub fn Name::num(prefix : Name, i : UInt64) -> Name {
  { node: Num(prefix, i), h: mix_hash(prefix.h, i.hash()), }
}

///|
/// Build a name from its dotted form: `"Nat.add"` is `Str(Str(anonymous, "Nat"), "add")`.
/// Components made only of digits become numeric components, as in Lean.
pub fn Name::from_string(s : String) -> Name {
  if s.is_empty() {
    return anonymous
  }
  let mut n = anonymous
  for part in s.split(".") {
    let part = part.to_owned()
    n = match parse_nat_component(part) {
      Some(i) => n.num(i)
      None => n.str(part)
    }
  }
  n
}

///|
fn parse_nat_component(s : String) -> UInt64? {
  if s.is_empty() {
    return None
  }
  let mut acc : UInt64 = 0
  for c in s {
    if c < '0' || c > '9' {
      return None
    }
    acc = acc * 10 + (c.to_int() - '0'.to_int()).to_uint64()
  }
  Some(acc)
}

///|
pub fn Name::is_anonymous(self : Name) -> Bool {
  self.node is Anonymous
}

///|
pub fn Name::get_prefix(self : Name) -> Name {
  match self.node {
    Anonymous => anonymous
    Str(p, _) | Num(p, _) => p
  }
}

///|
/// `isPrefixOf p n`: `p` is `n` or one of its prefixes.
pub fn Name::is_prefix_of(self : Name, n : Name) -> Bool {
  if self == n {
    return true
  }
  match n.node {
    Anonymous => false
    Str(p, _) | Num(p, _) => self.is_prefix_of(p)
  }
}

///|
pub impl Eq for Name with fn equal(a, b) {
  if physical_equal(a, b) {
    return true
  }
  if a.h != b.h {
    return false
  }
  match (a.node, b.node) {
    (Anonymous, Anonymous) => true
    (Str(p1, s1), Str(p2, s2)) => s1 == s2 && p1 == p2
    (Num(p1, i1), Num(p2, i2)) => i1 == i2 && p1 == p2
    _ => false
  }
}

///|
pub impl Hash for Name with fn hash_combine(self, hasher) {
  hasher.combine_int(self.h)
}

///|
/// `Name.cmp` from `Lean/Data/Name.lean`: anonymous < num < str, prefixes compared first,
/// strings compared lexicographically by code point.
pub fn Name::cmp(a : Name, b : Name) -> Int32 {
  if physical_equal(a, b) {
    return 0
  }
  match (a.node, b.node) {
    (Anonymous, Anonymous) => 0
    (Anonymous, _) => -1
    (_, Anonymous) => 1
    (Num(p1, i1), Num(p2, i2)) => {
      let c = p1.cmp(p2)
      if c != 0 {
        c
      } else {
        i1.compare(i2)
      }
    }
    (Num(_, _), Str(_, _)) => -1
    (Str(_, _), Num(_, _)) => 1
    (Str(p1, s1), Str(p2, s2)) => {
      let c = p1.cmp(p2)
      if c != 0 {
        c
      } else {
        lex_compare(s1, s2)
      }
    }
  }
}

///|
pub impl Compare for Name with fn compare(a, b) {
  a.cmp(b)
}

///|
/// Lexicographic comparison by Unicode code point, which is how Lean orders
/// strings. MoonBit's own `String::compare` orders by length first.
pub fn lex_compare(a : String, b : String) -> Int32 {
  let ia = a.iter()
  let ib = b.iter()
  while true {
    match (ia.next(), ib.next()) {
      (None, None) => return 0
      (None, Some(_)) => return -1
      (Some(_), None) => return 1
      (Some(x), Some(y)) => if x != y { return if x < y { -1 } else { 1 } }
    }
  }
  0
}

///|
pub impl Show for Name with fn output(self, logger) {
  match self.node {
    Anonymous => logger.write_string("[anonymous]")
    Str(p, s) => {
      if !p.is_anonymous() {
        Show::output(p, logger)
        logger.write_char('.')
      }
      logger.write_string(s)
    }
    Num(p, i) => {
      if !p.is_anonymous() {
        Show::output(p, logger)
        logger.write_char('.')
      }
      logger.write_string(i.to_string())
    }
  }
}

///|
pub impl @debug.Debug for Name with fn to_repr(self) {
  @debug.Repr::literal(Show::to_string(self))
}

///|
/// Lean `Name.appendAfter`: `x.y` ↦ `x.y<suffix>` (macro scopes are not handled).
pub fn Name::append_after(self : Name, suffix : String) -> Name {
  match self.node {
    Str(p, s) => p.str(s + suffix)
    _ => self.str(suffix)
  }
}

///|
/// Lean `Name.appendIndexAfter`: `x.y` ↦ `x.y_<idx>`.
pub fn Name::append_index_after(self : Name, idx : Int32) -> Name {
  self.append_after("_\{idx}")
}

///|
/// Replace the prefix `prefix` of `self` by `new_prefix` (C++ `name::replace_prefix`).
pub fn Name::replace_prefix(
  self : Name,
  prefix : Name,
  new_prefix : Name,
) -> Name {
  if self == prefix {
    return new_prefix
  }
  match self.node {
    Anonymous => self
    Str(p, s) => {
      let p2 = p.replace_prefix(prefix, new_prefix)
      if physical_equal(p2, p) {
        self
      } else {
        p2.str(s)
      }
    }
    Num(p, i) => {
      let p2 = p.replace_prefix(prefix, new_prefix)
      if physical_equal(p2, p) {
        self
      } else {
        p2.num(i)
      }
    }
  }
}
