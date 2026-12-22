// Small open-addressing hash tables keyed by a pair of `Int64`s: (expression
// node id, binder offset) or (node id, node id). They replace generic
// `Map`/`Set`s with tuple keys on the hottest paths (substitution, traversal
// and structural equality), where tuple keys, boxed entries and per-entry
// allocation dominated the profile.
//
// Keys are stored inline in a flat `FixedArray[Int64]` (two slots per entry),
// so a lookup touches one cache line and allocates nothing. Both tables start
// unallocated and grow by doubling at 50% load.

///|
const ID_TABLE_EMPTY : Int64 = -1

///|
const ID_TABLE_INIT_CAP : Int32 = 8

///|
fn id_table_slot(a : Int64, b : Int64, mask : Int32) -> Int32 {
  let h = a * -7046029254386353131L + b * -4417276706812531889L
  (h ^ (h >> 29)).to_int() & mask
}

///|
/// Map from `(Int64, Int64)` keys (first component non-negative) to `Expr`.
priv struct IdExprTable {
  mut keys : FixedArray[Int64]
  mut vals : FixedArray[Expr?]
  mut size : Int32
  /// Composite nodes still to visit before memoisation starts; see `warm`.
  mut cold : Int32
}

///|
fn IdExprTable::new() -> IdExprTable {
  { keys: [], vals: [], size: 0, cold: ID_TABLE_COLD_VISITS, }
}

///|
/// Most traversals are small, and for them a memo table costs more than it
/// saves. Callers ask `warm()` once per composite node and only use the table
/// once it says true, after `ID_TABLE_COLD_VISITS` nodes: the worst case for
/// a heavily shared DAG is then only that many redundant visits.
const ID_TABLE_COLD_VISITS : Int32 = 128

///|
fn IdExprTable::warm(self : IdExprTable) -> Bool {
  if self.cold > 0 {
    self.cold -= 1
    false
  } else {
    true
  }
}

///|
fn IdExprTable::get(self : IdExprTable, a : Int64, b : Int64) -> Expr? {
  let cap = self.vals.length()
  if cap == 0 {
    return None
  }
  let mask = cap - 1
  let mut i = id_table_slot(a, b, mask)
  while true {
    let k = self.keys[2 * i]
    if k == ID_TABLE_EMPTY {
      return None
    }
    if k == a && self.keys[2 * i + 1] == b {
      return self.vals[i]
    }
    i = (i + 1) & mask
  }
  None
}

///|
fn IdExprTable::grow(self : IdExprTable) -> Unit {
  let old_keys = self.keys
  let old_vals = self.vals
  let old_cap = old_vals.length()
  let cap = if old_cap == 0 { ID_TABLE_INIT_CAP } else { old_cap * 2 }
  let mask = cap - 1
  let keys = FixedArray::make(2 * cap, ID_TABLE_EMPTY)
  let vals : FixedArray[Expr?] = FixedArray::make(cap, None)
  for j in 0..<old_cap {
    let a = old_keys[2 * j]
    if a != ID_TABLE_EMPTY {
      let b = old_keys[2 * j + 1]
      let mut i = id_table_slot(a, b, mask)
      while keys[2 * i] != ID_TABLE_EMPTY {
        i = (i + 1) & mask
      }
      keys[2 * i] = a
      keys[2 * i + 1] = b
      vals[i] = old_vals[j]
    }
  }
  self.keys = keys
  self.vals = vals
}

///|
fn IdExprTable::set(self : IdExprTable, a : Int64, b : Int64, v : Expr) -> Unit {
  if 2 * (self.size + 1) > self.vals.length() {
    self.grow()
  }
  let mask = self.vals.length() - 1
  let mut i = id_table_slot(a, b, mask)
  while true {
    let k = self.keys[2 * i]
    if k == ID_TABLE_EMPTY {
      self.keys[2 * i] = a
      self.keys[2 * i + 1] = b
      self.vals[i] = Some(v)
      self.size += 1
      return
    }
    if k == a && self.keys[2 * i + 1] == b {
      self.vals[i] = Some(v)
      return
    }
    i = (i + 1) & mask
  }
}

///|
/// Set of `(Int64, Int64)` keys (first component non-negative).
priv struct IdSet {
  mut keys : FixedArray[Int64]
  mut size : Int32
  mut cold : Int32
}

///|
fn IdSet::new() -> IdSet {
  { keys: [], size: 0, cold: ID_TABLE_COLD_VISITS, }
}

///|
/// Same contract as `IdExprTable::warm`.
fn IdSet::warm(self : IdSet) -> Bool {
  if self.cold > 0 {
    self.cold -= 1
    false
  } else {
    true
  }
}

///|
fn IdSet::grow(self : IdSet) -> Unit {
  let old = self.keys
  let old_cap = old.length() / 2
  let cap = if old_cap == 0 { ID_TABLE_INIT_CAP } else { old_cap * 2 }
  let mask = cap - 1
  let keys = FixedArray::make(2 * cap, ID_TABLE_EMPTY)
  for j in 0..<old_cap {
    let a = old[2 * j]
    if a != ID_TABLE_EMPTY {
      let b = old[2 * j + 1]
      let mut i = id_table_slot(a, b, mask)
      while keys[2 * i] != ID_TABLE_EMPTY {
        i = (i + 1) & mask
      }
      keys[2 * i] = a
      keys[2 * i + 1] = b
    }
  }
  self.keys = keys
}

///|
/// Insert `(a, b)`; returns true if it was not present before.
fn IdSet::insert_and_check(self : IdSet, a : Int64, b : Int64) -> Bool {
  if 4 * (self.size + 1) > self.keys.length() {
    self.grow()
  }
  let mask = self.keys.length() / 2 - 1
  let mut i = id_table_slot(a, b, mask)
  while true {
    let k = self.keys[2 * i]
    if k == ID_TABLE_EMPTY {
      self.keys[2 * i] = a
      self.keys[2 * i + 1] = b
      self.size += 1
      return true
    }
    if k == a && self.keys[2 * i + 1] == b {
      return false
    }
    i = (i + 1) & mask
  }
  false
}
