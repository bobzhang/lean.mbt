// Strings are UTF-8, because Lean's string positions are byte offsets.

///|
fn str(s : Obj) -> (FixedArray[Byte], Int32) {
  match s {
    Str(data~, size~, ..) => (data, size)
    _ => {
      bad("a string")
      ([], 0)
    }
  }
}

///|
fn utf8_width(c : Int32) -> Int32 {
  if c < 0x80 {
    1
  } else if c < 0x800 {
    2
  } else if c < 0x10000 {
    3
  } else {
    4
  }
}

///|
/// Writes `c` at `at` and returns the offset after it.
fn put_utf8(b : FixedArray[Byte], at : Int32, c : Int32) -> Int32 {
  let n = utf8_width(c)
  match n {
    1 => b[at] = c.to_byte()
    2 => {
      b[at] = (0xc0 | (c >> 6)).to_byte()
      b[at + 1] = (0x80 | (c & 0x3f)).to_byte()
    }
    3 => {
      b[at] = (0xe0 | (c >> 12)).to_byte()
      b[at + 1] = (0x80 | ((c >> 6) & 0x3f)).to_byte()
      b[at + 2] = (0x80 | (c & 0x3f)).to_byte()
    }
    _ => {
      b[at] = (0xf0 | (c >> 18)).to_byte()
      b[at + 1] = (0x80 | ((c >> 12) & 0x3f)).to_byte()
      b[at + 2] = (0x80 | ((c >> 6) & 0x3f)).to_byte()
      b[at + 3] = (0x80 | (c & 0x3f)).to_byte()
    }
  }
  at + n
}

///|
/// The width of the character that starts with the byte `b`.
fn lead_width(b : Byte) -> Int32 {
  let b = b.to_int()
  if b < 0x80 {
    1
  } else if b < 0xe0 {
    2
  } else if b < 0xf0 {
    3
  } else {
    4
  }
}

///|
fn is_boundary(b : Byte) -> Bool {
  (b.to_int() & 0xc0) != 0x80
}

///|
/// The character that starts at `at`.
fn get_utf8(b : FixedArray[Byte], at : Int32) -> Int32 {
  let c = b[at].to_int()
  fn cont(k : Int32) -> Int32 {
    b[at + k].to_int() & 0x3f
  }

  match lead_width(b[at]) {
    1 => c
    2 => ((c & 0x1f) << 6) | cont(1)
    3 => ((c & 0x0f) << 12) | (cont(1) << 6) | cont(2)
    _ => ((c & 0x07) << 18) | (cont(1) << 12) | (cont(2) << 6) | cont(3)
  }
}

///|
pub fn mk_string(s : String) -> Obj {
  let mut size = 0
  let mut len = 0
  for c in s {
    size += utf8_width(c.to_int())
    len += 1
  }
  let data = FixedArray::make(size, b'\x00')
  let mut at = 0
  for c in s {
    at = put_utf8(data, at, c.to_int())
  }
  Str(rc=1, data~, size~, len~)
}

///|
/// borrowed: the MoonBit string of a Lean string
pub fn to_string(s : Obj) -> String {
  let (b, n) = str(s)
  let sb = StringBuilder()
  let mut i = 0
  while i < n {
    sb.write_char(get_utf8(b, i).unsafe_to_char())
    i += lead_width(b[i])
  }
  sb.to_string()
}

///|
/// owned: an exclusive string with the contents of `s` and room for `extra` more bytes.
fn exclusive_string(s : Obj, extra : Int32) -> Obj {
  guard s is (Str(rc~, data~, size~, len~) as c) else {
    bad("a string")
    s
  }
  let need = size + extra
  if rc == 1 && need <= data.length() {
    return s
  }
  let bigger = FixedArray::make(
    if extra == 0 {
      need
    } else {
      need * 2
    },
    b'\x00',
  )
  data.blit_to(bigger, len=size)
  if rc == 1 {
    c.data = bigger
    s
  } else {
    dec(s)
    Str(rc=1, data=bigger, size~, len~)
  }
}

///|
/// owned `s`
pub fn lean_string_push(s : Obj, ch : UInt32) -> Obj {
  let ch = ch.reinterpret_as_int()
  let s = exclusive_string(s, utf8_width(ch))
  guard s is (Str(..) as c) else { s }
  c.size = put_utf8(c.data, c.size, ch)
  c.len += 1
  s
}

///|
/// owned `a`, borrowed `b`
pub fn lean_string_append(a : Obj, b : Obj) -> Obj {
  guard b is Str(data=bytes, size=n, len~, ..) else {
    bad("a string")
    a
  }
  if n == 0 {
    return a
  }
  let a = exclusive_string(a, n)
  guard a is (Str(..) as c) else { a }
  bytes.blit_to(c.data, len=n, dst_offset=c.size)
  c.size += n
  c.len += len
  a
}

///|
/// borrowed: the number of characters
pub fn lean_string_length(s : Obj) -> Obj {
  match s {
    Str(len~, ..) => box(len)
    _ => {
      bad("a string")
      s
    }
  }
}

///|
/// borrowed
pub fn lean_string_utf8_byte_size(s : Obj) -> Obj {
  box(str(s).1)
}

///|
fn compare_strings(a : Obj, b : Obj) -> Int32 {
  let (x, n) = str(a)
  let (y, m) = str(b)
  compare_ranges(x, 0, n, y, 0, m)
}

///|
/// borrowed
pub fn lean_string_dec_eq(a : Obj, b : Obj) -> Byte {
  bool(str(a).1 == str(b).1 && compare_strings(a, b) == 0)
}

///|
/// borrowed; UTF-8 keeps the order of code points
pub fn lean_string_dec_lt(a : Obj, b : Obj) -> Byte {
  bool(compare_strings(a, b) < 0)
}

///|
/// The byte offset of a position, or -1 if it is not the start of a character.
fn offset(b : FixedArray[Byte], n : Int32, i : Obj) -> Int32 {
  match i {
    Scalar(k) if k >= 0L && k < n.to_int64() && is_boundary(b[k.to_int()]) =>
      k.to_int()
    _ => -1
  }
}

///|
/// borrowed; an invalid position gives the default character `'A'`
pub fn lean_string_utf8_get(s : Obj, i : Obj) -> UInt32 {
  let (b, n) = str(s)
  let k = offset(b, n, i)
  if k < 0 {
    65U
  } else {
    get_utf8(b, k).reinterpret_as_uint()
  }
}

///|
/// borrowed; `i` is a valid position
pub fn lean_string_utf8_get_fast(s : Obj, i : Obj) -> UInt32 {
  lean_string_utf8_get(s, i)
}

///|
/// borrowed
pub fn lean_string_utf8_next(s : Obj, i : Obj) -> Obj {
  let (b, n) = str(s)
  let k = offset(b, n, i)
  if k < 0 {
    lean_nat_succ(i)
  } else {
    box(k + lead_width(b[k]))
  }
}

///|
/// borrowed; `i` is a valid position
pub fn lean_string_utf8_next_fast(s : Obj, i : Obj) -> Obj {
  lean_string_utf8_next(s, i)
}

///|
/// borrowed
pub fn lean_string_utf8_at_end(s : Obj, i : Obj) -> Byte {
  match i {
    Scalar(k) => bool(k >= str(s).1.to_int64())
    _ => b'\x01'
  }
}

///|
/// owned: the string of a list of characters
pub fn lean_string_mk(l : Obj) -> Obj {
  let mut s = mk_string("")
  for c in list_elements(l) {
    s = lean_string_push(s, unbox_u32(c))
  }
  s
}

///|
pub fn lean_string_of_usize(n : UInt64) -> Obj {
  mk_string(n.to_string())
}

///|
/// borrowed
pub fn lean_string_hash(s : Obj) -> UInt64 {
  let (b, n) = str(s)
  hash_bytes(b, 0, n)
}

///|
/// MurmurHash2 of `n` bytes from `from` with the seed 11, as in `runtime/hash.cpp`. The order
/// in which a hash map lists its entries depends on it.
fn hash_bytes(b : FixedArray[Byte], from : Int32, n : Int32) -> UInt64 {
  let m = 0xc6a4a7935bd1e995UL
  let mut h = 11UL ^ (n.to_uint64() * m)
  let blocks = n / 8
  for i in 0..<blocks {
    let mut k = 0UL
    for j = 7; j >= 0; j = j - 1 {
      k = (k << 8) | b[from + i * 8 + j].to_uint64()
    }
    k = k * m
    k = k ^ (k >> 47)
    k = k * m
    h = (h ^ k) * m
  }
  let rest = n % 8
  if rest > 0 {
    for j = rest - 1; j >= 0; j = j - 1 {
      h = h ^ (b[from + blocks * 8 + j].to_uint64() << (8 * j))
    }
    h = h * m
  }
  h = h ^ (h >> 47)
  h = h * m
  h ^ (h >> 47)
}

///|
/// borrowed; `i` is a valid byte offset
pub fn lean_string_get_byte_fast(s : Obj, i : Obj) -> Byte {
  str(s).0[amount(i)]
}

///|
/// owned `s`, borrowed `i`: replaces the character at `i`; an invalid position changes nothing
pub fn lean_string_utf8_set(s : Obj, i : Obj, ch : UInt32) -> Obj {
  guard s is (Str(data~, size~, len~, ..) as c) else {
    bad("a string")
    s
  }
  let k = offset(data, size, i)
  if k < 0 {
    return s
  }
  let ch = ch.reinterpret_as_int()
  let old = lead_width(data[k])
  let new = utf8_width(ch)
  if is_exclusive(s) && old == new {
    ignore(put_utf8(c.data, k, ch))
    return s
  }
  let bytes = FixedArray::make(size - old + new, b'\x00')
  data.blit_to(bytes, len=k)
  ignore(put_utf8(bytes, k, ch))
  data.blit_to(
    bytes,
    len=size - k - old,
    src_offset=k + old,
    dst_offset=k + new,
  )
  dec(s)
  Str(rc=1, data=bytes, size=bytes.length(), len~)
}

///|
/// borrowed: whether `len` bytes of `a` from `i` equal those of `b` from `j`
pub fn lean_string_memcmp(
  a : Obj,
  b : Obj,
  i : Obj,
  j : Obj,
  len : Obj,
) -> Byte {
  let (x, y) = (str(a).0, str(b).0)
  let (i, j) = (amount(i), amount(j))
  for k in 0..<amount(len) {
    if x[i + k] != y[j + k] {
      return b'\x00'
    }
  }
  b'\x01'
}

///|
fn substring(b : FixedArray[Byte], from : Int32, to : Int32) -> Obj {
  let data = FixedArray::make(to - from, b'\x00')
  b.blit_to(data, len=to - from, src_offset=from)
  Str(rc=1, data~, size=to - from, len=count_chars(data, to - from))
}

///|
/// borrowed; the positions are valid
pub fn lean_string_utf8_extract_fast(s : Obj, from : Obj, to : Obj) -> Obj {
  let from = amount(from)
  let to = amount(to)
  substring(str(s).0, from, if from < to { to } else { from })
}

///|
/// borrowed: empty if `from` is not a valid position, up to the end if `to` is not
pub fn lean_string_utf8_extract(s : Obj, from : Obj, to : Obj) -> Obj {
  let (b, n) = str(s)
  let i = offset(b, n, from)
  if i < 0 || lean_nat_dec_le(to, from) == b'\x01' {
    return mk_string("")
  }
  let j = offset(b, n, to)
  substring(b, i, if j < 0 { n } else { j })
}

///|
/// borrowed; `none` if the position is invalid
pub fn lean_string_utf8_get_opt(s : Obj, i : Obj) -> Obj {
  let (b, n) = str(s)
  let k = offset(b, n, i)
  if k < 0 {
    small[0]
  } else {
    ctor(1, [box(get_utf8(b, k))], 0)
  }
}

///|
/// borrowed; panics if the position is invalid
pub fn lean_string_utf8_get_bang(s : Obj, i : Obj) -> UInt32 {
  let (b, n) = str(s)
  if offset(b, n, i) < 0 {
    (on_panic.val)("Error: invalid `String.Pos` at `String.get!`")
  }
  lean_string_utf8_get(s, i)
}

///|
/// borrowed: the position before `i`
pub fn lean_string_utf8_prev(s : Obj, i : Obj) -> Obj {
  let (b, n) = str(s)
  match i {
    Scalar(k) if k > 0L && k <= n.to_int64() => {
      let mut k = k.to_int() - 1
      while !is_boundary(b[k]) {
        k -= 1
      }
      box(k)
    }
    _ => lean_nat_pred(i)
  }
}

///|
/// borrowed: whether `i` is the start of a character or the end
pub fn lean_string_is_valid_pos(s : Obj, i : Obj) -> Byte {
  let (b, n) = str(s)
  bool((i is Scalar(k) && k == n.to_int64()) || offset(b, n, i) >= 0)
}

///|
/// borrowed; `i` is a valid byte offset
pub fn lean_string_uget_byte_fast(s : Obj, i : UInt64) -> Byte {
  str(s).0[i.to_int()]
}

///|
/// borrowed
pub fn lean_string_compare(a : Obj, b : Obj) -> Byte {
  ordering(compare_strings(a, b))
}

///|
fn compare_substrings(a : Obj, b : Obj, i : Obj, j : Obj, len : Obj) -> Int32 {
  let len = amount(len)
  compare_ranges(str(a).0, amount(i), len, str(b).0, amount(j), len)
}

///|
/// borrowed: compares `len` bytes of `a` from `i` with those of `b` from `j`
pub fn lean_string_memcmp_lt(
  a : Obj,
  b : Obj,
  i : Obj,
  j : Obj,
  len : Obj,
) -> Byte {
  bool(compare_substrings(a, b, i, j, len) < 0)
}

///|
/// borrowed
pub fn lean_string_memcmp_compare(
  a : Obj,
  b : Obj,
  i : Obj,
  j : Obj,
  len : Obj,
) -> Byte {
  ordering(compare_substrings(a, b, i, j, len))
}

///|
/// owned
pub fn lean_string_mark_linear(s : Obj) -> Obj {
  s
}

///|
/// borrowed `a`, owned `b`
pub fn lean_string_propagate_mark(a : Obj, b : Obj) -> Obj {
  ignore(a)
  b
}
