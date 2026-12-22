// `ByteArray`, and the parts of strings that work on their UTF-8 bytes.

///|
/// The buffer of a byte array and how much of it is used.
fn bytes(a : Obj) -> (FixedArray[Byte], Int32) {
  match a {
    Bytes(data~, size~, ..) => (data, size)
    _ => {
      bad("a byte array")
      ([], 0)
    }
  }
}

///|
/// An exclusive byte array that takes over `data`.
fn byte_array(data : FixedArray[Byte]) -> Obj {
  Bytes(rc=1, data~, size=data.length())
}

///|
/// owned: an exclusive byte array with the contents of `a` and room for `need` bytes. If it has
/// to grow, it gets twice the room unless `exact`.
fn exclusive_bytes(a : Obj, need : Int32, exact : Bool) -> Obj {
  guard a is (Bytes(rc~, data~, size~) as c) else {
    bad("a byte array")
    a
  }
  if rc == 1 && need <= data.length() {
    return a
  }
  let room = if need <= size {
    size
  } else if exact || need > 0x3fffffff {
    need
  } else {
    need * 2
  }
  let bigger = FixedArray::make(room, b'\x00')
  data.blit_to(bigger, len=size)
  if rc == 1 {
    c.data = bigger
    a
  } else {
    dec(a)
    Bytes(rc=1, data=bigger, size~)
  }
}

///|
/// The index of a `Nat`, or -1 if it is not below `size`.
fn byte_index(size : Int32, i : Obj) -> Int32 {
  match i {
    Scalar(n) if n >= 0L && n < size.to_int64() => n.to_int()
    _ => -1
  }
}

///|
/// The smaller of a `Nat` and `limit`.
fn clamp(n : Obj, limit : Int32) -> Int32 {
  match n {
    Scalar(k) if k < limit.to_int64() => k.to_int()
    _ => limit
  }
}

///|
/// The byte at `i`, which the caller has proved to be in bounds. The buffer may be longer than
/// the array, so MoonBit's own check is not enough to notice a mistake.
fn byte_at(a : Obj, i : Int32) -> Byte {
  let (b, n) = bytes(a)
  if i < 0 || i >= n {
    bad("an index in bounds")
  }
  b[i]
}

///|
/// borrowed capacity
pub fn lean_mk_empty_byte_array(capacity : Obj) -> Obj {
  Bytes(
    rc=1,
    data=FixedArray::make(
      match capacity {
        Scalar(n) if n >= 0L && n <= 0x1000000L => n.to_int()
        _ => 0
      },
      b'\x00',
    ),
    size=0,
  )
}

///|
/// owned: the byte array of an `Array UInt8`
pub fn lean_byte_array_mk(a : Obj) -> Obj {
  let xs = data(a)
  let r = byte_array(FixedArray::makei(xs.length(), i => unbox_u8(xs[i])))
  dec(a)
  r
}

///|
/// owned: the `Array UInt8` of a byte array
pub fn lean_byte_array_data(a : Obj) -> Obj {
  let (b, n) = bytes(a)
  let r = array(Array::makei(n, i => box_u8(b[i])))
  dec(a)
  r
}

///|
/// borrowed
pub fn lean_byte_array_size(a : Obj) -> Obj {
  box(bytes(a).1)
}

///|
/// borrowed: the size of a `ByteArray` or a `FloatArray`
pub fn lean_sarray_size(a : Obj) -> UInt64 {
  match a {
    Arr(data~, ..) => data.length().to_uint64()
    _ => bytes(a).1.to_uint64()
  }
}

///|
/// borrowed; out of bounds, 0
pub fn lean_byte_array_get(a : Obj, i : Obj) -> Byte {
  let (b, n) = bytes(a)
  let k = byte_index(n, i)
  if k < 0 {
    out_of_bounds()
    b'\x00'
  } else {
    b[k]
  }
}

///|
/// borrowed
pub fn lean_byte_array_get_as_nat(a : Obj, i : Obj) -> Obj {
  box_u8(lean_byte_array_get(a, i))
}

///|
/// borrowed; `i` is in bounds
pub fn lean_byte_array_fget(a : Obj, i : Obj) -> Byte {
  byte_at(a, amount(i))
}

///|
/// borrowed; `i` is in bounds
pub fn lean_byte_array_uget(a : Obj, i : UInt64) -> Byte {
  byte_at(a, i.to_int())
}

///|
/// owned `a`; writes the low `width` bytes of `v` at `i`, which are in bounds
fn put_bytes(a : Obj, i : Int32, width : Int32, v : UInt64) -> Obj {
  let size = bytes(a).1
  if i < 0 || i > size - width {
    bad("an index in bounds")
  }
  let a = exclusive_bytes(a, size, true)
  let b = bytes(a).0
  for k in 0..<width {
    b[i + k] = (v >> (8 * k)).to_byte()
  }
  a
}

///|
/// owned `a`, borrowed `i`; out of bounds, `a` is unchanged
pub fn lean_byte_array_set(a : Obj, i : Obj, v : Byte) -> Obj {
  let k = byte_index(bytes(a).1, i)
  if k < 0 {
    out_of_bounds()
    a
  } else {
    put_bytes(a, k, 1, v.to_uint64())
  }
}

///|
/// owned `a`, borrowed `i`, which is in bounds
pub fn lean_byte_array_fset(a : Obj, i : Obj, v : Byte) -> Obj {
  put_bytes(a, amount(i), 1, v.to_uint64())
}

///|
/// owned `a`; `i` is in bounds
pub fn lean_byte_array_uset(a : Obj, i : UInt64, v : Byte) -> Obj {
  put_bytes(a, i.to_int(), 1, v.to_uint64())
}

///|
/// Reads `width` bytes at `i`, which are in bounds.
fn get_bytes(a : Obj, i : Int32, width : Int32) -> UInt64 {
  let (b, n) = bytes(a)
  if i < 0 || i > n - width {
    bad("an index in bounds")
  }
  let mut r = 0UL
  for k = width - 1; k >= 0; k = k - 1 {
    r = (r << 8) | b[i + k].to_uint64()
  }
  r
}

///|
/// borrowed
pub fn lean_byte_array_uget_uint16_le(a : Obj, i : UInt64) -> UInt16 {
  get_bytes(a, i.to_int(), 2).to_uint16()
}

///|
/// borrowed
pub fn lean_byte_array_uget_uint32_le(a : Obj, i : UInt64) -> UInt32 {
  get_bytes(a, i.to_int(), 4).to_uint()
}

///|
/// borrowed
pub fn lean_byte_array_uget_uint64_le(a : Obj, i : UInt64) -> UInt64 {
  get_bytes(a, i.to_int(), 8)
}

///|
/// owned `a`
pub fn lean_byte_array_uset_uint16_le(a : Obj, i : UInt64, v : UInt16) -> Obj {
  put_bytes(a, i.to_int(), 2, v.to_uint64())
}

///|
/// owned `a`
pub fn lean_byte_array_uset_uint32_le(a : Obj, i : UInt64, v : UInt32) -> Obj {
  put_bytes(a, i.to_int(), 4, v.to_uint64())
}

///|
/// owned `a`
pub fn lean_byte_array_uset_uint64_le(a : Obj, i : UInt64, v : UInt64) -> Obj {
  put_bytes(a, i.to_int(), 8, v)
}

///|
/// owned
pub fn lean_byte_array_push(a : Obj, v : Byte) -> Obj {
  let a = exclusive_bytes(a, bytes(a).1 + 1, false)
  guard a is (Bytes(..) as c) else { a }
  c.data[c.size] = v
  c.size += 1
  a
}

///|
/// borrowed
pub fn lean_byte_array_replicate(n : Obj, v : Byte) -> Obj {
  byte_array(FixedArray::make(amount(n), v))
}

///|
/// owned `a`, borrowed `n`: the first `n` bytes
pub fn lean_byte_array_shrink(a : Obj, n : Obj) -> Obj {
  let size = bytes(a).1
  let k = clamp(n, size)
  if k == size {
    return a
  }
  let a = exclusive_bytes(a, size, true)
  guard a is (Bytes(..) as c) else { a }
  c.size = k
  a
}

///|
/// borrowed `src` and numbers, owned `dest`: overwrites `dest` from `dest_off` with up to `len`
/// bytes of `src` from `src_off`, and extends it if needed
pub fn lean_byte_array_copy_slice(
  src : Obj,
  src_off : Obj,
  dest : Obj,
  dest_off : Obj,
  len : Obj,
  exact : Byte,
) -> Obj {
  let (from, n) = bytes(src)
  let m = bytes(dest).1
  // An offset past the end copies nothing, and so does the end itself.
  let src_off = clamp(src_off, n)
  let len = clamp(len, n - src_off)
  if len == 0 {
    return dest
  }
  let dest_off = clamp(dest_off, m)
  let size = if dest_off + len > m { dest_off + len } else { m }
  // If `src` is `dest`, it is shared, so this copies it and the ranges do not overlap.
  let r = exclusive_bytes(dest, size, exact != b'\x00')
  guard r is (Bytes(..) as c) else { r }
  from.blit_to(c.data, len~, src_offset=src_off, dst_offset=dest_off)
  c.size = size
  r
}

///|
/// Compares `n` bytes of `a` from `i` with `m` bytes of `b` from `j`, in dictionary order.
fn compare_ranges(
  a : FixedArray[Byte],
  i : Int32,
  n : Int32,
  b : FixedArray[Byte],
  j : Int32,
  m : Int32,
) -> Int32 {
  let k = if n < m { n } else { m }
  for d in 0..<k {
    let c = a[i + d].to_int() - b[j + d].to_int()
    if c != 0 {
      return c
    }
  }
  n - m
}

///|
/// The constructor of `Ordering` for the sign of a comparison.
fn ordering(c : Int32) -> Byte {
  if c < 0 {
    b'\x00'
  } else if c == 0 {
    b'\x01'
  } else {
    b'\x02'
  }
}

///|
fn compare_byte_arrays(a : Obj, b : Obj) -> Int32 {
  let (x, n) = bytes(a)
  let (y, m) = bytes(b)
  compare_ranges(x, 0, n, y, 0, m)
}

///|
/// borrowed
pub fn lean_sarray_dec_eq(a : Obj, b : Obj) -> Byte {
  bool(bytes(a).1 == bytes(b).1 && compare_byte_arrays(a, b) == 0)
}

///|
/// borrowed
pub fn lean_byte_array_dec_lt(a : Obj, b : Obj) -> Byte {
  bool(compare_byte_arrays(a, b) < 0)
}

///|
/// borrowed
pub fn lean_byte_array_compare(a : Obj, b : Obj) -> Byte {
  ordering(compare_byte_arrays(a, b))
}

///|
/// borrowed
pub fn lean_byte_array_hash(a : Obj) -> UInt64 {
  let (b, n) = bytes(a)
  hash_bytes(b, 0, n)
}

///|
/// The object, start and end of a `String.Slice` or `ByteSlice`.
fn slice(s : Obj) -> (Obj, Int32, Int32) {
  (proj(s, 0), amount(proj(s, 1)), amount(proj(s, 2)))
}

///|
/// borrowed
pub fn lean_byteslice_beq(a : Obj, b : Obj) -> Byte {
  let (x, i, i_end) = slice(a)
  let (y, j, j_end) = slice(b)
  let (n, m) = (i_end - i, j_end - j)
  bool(n == m && compare_ranges(bytes(x).0, i, n, bytes(y).0, j, m) == 0)
}

///|
/// owned. Lean's linearity marks only help to find accidental copies.
pub fn lean_sarray_mark_linear(a : Obj) -> Obj {
  a
}

///|
/// borrowed `a`, owned `b`
pub fn lean_sarray_propagate_mark(a : Obj, b : Obj) -> Obj {
  ignore(a)
  b
}

// Strings and their bytes

///|
/// owned: takes over the buffer of an exclusive string
pub fn lean_string_to_utf8(s : Obj) -> Obj {
  guard s is (Str(rc~, data~, size~, ..) as c) else {
    bad("a string")
    s
  }
  if rc == 1 {
    c.rc = -1
    return Bytes(rc=1, data~, size~)
  }
  let copy = FixedArray::make(size, b'\x00')
  data.blit_to(copy, len=size)
  dec(s)
  byte_array(copy)
}

///|
/// owned; the bytes are valid UTF-8. Takes over the buffer of an exclusive array.
pub fn lean_string_from_utf8_unchecked(a : Obj) -> Obj {
  guard a is (Bytes(rc~, data~, size~) as c) else {
    bad("a byte array")
    a
  }
  if rc == 1 {
    c.rc = -1
    return Str(rc=1, data~, size~, len=count_chars(data, size))
  }
  let r = substring(data, 0, size)
  dec(a)
  r
}

///|
fn count_chars(b : FixedArray[Byte], size : Int32) -> Int32 {
  let mut len = 0
  for i in 0..<size {
    if is_boundary(b[i]) {
      len += 1
    }
  }
  len
}

///|
/// borrowed: whether the bytes are UTF-8, without overlong forms and surrogates
pub fn lean_string_validate_utf8(a : Obj) -> Byte {
  let (b, n) = bytes(a)
  let mut i = 0
  while i < n {
    let c = b[i].to_int()
    let width = if c < 0x80 {
      1
    } else if c < 0xc0 || c >= 0xf8 {
      return b'\x00'
    } else {
      lead_width(b[i])
    }
    if width > n - i {
      return b'\x00'
    }
    for k in 1..<width {
      if is_boundary(b[i + k]) {
        return b'\x00'
      }
    }
    let r = get_utf8(b, i)
    if utf8_width(r) != width || r > 0x10ffff || (r >= 0xd800 && r <= 0xdfff) {
      return b'\x00'
    }
    i += width
  }
  b'\x01'
}

///|
/// The number with the decimal digits `digits`, most significant first. Joins blocks of equal
/// size pairwise, so that long numbers do not take quadratic time.
fn decimal(digits : Array[Byte]) -> Obj {
  let mut blocks : Array[BigInt] = []
  let mut end = digits.length()
  while end > 0 {
    let start = if end > 18 { end - 18 } else { 0 }
    let mut v = 0L
    for i in start..<end {
      v = v * 10L + (digits[i].to_int() - 48).to_int64()
    }
    if start == 0 && blocks.is_empty() {
      return scalar(v)
    }
    blocks.push(BigInt::from_int64(v))
    end = start
  }
  if blocks.is_empty() {
    return small[0]
  }
  let mut base = BigInt::from_int64(1000000000000000000L)
  while blocks.length() > 1 {
    let old = blocks
    blocks = Array::makei((old.length() + 1) / 2, i => {
      if 2 * i + 1 < old.length() {
        old[2 * i] + old[2 * i + 1] * base
      } else {
        old[2 * i]
      }
    })
    if blocks.length() > 1 {
      base = base * base
    }
  }
  norm(blocks[0])
}

///|
/// The value of the digits in `b[from..to]` as an `Option Nat`. If `strict`, each `_` must
/// follow a digit and the last byte must be a digit; otherwise a `_` can be anywhere.
fn parse_digits(
  b : FixedArray[Byte],
  from : Int32,
  to : Int32,
  strict : Bool,
) -> Obj {
  let digits = []
  let mut after_digit = false
  for i in from..<to {
    if b[i] >= b'0' && b[i] <= b'9' {
      digits.push(b[i])
      after_digit = true
    } else if b[i] == b'_' && (after_digit || !strict) {
      after_digit = false
    } else {
      return small[0]
    }
  }
  if strict && !after_digit {
    return small[0]
  }
  ctor(1, [decimal(digits)], 0)
}

///|
/// owned: `String.Slice.toNat?`. Lean implements it in Lean, on top of its own representation
/// of big numbers, which is not the one used here.
pub fn lean_string_slice_to_nat(s : Obj) -> Obj {
  let (string, from, to) = slice(s)
  let r = parse_digits(str(string).0, from, to, true)
  dec(s)
  r
}

///|
/// owned: the value of the digits of a string that may contain `_` anywhere
pub fn lean_decode_decimal_lit(s : Obj) -> Obj {
  let (b, n) = str(s)
  let r = parse_digits(b, 0, n, false)
  dec(s)
  r
}

///|
/// borrowed: the hash of a `String.Slice`
pub fn lean_slice_hash(s : Obj) -> UInt64 {
  let (string, from, to) = slice(s)
  hash_bytes(str(string).0, from, to - from)
}
