// Fixed-width integers. Arithmetic wraps, `n / 0 = 0`, `n % 0 = n`, and shift amounts are
// taken modulo the width, as in `lean.h`. `USize` has 64 bits on every backend.

///|
pub fn lean_uint8_add(a : Byte, b : Byte) -> Byte {
  (a.to_uint() + b.to_uint()).to_byte()
}

///|
pub fn lean_uint8_sub(a : Byte, b : Byte) -> Byte {
  (a.to_uint() - b.to_uint()).to_byte()
}

///|
pub fn lean_uint8_mul(a : Byte, b : Byte) -> Byte {
  (a.to_uint() * b.to_uint()).to_byte()
}

///|
pub fn lean_uint8_neg(a : Byte) -> Byte {
  lean_uint8_sub(b'\x00', a)
}

///|
pub fn lean_uint8_div(a : Byte, b : Byte) -> Byte {
  if b == b'\x00' {
    b
  } else {
    (a.to_uint() / b.to_uint()).to_byte()
  }
}

///|
pub fn lean_uint8_mod(a : Byte, b : Byte) -> Byte {
  if b == b'\x00' {
    a
  } else {
    (a.to_uint() % b.to_uint()).to_byte()
  }
}

///|
pub fn lean_uint8_land(a : Byte, b : Byte) -> Byte {
  (a.to_uint() & b.to_uint()).to_byte()
}

///|
pub fn lean_uint8_lor(a : Byte, b : Byte) -> Byte {
  (a.to_uint() | b.to_uint()).to_byte()
}

///|
pub fn lean_uint8_xor(a : Byte, b : Byte) -> Byte {
  (a.to_uint() ^ b.to_uint()).to_byte()
}

///|
pub fn lean_uint8_complement(a : Byte) -> Byte {
  (a.to_uint() ^ 0xffU).to_byte()
}

///|
pub fn lean_uint8_shift_left(a : Byte, b : Byte) -> Byte {
  let n = b.to_int() & 7
  (a.to_uint() << n).to_byte()
}

///|
pub fn lean_uint8_shift_right(a : Byte, b : Byte) -> Byte {
  let n = b.to_int() & 7
  (a.to_uint() >> n).to_byte()
}

///|
pub fn lean_uint8_dec_eq(a : Byte, b : Byte) -> Byte {
  bool(a == b)
}

///|
pub fn lean_uint8_dec_lt(a : Byte, b : Byte) -> Byte {
  bool(a < b)
}

///|
pub fn lean_uint8_dec_le(a : Byte, b : Byte) -> Byte {
  bool(a <= b)
}

///|
/// owned
pub fn lean_uint8_of_nat_mk(a : Obj) -> Byte {
  lean_uint8_of_nat(a)
}

///|
pub fn lean_uint16_add(a : UInt16, b : UInt16) -> UInt16 {
  (a.to_uint() + b.to_uint()).to_uint16()
}

///|
pub fn lean_uint16_sub(a : UInt16, b : UInt16) -> UInt16 {
  (a.to_uint() - b.to_uint()).to_uint16()
}

///|
pub fn lean_uint16_mul(a : UInt16, b : UInt16) -> UInt16 {
  (a.to_uint() * b.to_uint()).to_uint16()
}

///|
pub fn lean_uint16_neg(a : UInt16) -> UInt16 {
  lean_uint16_sub((0 : UInt16), a)
}

///|
pub fn lean_uint16_div(a : UInt16, b : UInt16) -> UInt16 {
  if b == (0 : UInt16) {
    b
  } else {
    (a.to_uint() / b.to_uint()).to_uint16()
  }
}

///|
pub fn lean_uint16_mod(a : UInt16, b : UInt16) -> UInt16 {
  if b == (0 : UInt16) {
    a
  } else {
    (a.to_uint() % b.to_uint()).to_uint16()
  }
}

///|
pub fn lean_uint16_land(a : UInt16, b : UInt16) -> UInt16 {
  (a.to_uint() & b.to_uint()).to_uint16()
}

///|
pub fn lean_uint16_lor(a : UInt16, b : UInt16) -> UInt16 {
  (a.to_uint() | b.to_uint()).to_uint16()
}

///|
pub fn lean_uint16_xor(a : UInt16, b : UInt16) -> UInt16 {
  (a.to_uint() ^ b.to_uint()).to_uint16()
}

///|
pub fn lean_uint16_complement(a : UInt16) -> UInt16 {
  (a.to_uint() ^ 0xffffU).to_uint16()
}

///|
pub fn lean_uint16_shift_left(a : UInt16, b : UInt16) -> UInt16 {
  let n = b.to_int() & 15
  (a.to_uint() << n).to_uint16()
}

///|
pub fn lean_uint16_shift_right(a : UInt16, b : UInt16) -> UInt16 {
  let n = b.to_int() & 15
  (a.to_uint() >> n).to_uint16()
}

///|
pub fn lean_uint16_dec_eq(a : UInt16, b : UInt16) -> Byte {
  bool(a == b)
}

///|
pub fn lean_uint16_dec_lt(a : UInt16, b : UInt16) -> Byte {
  bool(a < b)
}

///|
pub fn lean_uint16_dec_le(a : UInt16, b : UInt16) -> Byte {
  bool(a <= b)
}

///|
/// owned
pub fn lean_uint16_of_nat_mk(a : Obj) -> UInt16 {
  lean_uint16_of_nat(a)
}

///|
pub fn lean_uint32_add(a : UInt32, b : UInt32) -> UInt32 {
  a + b
}

///|
pub fn lean_uint32_sub(a : UInt32, b : UInt32) -> UInt32 {
  a - b
}

///|
pub fn lean_uint32_mul(a : UInt32, b : UInt32) -> UInt32 {
  a * b
}

///|
pub fn lean_uint32_neg(a : UInt32) -> UInt32 {
  lean_uint32_sub(0U, a)
}

///|
pub fn lean_uint32_div(a : UInt32, b : UInt32) -> UInt32 {
  if b == 0U {
    b
  } else {
    a / b
  }
}

///|
pub fn lean_uint32_mod(a : UInt32, b : UInt32) -> UInt32 {
  if b == 0U {
    a
  } else {
    a % b
  }
}

///|
pub fn lean_uint32_land(a : UInt32, b : UInt32) -> UInt32 {
  a & b
}

///|
pub fn lean_uint32_lor(a : UInt32, b : UInt32) -> UInt32 {
  a | b
}

///|
pub fn lean_uint32_xor(a : UInt32, b : UInt32) -> UInt32 {
  a ^ b
}

///|
pub fn lean_uint32_complement(a : UInt32) -> UInt32 {
  a ^ 0xffffffffU
}

///|
pub fn lean_uint32_shift_left(a : UInt32, b : UInt32) -> UInt32 {
  let n = b.reinterpret_as_int() & 31
  a << n
}

///|
pub fn lean_uint32_shift_right(a : UInt32, b : UInt32) -> UInt32 {
  let n = b.reinterpret_as_int() & 31
  a >> n
}

///|
pub fn lean_uint32_dec_eq(a : UInt32, b : UInt32) -> Byte {
  bool(a == b)
}

///|
pub fn lean_uint32_dec_lt(a : UInt32, b : UInt32) -> Byte {
  bool(a < b)
}

///|
pub fn lean_uint32_dec_le(a : UInt32, b : UInt32) -> Byte {
  bool(a <= b)
}

///|
/// owned
pub fn lean_uint32_of_nat_mk(a : Obj) -> UInt32 {
  lean_uint32_of_nat(a)
}

///|
pub fn lean_uint64_add(a : UInt64, b : UInt64) -> UInt64 {
  a + b
}

///|
pub fn lean_uint64_sub(a : UInt64, b : UInt64) -> UInt64 {
  a - b
}

///|
pub fn lean_uint64_mul(a : UInt64, b : UInt64) -> UInt64 {
  a * b
}

///|
pub fn lean_uint64_neg(a : UInt64) -> UInt64 {
  lean_uint64_sub(0UL, a)
}

///|
pub fn lean_uint64_div(a : UInt64, b : UInt64) -> UInt64 {
  if b == 0UL {
    b
  } else {
    a / b
  }
}

///|
pub fn lean_uint64_mod(a : UInt64, b : UInt64) -> UInt64 {
  if b == 0UL {
    a
  } else {
    a % b
  }
}

///|
pub fn lean_uint64_land(a : UInt64, b : UInt64) -> UInt64 {
  a & b
}

///|
pub fn lean_uint64_lor(a : UInt64, b : UInt64) -> UInt64 {
  a | b
}

///|
pub fn lean_uint64_xor(a : UInt64, b : UInt64) -> UInt64 {
  a ^ b
}

///|
pub fn lean_uint64_complement(a : UInt64) -> UInt64 {
  a ^ 0xffffffffffffffffUL
}

///|
pub fn lean_uint64_shift_left(a : UInt64, b : UInt64) -> UInt64 {
  let n = b.to_int() & 63
  a << n
}

///|
pub fn lean_uint64_shift_right(a : UInt64, b : UInt64) -> UInt64 {
  let n = b.to_int() & 63
  a >> n
}

///|
pub fn lean_uint64_dec_eq(a : UInt64, b : UInt64) -> Byte {
  bool(a == b)
}

///|
pub fn lean_uint64_dec_lt(a : UInt64, b : UInt64) -> Byte {
  bool(a < b)
}

///|
pub fn lean_uint64_dec_le(a : UInt64, b : UInt64) -> Byte {
  bool(a <= b)
}

///|
/// owned
pub fn lean_uint64_of_nat_mk(a : Obj) -> UInt64 {
  lean_uint64_of_nat(a)
}

///|
pub fn lean_usize_add(a : UInt64, b : UInt64) -> UInt64 {
  a + b
}

///|
pub fn lean_usize_sub(a : UInt64, b : UInt64) -> UInt64 {
  a - b
}

///|
pub fn lean_usize_mul(a : UInt64, b : UInt64) -> UInt64 {
  a * b
}

///|
pub fn lean_usize_neg(a : UInt64) -> UInt64 {
  lean_usize_sub(0UL, a)
}

///|
pub fn lean_usize_div(a : UInt64, b : UInt64) -> UInt64 {
  if b == 0UL {
    b
  } else {
    a / b
  }
}

///|
pub fn lean_usize_mod(a : UInt64, b : UInt64) -> UInt64 {
  if b == 0UL {
    a
  } else {
    a % b
  }
}

///|
pub fn lean_usize_land(a : UInt64, b : UInt64) -> UInt64 {
  a & b
}

///|
pub fn lean_usize_lor(a : UInt64, b : UInt64) -> UInt64 {
  a | b
}

///|
pub fn lean_usize_xor(a : UInt64, b : UInt64) -> UInt64 {
  a ^ b
}

///|
pub fn lean_usize_complement(a : UInt64) -> UInt64 {
  a ^ 0xffffffffffffffffUL
}

///|
pub fn lean_usize_shift_left(a : UInt64, b : UInt64) -> UInt64 {
  let n = b.to_int() & 63
  a << n
}

///|
pub fn lean_usize_shift_right(a : UInt64, b : UInt64) -> UInt64 {
  let n = b.to_int() & 63
  a >> n
}

///|
pub fn lean_usize_dec_eq(a : UInt64, b : UInt64) -> Byte {
  bool(a == b)
}

///|
pub fn lean_usize_dec_lt(a : UInt64, b : UInt64) -> Byte {
  bool(a < b)
}

///|
pub fn lean_usize_dec_le(a : UInt64, b : UInt64) -> Byte {
  bool(a <= b)
}

///|
/// owned
pub fn lean_usize_of_nat_mk(a : Obj) -> UInt64 {
  lean_usize_of_nat(a)
}

///|
pub fn lean_uint8_to_uint16(a : Byte) -> UInt16 {
  a.to_uint16()
}

///|
pub fn lean_uint8_to_uint32(a : Byte) -> UInt32 {
  a.to_uint()
}

///|
pub fn lean_uint8_to_uint64(a : Byte) -> UInt64 {
  a.to_uint64()
}

///|
pub fn lean_uint8_to_usize(a : Byte) -> UInt64 {
  a.to_uint64()
}

///|
pub fn lean_uint16_to_uint8(a : UInt16) -> Byte {
  a.to_byte()
}

///|
pub fn lean_uint16_to_uint32(a : UInt16) -> UInt32 {
  a.to_uint()
}

///|
pub fn lean_uint16_to_uint64(a : UInt16) -> UInt64 {
  a.to_uint64()
}

///|
pub fn lean_uint16_to_usize(a : UInt16) -> UInt64 {
  a.to_uint64()
}

///|
pub fn lean_uint32_to_uint8(a : UInt32) -> Byte {
  a.to_byte()
}

///|
pub fn lean_uint32_to_uint16(a : UInt32) -> UInt16 {
  a.to_uint16()
}

///|
pub fn lean_uint32_to_uint64(a : UInt32) -> UInt64 {
  a.to_uint64()
}

///|
pub fn lean_uint32_to_usize(a : UInt32) -> UInt64 {
  a.to_uint64()
}

///|
pub fn lean_uint64_to_uint8(a : UInt64) -> Byte {
  a.to_byte()
}

///|
pub fn lean_uint64_to_uint16(a : UInt64) -> UInt16 {
  a.to_uint16()
}

///|
pub fn lean_uint64_to_uint32(a : UInt64) -> UInt32 {
  a.to_uint()
}

///|
pub fn lean_uint64_to_usize(a : UInt64) -> UInt64 {
  a
}

///|
pub fn lean_usize_to_uint8(a : UInt64) -> Byte {
  a.to_byte()
}

///|
pub fn lean_usize_to_uint16(a : UInt64) -> UInt16 {
  a.to_uint16()
}

///|
pub fn lean_usize_to_uint32(a : UInt64) -> UInt32 {
  a.to_uint()
}

///|
pub fn lean_usize_to_uint64(a : UInt64) -> UInt64 {
  a
}

///|
pub fn lean_bool_to_uint64(a : Byte) -> UInt64 {
  a.to_uint64()
}

///|
pub fn lean_system_platform_nbits(unit : Obj) -> Obj {
  ignore(unit)
  small[64]
}

///|
/// `mixHash`
pub fn lean_uint64_mix_hash(h : UInt64, k : UInt64) -> UInt64 {
  let m = 0xc6a4a7935bd1e995UL
  let k = k * m
  let k = k ^ (k >> 47)
  let k = k ^ m
  (h ^ k) * m
}

// Logarithms, and products and quotients of two words

///|
/// The position of the highest bit, 0 for 0.
pub fn lean_uint64_log2(a : UInt64) -> UInt64 {
  if a == 0UL {
    0UL
  } else {
    (63 - a.clz()).to_uint64()
  }
}

///|
pub fn lean_usize_log2(a : UInt64) -> UInt64 {
  lean_uint64_log2(a)
}

///|
pub fn lean_uint32_log2(a : UInt32) -> UInt32 {
  lean_uint64_log2(a.to_uint64()).to_uint()
}

///|
pub fn lean_uint16_log2(a : UInt16) -> UInt16 {
  lean_uint64_log2(a.to_uint64()).to_uint16()
}

///|
pub fn lean_uint8_log2(a : Byte) -> Byte {
  lean_uint64_log2(a.to_uint64()).to_byte()
}

///|
/// The high word of a product.
pub fn lean_uint64_mul_hi(a : UInt64, b : UInt64) -> UInt64 {
  let low = 0xffff_ffffUL
  let (a0, a1) = (a & low, a >> 32)
  let (b0, b1) = (b & low, b >> 32)
  let (p01, p10) = (a0 * b1, a1 * b0)
  let mid = ((a0 * b0) >> 32) + (p01 & low) + (p10 & low)
  a1 * b1 + (p01 >> 32) + (p10 >> 32) + (mid >> 32)
}

///|
/// The quotient and remainder of `hi * 2^64 + lo` by `d`, which is not 0. The quotient wraps.
fn div_wide(hi : UInt64, lo : UInt64, d : UInt64) -> (UInt64, UInt64) {
  let mut hi = hi % d
  let mut lo = lo
  for _ in 0..<64 {
    let top = hi >> 63
    hi = (hi << 1) | (lo >> 63)
    lo = lo << 1
    if top != 0UL || hi >= d {
      hi -= d
      lo = lo | 1UL
    }
  }
  (lo, hi)
}

///|
pub fn lean_uint64_div_wide(hi : UInt64, lo : UInt64, d : UInt64) -> UInt64 {
  if d == 0UL {
    0UL
  } else {
    div_wide(hi, lo, d).0
  }
}

///|
/// `a * b % m` without losing the high word; `a * b` if `m` is 0.
pub fn lean_uint64_mul_mod(a : UInt64, b : UInt64, m : UInt64) -> UInt64 {
  if m == 0UL {
    a * b
  } else {
    div_wide(lean_uint64_mul_hi(a, b), a * b, m).1
  }
}

///|
/// `mixHash32`
pub fn lean_uint32_mix_hash(h : UInt32, k : UInt32) -> UInt32 {
  let k = k * 0xcc9e2d51U
  let k = (k ^ (k >> 15)) * 0x1b873593U
  let h = h ^ k
  ((h << 13) | (h >> 19)) * 5U + 0xe6546b64U
}

///|
pub fn lean_bool_to_uint8(b : Byte) -> Byte {
  b
}

///|
pub fn lean_bool_to_uint16(b : Byte) -> UInt16 {
  b.to_uint16()
}

///|
pub fn lean_bool_to_uint32(b : Byte) -> UInt32 {
  b.to_uint()
}

///|
pub fn lean_bool_to_usize(b : Byte) -> UInt64 {
  b.to_uint64()
}
