// Signed fixed-width integers. A value is passed as the unsigned integer with the same bits,
// so whatever does not depend on the sign is the unsigned operation. Division rounds toward
// zero, `n / 0 = 0`, `n % 0 = n`, and shift amounts are taken modulo the width.

///|
fn signed8(a : Byte) -> Int32 {
  a.to_int() << 24 >> 24
}

///|
fn signed16(a : UInt16) -> Int32 {
  a.to_int() << 16 >> 16
}

///|
fn signed32(a : UInt32) -> Int32 {
  a.reinterpret_as_int()
}

///|
fn signed64(a : UInt64) -> Int64 {
  a.reinterpret_as_int64()
}

///|
/// The low 64 bits of an integer in two's complement.
fn low_bits(a : Obj) -> UInt64 {
  match a {
    Scalar(n) => n.reinterpret_as_uint64()
    _ => (to_big(a) & 0xffff_ffff_ffff_ffffN).to_uint64()
  }
}

// Int8

///|
pub fn lean_int8_add(a : Byte, b : Byte) -> Byte {
  lean_uint8_add(a, b)
}

///|
pub fn lean_int8_sub(a : Byte, b : Byte) -> Byte {
  lean_uint8_sub(a, b)
}

///|
pub fn lean_int8_mul(a : Byte, b : Byte) -> Byte {
  lean_uint8_mul(a, b)
}

///|
pub fn lean_int8_land(a : Byte, b : Byte) -> Byte {
  lean_uint8_land(a, b)
}

///|
pub fn lean_int8_lor(a : Byte, b : Byte) -> Byte {
  lean_uint8_lor(a, b)
}

///|
pub fn lean_int8_xor(a : Byte, b : Byte) -> Byte {
  lean_uint8_xor(a, b)
}

///|
pub fn lean_int8_shift_left(a : Byte, b : Byte) -> Byte {
  lean_uint8_shift_left(a, b)
}

///|
pub fn lean_int8_neg(a : Byte) -> Byte {
  lean_uint8_neg(a)
}

///|
pub fn lean_int8_complement(a : Byte) -> Byte {
  lean_uint8_complement(a)
}

///|
pub fn lean_int8_dec_eq(a : Byte, b : Byte) -> Byte {
  bool(a == b)
}

///|
pub fn lean_int8_dec_lt(a : Byte, b : Byte) -> Byte {
  bool(signed8(a) < signed8(b))
}

///|
pub fn lean_int8_dec_le(a : Byte, b : Byte) -> Byte {
  bool(signed8(a) <= signed8(b))
}

///|
/// The smallest number is its own absolute value.
pub fn lean_int8_abs(a : Byte) -> Byte {
  if signed8(a) < 0 {
    lean_uint8_neg(a)
  } else {
    a
  }
}

///|
/// Dividing the smallest number by -1 wraps, where the machine instruction would trap.
pub fn lean_int8_div(a : Byte, b : Byte) -> Byte {
  let d = signed8(b)
  if d == 0 {
    b
  } else if d == -1 {
    lean_uint8_neg(a)
  } else {
    (signed8(a) / d).to_byte()
  }
}

///|
pub fn lean_int8_mod(a : Byte, b : Byte) -> Byte {
  let d = signed8(b)
  if d == 0 {
    a
  } else if d == -1 {
    b'\x00'
  } else {
    (signed8(a) % d).to_byte()
  }
}

///|
pub fn lean_int8_shift_right(a : Byte, b : Byte) -> Byte {
  (signed8(a) >> (b.to_int() & 7)).to_byte()
}

///|
/// borrowed
pub fn lean_int8_of_int(a : Obj) -> Byte {
  low_bits(a).to_byte()
}

///|
/// borrowed
pub fn lean_int8_of_nat(a : Obj) -> Byte {
  low_bits(a).to_byte()
}

///|
pub fn lean_int8_to_int(a : Byte) -> Obj {
  scalar(signed8(a).to_int64())
}

///|
pub fn lean_int8_to_int16(a : Byte) -> UInt16 {
  signed8(a).to_uint16()
}

///|
pub fn lean_int8_to_int32(a : Byte) -> UInt32 {
  signed8(a).reinterpret_as_uint()
}

///|
pub fn lean_int8_to_int64(a : Byte) -> UInt64 {
  signed8(a).to_int64().reinterpret_as_uint64()
}

///|
pub fn lean_int8_to_isize(a : Byte) -> UInt64 {
  signed8(a).to_int64().reinterpret_as_uint64()
}

///|
pub fn lean_bool_to_int8(b : Byte) -> Byte {
  lean_bool_to_uint8(b)
}

// Int16

///|
pub fn lean_int16_add(a : UInt16, b : UInt16) -> UInt16 {
  lean_uint16_add(a, b)
}

///|
pub fn lean_int16_sub(a : UInt16, b : UInt16) -> UInt16 {
  lean_uint16_sub(a, b)
}

///|
pub fn lean_int16_mul(a : UInt16, b : UInt16) -> UInt16 {
  lean_uint16_mul(a, b)
}

///|
pub fn lean_int16_land(a : UInt16, b : UInt16) -> UInt16 {
  lean_uint16_land(a, b)
}

///|
pub fn lean_int16_lor(a : UInt16, b : UInt16) -> UInt16 {
  lean_uint16_lor(a, b)
}

///|
pub fn lean_int16_xor(a : UInt16, b : UInt16) -> UInt16 {
  lean_uint16_xor(a, b)
}

///|
pub fn lean_int16_shift_left(a : UInt16, b : UInt16) -> UInt16 {
  lean_uint16_shift_left(a, b)
}

///|
pub fn lean_int16_neg(a : UInt16) -> UInt16 {
  lean_uint16_neg(a)
}

///|
pub fn lean_int16_complement(a : UInt16) -> UInt16 {
  lean_uint16_complement(a)
}

///|
pub fn lean_int16_dec_eq(a : UInt16, b : UInt16) -> Byte {
  bool(a == b)
}

///|
pub fn lean_int16_dec_lt(a : UInt16, b : UInt16) -> Byte {
  bool(signed16(a) < signed16(b))
}

///|
pub fn lean_int16_dec_le(a : UInt16, b : UInt16) -> Byte {
  bool(signed16(a) <= signed16(b))
}

///|
/// The smallest number is its own absolute value.
pub fn lean_int16_abs(a : UInt16) -> UInt16 {
  if signed16(a) < 0 {
    lean_uint16_neg(a)
  } else {
    a
  }
}

///|
/// Dividing the smallest number by -1 wraps, where the machine instruction would trap.
pub fn lean_int16_div(a : UInt16, b : UInt16) -> UInt16 {
  let d = signed16(b)
  if d == 0 {
    b
  } else if d == -1 {
    lean_uint16_neg(a)
  } else {
    (signed16(a) / d).to_uint16()
  }
}

///|
pub fn lean_int16_mod(a : UInt16, b : UInt16) -> UInt16 {
  let d = signed16(b)
  if d == 0 {
    a
  } else if d == -1 {
    0
  } else {
    (signed16(a) % d).to_uint16()
  }
}

///|
pub fn lean_int16_shift_right(a : UInt16, b : UInt16) -> UInt16 {
  (signed16(a) >> (b.to_int() & 15)).to_uint16()
}

///|
/// borrowed
pub fn lean_int16_of_int(a : Obj) -> UInt16 {
  low_bits(a).to_uint16()
}

///|
/// borrowed
pub fn lean_int16_of_nat(a : Obj) -> UInt16 {
  low_bits(a).to_uint16()
}

///|
pub fn lean_int16_to_int(a : UInt16) -> Obj {
  scalar(signed16(a).to_int64())
}

///|
pub fn lean_int16_to_int8(a : UInt16) -> Byte {
  signed16(a).to_byte()
}

///|
pub fn lean_int16_to_int32(a : UInt16) -> UInt32 {
  signed16(a).reinterpret_as_uint()
}

///|
pub fn lean_int16_to_int64(a : UInt16) -> UInt64 {
  signed16(a).to_int64().reinterpret_as_uint64()
}

///|
pub fn lean_int16_to_isize(a : UInt16) -> UInt64 {
  signed16(a).to_int64().reinterpret_as_uint64()
}

///|
pub fn lean_bool_to_int16(b : Byte) -> UInt16 {
  lean_bool_to_uint16(b)
}

// Int32

///|
pub fn lean_int32_add(a : UInt32, b : UInt32) -> UInt32 {
  lean_uint32_add(a, b)
}

///|
pub fn lean_int32_sub(a : UInt32, b : UInt32) -> UInt32 {
  lean_uint32_sub(a, b)
}

///|
pub fn lean_int32_mul(a : UInt32, b : UInt32) -> UInt32 {
  lean_uint32_mul(a, b)
}

///|
pub fn lean_int32_land(a : UInt32, b : UInt32) -> UInt32 {
  lean_uint32_land(a, b)
}

///|
pub fn lean_int32_lor(a : UInt32, b : UInt32) -> UInt32 {
  lean_uint32_lor(a, b)
}

///|
pub fn lean_int32_xor(a : UInt32, b : UInt32) -> UInt32 {
  lean_uint32_xor(a, b)
}

///|
pub fn lean_int32_shift_left(a : UInt32, b : UInt32) -> UInt32 {
  lean_uint32_shift_left(a, b)
}

///|
pub fn lean_int32_neg(a : UInt32) -> UInt32 {
  lean_uint32_neg(a)
}

///|
pub fn lean_int32_complement(a : UInt32) -> UInt32 {
  lean_uint32_complement(a)
}

///|
pub fn lean_int32_dec_eq(a : UInt32, b : UInt32) -> Byte {
  bool(a == b)
}

///|
pub fn lean_int32_dec_lt(a : UInt32, b : UInt32) -> Byte {
  bool(signed32(a) < signed32(b))
}

///|
pub fn lean_int32_dec_le(a : UInt32, b : UInt32) -> Byte {
  bool(signed32(a) <= signed32(b))
}

///|
/// The smallest number is its own absolute value.
pub fn lean_int32_abs(a : UInt32) -> UInt32 {
  if signed32(a) < 0 {
    lean_uint32_neg(a)
  } else {
    a
  }
}

///|
/// Dividing the smallest number by -1 wraps, where the machine instruction would trap.
pub fn lean_int32_div(a : UInt32, b : UInt32) -> UInt32 {
  let d = signed32(b)
  if d == 0 {
    b
  } else if d == -1 {
    lean_uint32_neg(a)
  } else {
    (signed32(a) / d).reinterpret_as_uint()
  }
}

///|
pub fn lean_int32_mod(a : UInt32, b : UInt32) -> UInt32 {
  let d = signed32(b)
  if d == 0 {
    a
  } else if d == -1 {
    0U
  } else {
    (signed32(a) % d).reinterpret_as_uint()
  }
}

///|
pub fn lean_int32_shift_right(a : UInt32, b : UInt32) -> UInt32 {
  (signed32(a) >> (b & 31U).reinterpret_as_int()).reinterpret_as_uint()
}

///|
/// borrowed
pub fn lean_int32_of_int(a : Obj) -> UInt32 {
  low_bits(a).to_uint()
}

///|
/// borrowed
pub fn lean_int32_of_nat(a : Obj) -> UInt32 {
  low_bits(a).to_uint()
}

///|
pub fn lean_int32_to_int(a : UInt32) -> Obj {
  scalar(signed32(a).to_int64())
}

///|
pub fn lean_int32_to_int8(a : UInt32) -> Byte {
  signed32(a).to_byte()
}

///|
pub fn lean_int32_to_int16(a : UInt32) -> UInt16 {
  signed32(a).to_uint16()
}

///|
pub fn lean_int32_to_int64(a : UInt32) -> UInt64 {
  signed32(a).to_int64().reinterpret_as_uint64()
}

///|
pub fn lean_int32_to_isize(a : UInt32) -> UInt64 {
  signed32(a).to_int64().reinterpret_as_uint64()
}

///|
pub fn lean_bool_to_int32(b : Byte) -> UInt32 {
  lean_bool_to_uint32(b)
}

// Int64

///|
pub fn lean_int64_add(a : UInt64, b : UInt64) -> UInt64 {
  lean_uint64_add(a, b)
}

///|
pub fn lean_int64_sub(a : UInt64, b : UInt64) -> UInt64 {
  lean_uint64_sub(a, b)
}

///|
pub fn lean_int64_mul(a : UInt64, b : UInt64) -> UInt64 {
  lean_uint64_mul(a, b)
}

///|
pub fn lean_int64_land(a : UInt64, b : UInt64) -> UInt64 {
  lean_uint64_land(a, b)
}

///|
pub fn lean_int64_lor(a : UInt64, b : UInt64) -> UInt64 {
  lean_uint64_lor(a, b)
}

///|
pub fn lean_int64_xor(a : UInt64, b : UInt64) -> UInt64 {
  lean_uint64_xor(a, b)
}

///|
pub fn lean_int64_shift_left(a : UInt64, b : UInt64) -> UInt64 {
  lean_uint64_shift_left(a, b)
}

///|
pub fn lean_int64_neg(a : UInt64) -> UInt64 {
  lean_uint64_neg(a)
}

///|
pub fn lean_int64_complement(a : UInt64) -> UInt64 {
  lean_uint64_complement(a)
}

///|
pub fn lean_int64_dec_eq(a : UInt64, b : UInt64) -> Byte {
  bool(a == b)
}

///|
pub fn lean_int64_dec_lt(a : UInt64, b : UInt64) -> Byte {
  bool(signed64(a) < signed64(b))
}

///|
pub fn lean_int64_dec_le(a : UInt64, b : UInt64) -> Byte {
  bool(signed64(a) <= signed64(b))
}

///|
/// The smallest number is its own absolute value.
pub fn lean_int64_abs(a : UInt64) -> UInt64 {
  if signed64(a) < 0 {
    lean_uint64_neg(a)
  } else {
    a
  }
}

///|
/// Dividing the smallest number by -1 wraps, where the machine instruction would trap.
pub fn lean_int64_div(a : UInt64, b : UInt64) -> UInt64 {
  let d = signed64(b)
  if d == 0L {
    b
  } else if d == -1L {
    lean_uint64_neg(a)
  } else {
    (signed64(a) / d).reinterpret_as_uint64()
  }
}

///|
pub fn lean_int64_mod(a : UInt64, b : UInt64) -> UInt64 {
  let d = signed64(b)
  if d == 0L {
    a
  } else if d == -1L {
    0L.reinterpret_as_uint64()
  } else {
    (signed64(a) % d).reinterpret_as_uint64()
  }
}

///|
pub fn lean_int64_shift_right(a : UInt64, b : UInt64) -> UInt64 {
  (signed64(a) >> (b & 63UL).to_int()).reinterpret_as_uint64()
}

///|
/// borrowed
pub fn lean_int64_of_int(a : Obj) -> UInt64 {
  low_bits(a)
}

///|
/// borrowed
pub fn lean_int64_of_nat(a : Obj) -> UInt64 {
  low_bits(a)
}

///|
pub fn lean_int64_to_int_sint(a : UInt64) -> Obj {
  scalar(signed64(a))
}

///|
pub fn lean_int64_to_int8(a : UInt64) -> Byte {
  signed64(a).to_byte()
}

///|
pub fn lean_int64_to_int16(a : UInt64) -> UInt16 {
  signed64(a).to_uint16()
}

///|
pub fn lean_int64_to_int32(a : UInt64) -> UInt32 {
  signed64(a).to_int().reinterpret_as_uint()
}

///|
pub fn lean_int64_to_isize(a : UInt64) -> UInt64 {
  a
}

///|
pub fn lean_bool_to_int64(b : Byte) -> UInt64 {
  lean_bool_to_uint64(b)
}

// ISize

///|
pub fn lean_isize_add(a : UInt64, b : UInt64) -> UInt64 {
  lean_usize_add(a, b)
}

///|
pub fn lean_isize_sub(a : UInt64, b : UInt64) -> UInt64 {
  lean_usize_sub(a, b)
}

///|
pub fn lean_isize_mul(a : UInt64, b : UInt64) -> UInt64 {
  lean_usize_mul(a, b)
}

///|
pub fn lean_isize_land(a : UInt64, b : UInt64) -> UInt64 {
  lean_usize_land(a, b)
}

///|
pub fn lean_isize_lor(a : UInt64, b : UInt64) -> UInt64 {
  lean_usize_lor(a, b)
}

///|
pub fn lean_isize_xor(a : UInt64, b : UInt64) -> UInt64 {
  lean_usize_xor(a, b)
}

///|
pub fn lean_isize_shift_left(a : UInt64, b : UInt64) -> UInt64 {
  lean_usize_shift_left(a, b)
}

///|
pub fn lean_isize_neg(a : UInt64) -> UInt64 {
  lean_usize_neg(a)
}

///|
pub fn lean_isize_complement(a : UInt64) -> UInt64 {
  lean_usize_complement(a)
}

///|
pub fn lean_isize_dec_eq(a : UInt64, b : UInt64) -> Byte {
  bool(a == b)
}

///|
pub fn lean_isize_dec_lt(a : UInt64, b : UInt64) -> Byte {
  bool(signed64(a) < signed64(b))
}

///|
pub fn lean_isize_dec_le(a : UInt64, b : UInt64) -> Byte {
  bool(signed64(a) <= signed64(b))
}

///|
/// The smallest number is its own absolute value.
pub fn lean_isize_abs(a : UInt64) -> UInt64 {
  if signed64(a) < 0 {
    lean_usize_neg(a)
  } else {
    a
  }
}

///|
/// Dividing the smallest number by -1 wraps, where the machine instruction would trap.
pub fn lean_isize_div(a : UInt64, b : UInt64) -> UInt64 {
  let d = signed64(b)
  if d == 0L {
    b
  } else if d == -1L {
    lean_usize_neg(a)
  } else {
    (signed64(a) / d).reinterpret_as_uint64()
  }
}

///|
pub fn lean_isize_mod(a : UInt64, b : UInt64) -> UInt64 {
  let d = signed64(b)
  if d == 0L {
    a
  } else if d == -1L {
    0L.reinterpret_as_uint64()
  } else {
    (signed64(a) % d).reinterpret_as_uint64()
  }
}

///|
pub fn lean_isize_shift_right(a : UInt64, b : UInt64) -> UInt64 {
  (signed64(a) >> (b & 63UL).to_int()).reinterpret_as_uint64()
}

///|
/// borrowed
pub fn lean_isize_of_int(a : Obj) -> UInt64 {
  low_bits(a)
}

///|
/// borrowed
pub fn lean_isize_of_nat(a : Obj) -> UInt64 {
  low_bits(a)
}

///|
pub fn lean_isize_to_int(a : UInt64) -> Obj {
  scalar(signed64(a))
}

///|
pub fn lean_isize_to_int8(a : UInt64) -> Byte {
  signed64(a).to_byte()
}

///|
pub fn lean_isize_to_int16(a : UInt64) -> UInt16 {
  signed64(a).to_uint16()
}

///|
pub fn lean_isize_to_int32(a : UInt64) -> UInt32 {
  signed64(a).to_int().reinterpret_as_uint()
}

///|
pub fn lean_isize_to_int64(a : UInt64) -> UInt64 {
  a
}

///|
pub fn lean_bool_to_isize(b : Byte) -> UInt64 {
  lean_bool_to_usize(b)
}
