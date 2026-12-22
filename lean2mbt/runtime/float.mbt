// `Float`. The operations up to the C library functions are exact or correctly rounded, so
// they give the bits that native Lean gives.

///|
let infinity : Double = 0x7ff0000000000000UL.reinterpret_as_double()

///|
let nan : Double = 0x7ff8000000000000UL.reinterpret_as_double()

///|
fn sign_bit(a : Double) -> Bool {
  a.reinterpret_as_uint64() >> 63 != 0UL
}

///|
/// The absolute value of `a` with the sign of `b`.
fn with_sign(a : Double, b : Double) -> Double {
  if sign_bit(a) == sign_bit(b) {
    a
  } else {
    -a
  }
}

///|
pub fn lean_float_add(a : Double, b : Double) -> Double {
  a + b
}

///|
pub fn lean_float_sub(a : Double, b : Double) -> Double {
  a - b
}

///|
pub fn lean_float_mul(a : Double, b : Double) -> Double {
  a * b
}

///|
pub fn lean_float_div(a : Double, b : Double) -> Double {
  a / b
}

///|
pub fn lean_float_negate(a : Double) -> Double {
  -a
}

///|
pub fn lean_float_beq(a : Double, b : Double) -> Byte {
  bool(a == b)
}

///|
pub fn lean_float_decLe(a : Double, b : Double) -> Byte {
  bool(a <= b)
}

///|
pub fn lean_float_decLt(a : Double, b : Double) -> Byte {
  bool(a < b)
}

///|
pub fn lean_float_isnan(a : Double) -> Byte {
  bool(a != a)
}

///|
pub fn lean_float_isinf(a : Double) -> Byte {
  bool(a == infinity || a == -infinity)
}

///|
fn finite(a : Double) -> Bool {
  a - a == 0.0
}

///|
pub fn lean_float_isfinite(a : Double) -> Byte {
  bool(finite(a))
}

///|
/// There is only one NaN, as in Lean.
pub fn lean_float_of_bits(a : UInt64) -> Double {
  let r = a.reinterpret_as_double()
  if r != r {
    nan
  } else {
    r
  }
}

///|
pub fn lean_float_to_bits(a : Double) -> UInt64 {
  if a != a {
    0x7ff8000000000000UL
  } else {
    a.reinterpret_as_uint64()
  }
}

///|
/// The smaller number, where -0 is smaller than 0; NaN if one is NaN.
pub fn lean_float_minimum(a : Double, b : Double) -> Double {
  if a != a || b != b {
    nan
  } else if a == b {
    if sign_bit(a) {
      a
    } else {
      b
    }
  } else if a < b {
    a
  } else {
    b
  }
}

///|
pub fn lean_float_maximum(a : Double, b : Double) -> Double {
  -lean_float_minimum(-a, -b)
}

///|
/// The same, but a NaN is ignored if the other one is a number.
pub fn lean_float_minimum_number(a : Double, b : Double) -> Double {
  if a != a {
    b
  } else if b != b {
    a
  } else {
    lean_float_minimum(a, b)
  }
}

///|
pub fn lean_float_maximum_number(a : Double, b : Double) -> Double {
  -lean_float_minimum_number(-a, -b)
}

// Conversions. Those to integers round toward zero and stop at the ends of the range; NaN
// becomes 0.

///|
/// `a` as an integer between `low` and `high`, which both fit in `Int32`.
fn to_range(a : Double, low : Int32, high : Int32) -> Int32 {
  if a != a {
    0
  } else if a <= low.to_double() {
    low
  } else if a >= high.to_double() {
    high
  } else {
    a.to_int()
  }
}

///|
pub fn lean_float_to_uint8(a : Double) -> Byte {
  to_range(a, 0, 255).to_byte()
}

///|
pub fn lean_float_to_uint16(a : Double) -> UInt16 {
  to_range(a, 0, 65535).to_uint16()
}

///|
pub fn lean_float_to_int8(a : Double) -> Byte {
  to_range(a, -128, 127).to_byte()
}

///|
pub fn lean_float_to_int16(a : Double) -> UInt16 {
  to_range(a, -32768, 32767).to_uint16()
}

///|
pub fn lean_float_to_int32(a : Double) -> UInt32 {
  to_range(a, -0x80000000, 0x7fffffff).reinterpret_as_uint()
}

///|
/// `a` below `2 ^ bits`, or -1 if it is larger; for `bits` up to 64.
fn to_natural(a : Double, limit : Double, largest : UInt64) -> UInt64 {
  if !(a >= 1.0) {
    return 0UL
  }
  if a >= limit {
    return largest
  }
  let bits = a.reinterpret_as_uint64()
  let e = (bits >> 52).to_int() - 1075
  let m = (bits & 0xf_ffff_ffff_ffffUL) | 0x10_0000_0000_0000UL
  if e >= 0 {
    m << e
  } else {
    m >> -e
  }
}

///|
pub fn lean_float_to_uint32(a : Double) -> UInt32 {
  to_natural(a, 4294967296.0, 0xffff_ffffUL).to_uint()
}

///|
pub fn lean_float_to_uint64(a : Double) -> UInt64 {
  to_natural(a, 18446744073709551616.0, 0xffff_ffff_ffff_ffffUL)
}

///|
pub fn lean_float_to_usize(a : Double) -> UInt64 {
  lean_float_to_uint64(a)
}

///|
pub fn lean_float_to_int64(a : Double) -> UInt64 {
  if a < 0.0 {
    0UL - to_natural(-a, 9223372036854775808.0, 0x8000_0000_0000_0000UL)
  } else {
    to_natural(a, 9223372036854775808.0, 0x7fff_ffff_ffff_ffffUL)
  }
}

///|
pub fn lean_float_to_isize(a : Double) -> UInt64 {
  lean_float_to_int64(a)
}

///|
pub fn lean_uint8_to_float(a : Byte) -> Double {
  a.to_int().to_double()
}

///|
pub fn lean_uint16_to_float(a : UInt16) -> Double {
  a.to_int().to_double()
}

///|
pub fn lean_uint32_to_float(a : UInt32) -> Double {
  a.to_int64().to_double()
}

///|
/// Correctly rounded: if the number needs more than 53 bits, the lowest two of 64 are enough
/// to round once.
pub fn lean_uint64_to_float(a : UInt64) -> Double {
  if a >> 63 == 0UL {
    a.reinterpret_as_int64().to_double()
  } else {
    ((a >> 1) | (a & 1UL)).reinterpret_as_int64().to_double() * 2.0
  }
}

///|
pub fn lean_usize_to_float(a : UInt64) -> Double {
  lean_uint64_to_float(a)
}

///|
pub fn lean_int8_to_float(a : Byte) -> Double {
  signed8(a).to_double()
}

///|
pub fn lean_int16_to_float(a : UInt16) -> Double {
  signed16(a).to_double()
}

///|
pub fn lean_int32_to_float(a : UInt32) -> Double {
  signed32(a).to_double()
}

///|
pub fn lean_int64_to_float(a : UInt64) -> Double {
  signed64(a).to_double()
}

///|
pub fn lean_isize_to_float(a : UInt64) -> Double {
  lean_int64_to_float(a)
}

// Mantissa and exponent

///|
/// `2 ^ n` for the exponent of a normal number.
fn power_of_two(n : Int32) -> Double {
  ((n + 1023).to_uint64() << 52).reinterpret_as_double()
}

///|
/// `a * 2 ^ n`, rounded once.
fn scale(a : Double, n : Int32) -> Double {
  let mut a = a
  let mut n = n
  for _ in 0..<2 {
    if n > 1023 {
      a = a * power_of_two(1023)
      n -= 1023
    } else if n < -1022 {
      // Leaves 53 bits of room, so that only the last step can round.
      a = a * power_of_two(-969)
      n += 969
    }
  }
  a * power_of_two(if n > 1023 { 1023 } else if n < -1022 { -1022 } else { n })
}

///|
/// borrowed `n`
pub fn lean_float_scaleb(a : Double, n : Obj) -> Double {
  match n {
    Scalar(k) if fits32(k) => scale(a, k.to_int())
    _ =>
      // These are the answers of native Lean, also for NaN and -0.
      if a == 0.0 || lean_int_dec_lt(n, small[0]) == b'\x01' {
        0.0
      } else {
        a * infinity
      }
  }
}

///|
/// The mantissa, an integer below `2 ^ 53`, and the exponent of a finite number without its sign.
fn decompose(a : Double) -> (UInt64, Int32) {
  let bits = a.reinterpret_as_uint64()
  let m = bits & 0xf_ffff_ffff_ffffUL
  let e = ((bits >> 52) & 0x7ffUL).to_int()
  if e == 0 {
    (m, -1074)
  } else {
    (m | 0x10_0000_0000_0000UL, e - 1075)
  }
}

///|
/// `Float.frExp`: a number in [1/2, 1) and an exponent
pub fn lean_float_frexp(a : Double) -> Obj {
  if a == 0.0 || !finite(a) {
    return ctor(0, [F64(a), small[0]], 0)
  }
  let (m, e) = decompose(a)
  let width = 64 - m.clz()
  let f = scale(m.reinterpret_as_int64().to_double(), -width)
  ctor(0, [F64(with_sign(f, a)), box_int(e + width)], 0)
}

///|
fn box_int(n : Int32) -> Obj {
  scalar(n.to_int64())
}

///|
/// `n * 2 ^ e` for a positive `n`, rounded to the nearest number, to an even one if there are two.
fn round_big(n : BigInt, e : Int32) -> Double {
  let top = bit_length(n).to_int() - 1 + e
  let last = if top < -1022 { -1074 } else { top - 52 }
  let shift = last - e
  let m = if shift <= 0 { n << -shift } else { round_shift(n, shift) }
  scale(m.to_int64().to_double(), last)
}

///|
/// `n / 2 ^ shift`, rounded to the nearest integer, to an even one if there are two.
fn round_shift(n : BigInt, shift : Int32) -> BigInt {
  let q = n >> shift
  let twice = (n - (q << shift)) << 1
  let one = 1N << shift
  if twice > one || (twice == one && !(q & 1N).is_zero()) {
    q + 1N
  } else {
    q
  }
}

///|
/// Six digits after the point, like `printf("%f")`, rounded from the exact value.
pub fn lean_float_to_string(a : Double) -> Obj {
  if a != a {
    return mk_string("NaN")
  }
  let sign = if sign_bit(a) { "-" } else { "" }
  if !finite(a) {
    return mk_string(sign + "inf")
  }
  let (m, e) = decompose(a)
  let n = BigInt::from_uint64(m) * 1000000N
  let n = if e >= 0 { n << e } else { round_shift(n, -e) }
  let digits = n.to_string()
  let digits = if digits.length() < 7 {
    "0".repeat(7 - digits.length()) + digits
  } else {
    digits
  }
  let k = digits.length() - 6
  let sb = StringBuilder()
  sb.write_string(sign)
  for i, c in digits {
    if i == k {
      sb.write_char('.')
    }
    sb.write_char(c)
  }
  mk_string(sb.to_string())
}

// Functions of the C library. The names of the externs have no prefix there. The first group
// is exact or correctly rounded.

///|
pub fn c_fabs(a : Double) -> Double {
  (a.reinterpret_as_uint64() & 0x7fff_ffff_ffff_ffffUL).reinterpret_as_double()
}

///|
pub fn c_sqrt(a : Double) -> Double {
  a.sqrt()
}

///|
/// Numbers from `2 ^ 52` have no fraction. The result keeps the sign, also of zero.
pub fn c_trunc(a : Double) -> Double {
  if c_fabs(a) < 4503599627370496.0 {
    with_sign(a.to_int64().to_double(), a)
  } else {
    a
  }
}

///|
pub fn c_floor(a : Double) -> Double {
  let t = c_trunc(a)
  if t > a {
    t - 1.0
  } else {
    t
  }
}

///|
pub fn c_ceil(a : Double) -> Double {
  -c_floor(-a)
}

///|
/// Halves are rounded away from zero.
pub fn c_round(a : Double) -> Double {
  let t = c_trunc(a)
  if c_fabs(a - t) >= 0.5 {
    t + with_sign(1.0, a)
  } else {
    t
  }
}

///|
/// The remainder of a division that rounds toward zero, with the sign of `a`.
pub fn c_fmod(a : Double, b : Double) -> Double {
  if !finite(a) || b != b || b == 0.0 {
    return nan
  }
  if c_fabs(a) < c_fabs(b) || !finite(b) {
    return a
  }
  // `a` is not smaller, so its exponent is not either: both are multiples of `2 ^ e`, and this
  // is long division of integers.
  let (m, e) = decompose(b)
  let (n, k) = decompose(a)
  let mut n = n
  for _ in e..<k {
    n = (n % m) << 1
  }
  with_sign(scale((n % m).reinterpret_as_int64().to_double(), e), a)
}

///|
/// The remainder of a division that rounds to the nearest integer.
pub fn c_remainder(a : Double, b : Double) -> Double {
  if !finite(a) || b != b || b == 0.0 {
    return nan
  }
  let d = c_fabs(b)
  // Doubling must not overflow, and halving must be exact.
  let mut r = if d <= power_of_two(1022) {
    c_fabs(c_fmod(a, d + d))
  } else {
    c_fabs(a)
  }
  if d < power_of_two(-1021) {
    if r + r > d {
      r -= d
      if r + r >= d {
        r -= d
      }
    }
  } else if r > d * 0.5 {
    r -= d
    if r >= d * 0.5 {
      r -= d
    }
  }
  if sign_bit(a) {
    -r
  } else {
    r
  }
}

///|
/// The next number after `a` in the direction of `b`.
pub fn c_nextafter(a : Double, b : Double) -> Double {
  if a != a || b != b {
    return nan
  }
  if a == b {
    return b
  }
  if a == 0.0 {
    return with_sign(1UL.reinterpret_as_double(), b)
  }
  let bits = a.reinterpret_as_uint64()
  (if (a < b) == (a > 0.0) { bits + 1UL } else { bits - 1UL }).reinterpret_as_double()
}

///|
/// `a * b + c`, rounded once.
pub fn c_fma(a : Double, b : Double, c : Double) -> Double {
  let p = a * b
  if !finite(a) || !finite(b) || a == 0.0 || b == 0.0 {
    return p + c
  }
  // Here `p` may have overflowed although the product is finite.
  if !finite(c) {
    return c
  }
  let (m, e) = decompose(a)
  let (n, k) = decompose(b)
  let (l, j) = decompose(c)
  let product = BigInt::from_uint64(m) * BigInt::from_uint64(n)
  let e = e + k
  let low = if e < j { e } else { j }
  let x = product << (e - low)
  let y = BigInt::from_uint64(l) << (j - low)
  let x = if sign_bit(a) != sign_bit(b) { -x } else { x }
  let sum = if sign_bit(c) { x - y } else { x + y }
  if sum.is_zero() {
    // `c` can be a zero only if the product is not.
    0.0
  } else if sum < 0N {
    -round_big(-sum, low)
  } else {
    round_big(sum, low)
  }
}

// The others may differ from native Lean in the last digits, as C libraries do from each other.

///|
pub fn c_sin(a : Double) -> Double {
  @math.sin(a)
}

///|
pub fn c_cos(a : Double) -> Double {
  @math.cos(a)
}

///|
pub fn c_tan(a : Double) -> Double {
  @math.tan(a)
}

///|
pub fn c_asin(a : Double) -> Double {
  @math.asin(a)
}

///|
pub fn c_acos(a : Double) -> Double {
  @math.acos(a)
}

///|
pub fn c_atan(a : Double) -> Double {
  @math.atan(a)
}

///|
pub fn c_atan2(a : Double, b : Double) -> Double {
  @math.atan2(a, b)
}

///|
pub fn c_sinh(a : Double) -> Double {
  @math.sinh(a)
}

///|
pub fn c_cosh(a : Double) -> Double {
  @math.cosh(a)
}

///|
pub fn c_tanh(a : Double) -> Double {
  @math.tanh(a)
}

///|
pub fn c_asinh(a : Double) -> Double {
  @math.asinh(a)
}

///|
pub fn c_acosh(a : Double) -> Double {
  @math.acosh(a)
}

///|
pub fn c_atanh(a : Double) -> Double {
  @math.atanh(a)
}

///|
pub fn c_exp(a : Double) -> Double {
  @math.exp(a)
}

///|
pub fn c_expm1(a : Double) -> Double {
  @math.expm1(a)
}

///|
pub fn c_log(a : Double) -> Double {
  @math.ln(a)
}

///|
pub fn c_log1p(a : Double) -> Double {
  @math.ln_1p(a)
}

///|
pub fn c_log2(a : Double) -> Double {
  @math.log2(a)
}

///|
pub fn c_log10(a : Double) -> Double {
  @math.log10(a)
}

///|
pub fn c_pow(a : Double, b : Double) -> Double {
  @math.pow(a, b)
}

///|
pub fn c_cbrt(a : Double) -> Double {
  @math.cbrt(a)
}

///|
pub fn c_hypot(a : Double, b : Double) -> Double {
  @math.hypot(a, b)
}

// A `FloatArray` is represented like an `Array Float`.

///|
/// owned
pub fn lean_float_array_mk(a : Obj) -> Obj {
  a
}

///|
/// owned
pub fn lean_float_array_data(a : Obj) -> Obj {
  a
}

///|
/// borrowed
pub fn lean_float_array_size(a : Obj) -> Obj {
  lean_array_get_size(a)
}

///|
/// borrowed; `i` is in bounds
pub fn lean_float_array_fget(a : Obj, i : Obj) -> Double {
  unbox_f64(lean_array_fget_borrowed(a, i))
}

///|
/// borrowed; `i` is in bounds
pub fn lean_float_array_uget(a : Obj, i : UInt64) -> Double {
  unbox_f64(lean_array_uget_borrowed(a, i))
}

///|
/// borrowed; out of bounds, 0
pub fn lean_float_array_get(a : Obj, i : Obj) -> Double {
  unbox_f64(lean_array_get_borrowed(F64(0.0), a, i))
}

///|
/// owned `a`, borrowed `i`, which is in bounds
pub fn lean_float_array_fset(a : Obj, i : Obj, v : Double) -> Obj {
  lean_array_fset(a, i, F64(v))
}

///|
/// owned `a`; `i` is in bounds
pub fn lean_float_array_uset(a : Obj, i : UInt64, v : Double) -> Obj {
  lean_array_uset(a, i, F64(v))
}

///|
/// owned `a`, borrowed `i`; out of bounds, `a` is unchanged
pub fn lean_float_array_set(a : Obj, i : Obj, v : Double) -> Obj {
  lean_array_set(a, i, F64(v))
}

///|
/// owned
pub fn lean_float_array_push(a : Obj, v : Double) -> Obj {
  lean_array_push(a, F64(v))
}

///|
/// borrowed capacity
pub fn lean_mk_empty_float_array(capacity : Obj) -> Obj {
  lean_mk_empty_array_with_capacity(capacity)
}
