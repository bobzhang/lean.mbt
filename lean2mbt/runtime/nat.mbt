// `Nat` and `Int`. Both are `Scalar` when they fit in `Int64` and `Big` otherwise, so
// two equal numbers always have the same representation. All arguments are borrowed.

///|
let int64_min : BigInt = BigInt::from_int64(-0x8000000000000000L)

///|
let int64_max : BigInt = BigInt::from_int64(0x7fffffffffffffffL)

///|
/// The normalised object of an integer.
pub fn norm(n : BigInt) -> Obj {
  if n >= int64_min && n <= int64_max {
    scalar(n.to_int64())
  } else {
    Big(n)
  }
}

///|
/// The integer of an object.
pub fn to_big(o : Obj) -> BigInt {
  match o {
    Scalar(n) => BigInt::from_int64(n)
    Big(n) => n
    _ => {
      bad("a number")
      0N
    }
  }
}

///|
/// A `Nat` literal that does not fit in `Int64`.
pub fn big_lit(s : String) -> Obj {
  decimal(s.iter().map(c => c.to_int().to_byte()).collect())
}

///|
fn add(a : Obj, b : Obj) -> Obj {
  if a is Scalar(x) && b is Scalar(y) {
    let r = x + y
    // Overflow happens only if both operands have the sign that the result has not.
    if ((x ^ r) & (y ^ r)) >= 0L {
      return scalar(r)
    }
  }
  norm(to_big(a) + to_big(b))
}

///|
fn sub(a : Obj, b : Obj) -> Obj {
  if a is Scalar(x) && b is Scalar(y) {
    let r = x - y
    if ((x ^ y) & (x ^ r)) >= 0L {
      return scalar(r)
    }
  }
  norm(to_big(a) - to_big(b))
}

///|
fn fits32(n : Int64) -> Bool {
  n >= -0x80000000L && n <= 0x7fffffffL
}

///|
fn mul(a : Obj, b : Obj) -> Obj {
  if a is Scalar(x) && b is Scalar(y) && fits32(x) && fits32(y) {
    return scalar(x * y)
  }
  norm(to_big(a) * to_big(b))
}

///|
fn is_zero(a : Obj) -> Bool {
  a is Scalar(0L)
}

///|
fn compare(a : Obj, b : Obj) -> Int32 {
  match (a, b) {
    (Scalar(x), Scalar(y)) => x.compare(y)
    _ => to_big(a).compare(to_big(b))
  }
}

///|
fn equal(a : Obj, b : Obj) -> Bool {
  match (a, b) {
    (Scalar(x), Scalar(y)) => x == y
    (Big(x), Big(y)) => x == y
    _ => false
  }
}

///|
pub fn bool(b : Bool) -> Byte {
  if b {
    b'\x01'
  } else {
    b'\x00'
  }
}

///|
pub fn lean_nat_succ(a : Obj) -> Obj {
  add(a, small[1])
}

///|
pub fn lean_nat_pred(a : Obj) -> Obj {
  lean_nat_sub(a, small[1])
}

///|
pub fn lean_nat_add(a : Obj, b : Obj) -> Obj {
  add(a, b)
}

///|
pub fn lean_nat_sub(a : Obj, b : Obj) -> Obj {
  if a is Scalar(x) && b is Scalar(y) {
    return if x <= y { small[0] } else { scalar(x - y) }
  }
  if compare(a, b) <= 0 {
    small[0]
  } else {
    sub(a, b)
  }
}

///|
pub fn lean_nat_mul(a : Obj, b : Obj) -> Obj {
  mul(a, b)
}

///|
/// `n / 0 = 0`
pub fn lean_nat_div(a : Obj, b : Obj) -> Obj {
  if is_zero(b) {
    return b
  }
  match (a, b) {
    (Scalar(x), Scalar(y)) => scalar(x / y)
    _ => norm(to_big(a) / to_big(b))
  }
}

///|
pub fn lean_nat_div_exact(a : Obj, b : Obj) -> Obj {
  lean_nat_div(a, b)
}

///|
/// `n % 0 = n`
pub fn lean_nat_mod(a : Obj, b : Obj) -> Obj {
  if is_zero(b) {
    return a
  }
  match (a, b) {
    (Scalar(x), Scalar(y)) => scalar(x % y)
    _ => norm(to_big(a) % to_big(b))
  }
}

///|
pub fn lean_nat_dec_eq(a : Obj, b : Obj) -> Byte {
  bool(equal(a, b))
}

///|
pub fn lean_nat_dec_lt(a : Obj, b : Obj) -> Byte {
  bool(compare(a, b) < 0)
}

///|
pub fn lean_nat_dec_le(a : Obj, b : Obj) -> Byte {
  bool(compare(a, b) <= 0)
}

///|
pub fn lean_nat_land(a : Obj, b : Obj) -> Obj {
  match (a, b) {
    (Scalar(x), Scalar(y)) => scalar(x & y)
    _ => norm(to_big(a) & to_big(b))
  }
}

///|
pub fn lean_nat_lor(a : Obj, b : Obj) -> Obj {
  match (a, b) {
    (Scalar(x), Scalar(y)) => scalar(x | y)
    _ => norm(to_big(a) | to_big(b))
  }
}

///|
pub fn lean_nat_lxor(a : Obj, b : Obj) -> Obj {
  match (a, b) {
    (Scalar(x), Scalar(y)) => scalar(x ^ y)
    _ => norm(to_big(a) ^ to_big(b))
  }
}

///|
/// A size or a position in memory.
fn amount(b : Obj) -> Int32 {
  match b {
    Scalar(n) if n >= 0L && n <= 0x7fffffffL => n.to_int()
    _ => abort("lean2mbt: size out of range")
  }
}

///|
/// A left shift or an exponent, with the limit of native Lean. Callers first handle the
/// cases where a larger one has a small result.
fn exponent(b : Obj) -> Int64 {
  match b {
    Scalar(n) if n >= 0L && n <= 0xffffffffL => n
    _ => abort("lean2mbt: number too large for a shift or a power")
  }
}

///|
/// `BigInt` takes shift amounts and gives bit lengths as `Int32`, but a number can have more
/// bits than that. So large shifts are done in steps of this many bits.
const STEP : Int32 = 0x40000000

///|
fn shift_left(x : BigInt, n : Int64) -> BigInt {
  let mut x = x
  let mut n = n
  while n > STEP.to_int64() {
    x = x << STEP
    n = n - STEP.to_int64()
  }
  x << n.to_int()
}

///|
fn shift_right(x : BigInt, n : Int64) -> BigInt {
  let mut x = x
  let mut n = n
  while n > STEP.to_int64() && !x.is_zero() {
    x = x >> STEP
    n = n - STEP.to_int64()
  }
  if x.is_zero() {
    x
  } else {
    x >> n.to_int()
  }
}

///|
let two_pow_1024 : BigInt = 1N << 1024

///|
/// The number of bits of `x > 0`. On js, `BigInt::bit_length` makes a string of all bits, so
/// it is only used for what is left after removing blocks of low bits.
fn bit_length(x : BigInt) -> Int64 {
  let mut x = x
  let mut bits = 0L
  if x >= two_pow_1024 {
    for block = STEP; block >= 1024; block = block / 2 {
      while true {
        let high = x >> block
        if high.is_zero() {
          break
        }
        x = high
        bits += block.to_int64()
      }
    }
  }
  bits + x.bit_length().to_int64()
}

///|
pub fn lean_nat_shiftl(a : Obj, b : Obj) -> Obj {
  match (a, b) {
    (Scalar(0L), _) => a
    (Scalar(x), Scalar(n)) if n < 63L &&
      x <= 0x7fff_ffff_ffff_ffffL >> n.to_int() => scalar(x << n.to_int())
    _ => norm(shift_left(to_big(a), exponent(b)))
  }
}

///|
pub fn lean_nat_shiftr(a : Obj, b : Obj) -> Obj {
  match (a, b) {
    (Scalar(x), Scalar(n)) =>
      if n >= 63L {
        small[0]
      } else {
        scalar(x >> n.to_int())
      }
    (Scalar(_), _) => small[0]
    (_, Scalar(n)) => norm(shift_right(to_big(a), n))
    // no number in memory has that many bits
    _ => small[0]
  }
}

///|
/// `k * n` for `k >= 0` and `n >= 0`, the exponent of `(2^k)^n`.
fn exponent_product(k : Int64, n : Int64) -> Int64 {
  if k > 0L && n > 0x7fff_ffff_ffff_ffffL / k {
    abort("lean2mbt: number too large for a shift or a power")
  }
  k * n
}

///|
pub fn lean_nat_pow(a : Obj, b : Obj) -> Obj {
  // 0 and 1 have small powers for any exponent
  match a {
    Scalar(1L) => return a
    Scalar(0L) => return if is_zero(b) { small[1] } else { a }
    _ => ()
  }
  let mut n = exponent(b)
  let mut base = to_big(a)
  if (base & (base - 1N)).is_zero() {
    return norm(shift_left(1N, exponent_product(bit_length(base) - 1L, n)))
  }
  let mut r = 1N
  while n > 0L {
    if (n & 1L) == 1L {
      r = r * base
    }
    n = n >> 1
    if n > 0L {
      base = base * base
    }
  }
  norm(r)
}

///|
pub fn lean_nat_gcd(a : Obj, b : Obj) -> Obj {
  let mut a = a
  let mut b = b
  while !is_zero(b) {
    let r = lean_nat_mod(a, b)
    a = b
    b = r
  }
  a
}

///|
pub fn lean_nat_log2(a : Obj) -> Obj {
  if is_zero(a) {
    return a
  }
  scalar(bit_length(to_big(a)) - 1L)
}

///|
pub fn lean_usize_to_nat(n : UInt64) -> Obj {
  lean_uint64_to_nat(n)
}

///|
pub fn lean_uint64_to_nat(n : UInt64) -> Obj {
  let s = n.reinterpret_as_int64()
  if s >= 0L {
    scalar(s)
  } else {
    Big(BigInt::from_uint64(n))
  }
}

///|
/// The value modulo 2^64.
pub fn lean_uint64_of_nat(a : Obj) -> UInt64 {
  match a {
    Scalar(n) => n.reinterpret_as_uint64()
    _ => (to_big(a) & 0xffff_ffff_ffff_ffffN).to_uint64()
  }
}

///|
pub fn lean_usize_of_nat(a : Obj) -> UInt64 {
  lean_uint64_of_nat(a)
}

///|
pub fn lean_uint32_of_nat(a : Obj) -> UInt32 {
  lean_uint64_of_nat(a).to_uint()
}

///|
pub fn lean_uint16_of_nat(a : Obj) -> UInt16 {
  lean_uint64_of_nat(a).to_uint16()
}

///|
pub fn lean_uint8_of_nat(a : Obj) -> Byte {
  lean_uint64_of_nat(a).to_byte()
}

///|
pub fn lean_uint32_to_nat(a : UInt32) -> Obj {
  scalar(a.to_int64())
}

///|
pub fn lean_uint16_to_nat(a : UInt16) -> Obj {
  box(a.to_int())
}

///|
pub fn lean_uint8_to_nat(a : Byte) -> Obj {
  small[a.to_int()]
}

///|
pub fn lean_nat_repr(a : Obj) -> Obj {
  mk_string(to_big(a).to_string())
}

// Int

///|
/// owned
pub fn lean_nat_to_int(a : Obj) -> Obj {
  a
}

///|
/// owned: `-(a + 1)`
pub fn lean_int_neg_succ_of_nat(a : Obj) -> Obj {
  lean_int_neg(lean_nat_succ(a))
}

///|
pub fn lean_int_neg(a : Obj) -> Obj {
  sub(small[0], a)
}

///|
pub fn lean_int_add(a : Obj, b : Obj) -> Obj {
  add(a, b)
}

///|
pub fn lean_int_sub(a : Obj, b : Obj) -> Obj {
  sub(a, b)
}

///|
pub fn lean_int_mul(a : Obj, b : Obj) -> Obj {
  mul(a, b)
}

///|
/// Rounds toward zero; `n / 0 = 0`.
pub fn lean_int_div(a : Obj, b : Obj) -> Obj {
  if is_zero(b) {
    return b
  }
  norm(to_big(a) / to_big(b))
}

///|
/// Has the sign of `a`; `n % 0 = n`.
pub fn lean_int_mod(a : Obj, b : Obj) -> Obj {
  if is_zero(b) {
    return a
  }
  norm(to_big(a) % to_big(b))
}

///|
/// Euclidean division: the remainder is never negative.
pub fn lean_int_ediv(a : Obj, b : Obj) -> Obj {
  if is_zero(b) {
    return b
  }
  if a is Scalar(x) && b is Scalar(y) && x >= 0L && y > 0L {
    return scalar(x / y)
  }
  let x = to_big(a)
  let y = to_big(b)
  let q = x / y
  if x % y < 0N {
    norm(if y > 0N { q - 1N } else { q + 1N })
  } else {
    norm(q)
  }
}

///|
pub fn lean_int_emod(a : Obj, b : Obj) -> Obj {
  if is_zero(b) {
    return a
  }
  if a is Scalar(x) && b is Scalar(y) && x >= 0L && y > 0L {
    return scalar(x % y)
  }
  let y = to_big(b)
  let r = to_big(a) % y
  norm(if r < 0N { if y > 0N { r + y } else { r - y } } else { r })
}

///|
pub fn lean_int_dec_eq(a : Obj, b : Obj) -> Byte {
  bool(equal(a, b))
}

///|
pub fn lean_int_dec_lt(a : Obj, b : Obj) -> Byte {
  bool(compare(a, b) < 0)
}

///|
pub fn lean_int_dec_le(a : Obj, b : Obj) -> Byte {
  bool(compare(a, b) <= 0)
}

///|
pub fn lean_int_dec_nonneg(a : Obj) -> Byte {
  bool(compare(a, small[0]) >= 0)
}

///|
pub fn lean_nat_abs(a : Obj) -> Obj {
  if compare(a, small[0]) < 0 {
    lean_int_neg(a)
  } else {
    a
  }
}

///|
/// owned: negative numbers become 0
pub fn lean_int_to_nat(a : Obj) -> Obj {
  if compare(a, small[0]) < 0 {
    small[0]
  } else {
    a
  }
}

///|
/// borrowed
pub fn lean_nat_big_to_decimal(a : Obj) -> Obj {
  lean_nat_repr(a)
}

///|
/// The quotient of a division without remainder.
pub fn lean_int_div_exact(a : Obj, b : Obj) -> Obj {
  lean_int_div(a, b)
}

///|
/// `b ^ e % m`; `b ^ e` if `m` is 0
pub fn lean_nat_powmod(b : Obj, e : Obj, m : Obj) -> Obj {
  if is_zero(m) {
    return lean_nat_pow(b, e)
  }
  let m = to_big(m)
  let mut e = to_big(e)
  let mut base = to_big(b) % m
  let mut r = 1N % m
  while !e.is_zero() {
    if !(e & 1N).is_zero() {
      r = r * base % m
    }
    e = e >> 1
    base = base * base % m
  }
  norm(r)
}

///|
/// The number of zero bits below the lowest set bit, 0 for 0.
pub fn lean_nat_trailing_zeros(a : Obj) -> Obj {
  match a {
    Scalar(0L) => a
    Scalar(n) => box(n.reinterpret_as_uint64().ctz())
    _ => box(to_big(a).abs().ctz())
  }
}

///|
/// That of the absolute value, which has the same low bits.
pub fn lean_int_trailing_zeros(a : Obj) -> Obj {
  lean_nat_trailing_zeros(a)
}
