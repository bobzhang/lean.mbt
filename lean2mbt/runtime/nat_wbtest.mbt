///|
test "the exponent of a power of a power of two" {
  assert_eq(exponent_product(0L, 0xffffffffL), 0L)
  assert_eq(exponent_product(3L, 0L), 0L)
  assert_eq(exponent_product(0x7fffffffL, 0xffffffffL), 9223372030412324865L)
}

///|
/// The product is 2^63 or more, and its low 32 bits are 0.
#panic
test "panic a power of two that is too large" {
  ignore(exponent_product(0x80080000L, 0xffff0000L))
}
