// Conversions between MoonBit values and objects, for the generated public functions.
// `_in` makes an owned object. `_out` borrows one. A value that the Lean type does not have is an
// `InvalidArgument`.

///|
pub fn nat_in(n : BigInt) -> Obj raise CallError {
  if n < 0N {
    raise InvalidArgument("a Nat can not be negative")
  }
  norm(n)
}

///|
fn check_scalar_value(c : Int32) -> Unit raise CallError {
  if c < 0 || c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff) {
    raise InvalidArgument("not a Unicode scalar value")
  }
}

///|
pub fn char_in(c : Char) -> UInt32 raise CallError {
  check_scalar_value(c.to_int())
  c.to_uint()
}

///|
pub fn char_out(c : UInt32) -> Char {
  c.reinterpret_as_int().unsafe_to_char()
}

///|
/// Refuses an unpaired surrogate, which a Lean string can not contain.
pub fn string_in(s : String) -> Obj raise CallError {
  for c in s {
    check_scalar_value(c.to_int())
  }
  mk_string(s)
}

///|
/// The bytes are copied, here and in `bytes_out`: Lean may update its array in place.
pub fn bytes_in(b : Bytes) -> Obj {
  byte_array(b.to_fixedarray())
}

///|
pub fn bytes_out(a : Obj) -> Bytes {
  let (b, n) = bytes(a)
  Bytes::from_array(b[0:n])
}

///|
pub fn[T] array_in(xs : Array[T], f : (T) -> Obj raise?) -> Obj raise? {
  array(xs.map(f))
}

///|
pub fn[T] array_out(a : Obj, f : (Obj) -> T raise?) -> Array[T] raise? {
  data(a).map(f)
}

///|
pub fn[T] list_in(xs : Array[T], f : (T) -> Obj raise?) -> Obj raise? {
  let mut l = small[0]
  for i = xs.length() - 1; i >= 0; i = i - 1 {
    l = ctor(1, [f(xs[i]), l], 0)
  }
  l
}

///|
pub fn[T] list_out(l : Obj, f : (Obj) -> T raise?) -> Array[T] raise? {
  let xs = []
  let mut rest = l
  while rest is Ctor(objs~, ..) {
    xs.push(f(objs[0]))
    rest = objs[1]
  }
  xs
}

///|
pub fn[T] option_in(x : T?, f : (T) -> Obj raise?) -> Obj raise? {
  match x {
    None => small[0]
    Some(x) => ctor(1, [f(x)], 0)
  }
}

///|
pub fn[T] option_out(x : Obj, f : (Obj) -> T raise?) -> T? raise? {
  match x {
    Ctor(objs~, ..) => Some(f(objs[0]))
    _ => None
  }
}

///|
/// `Except`
pub fn[T, E] result_in(
  x : Result[T, E],
  ok : (T) -> Obj raise?,
  err : (E) -> Obj raise?,
) -> Obj raise? {
  match x {
    Err(e) => ctor(0, [err(e)], 0)
    Ok(v) => ctor(1, [ok(v)], 0)
  }
}

///|
pub fn[T, E] result_out(
  x : Obj,
  ok : (Obj) -> T raise?,
  err : (Obj) -> E raise?,
) -> Result[T, E] raise? {
  let v = proj(x, 0)
  if tag(x) == 0 {
    Err(err(v))
  } else {
    Ok(ok(v))
  }
}

///|
/// An `Int8`. MoonBit has no such type, so it is an `Int32` that has to be in range.
pub fn i8_in(x : Int32) -> Byte raise CallError {
  if x < -128 || x > 127 {
    raise InvalidArgument("an Int8 must be between -128 and 127")
  }
  x.to_byte()
}

///|
pub fn i8_out(x : Byte) -> Int32 {
  signed8(x)
}

///|
pub fn i16_in(x : Int16) -> UInt16 {
  x.to_int().to_uint16()
}

///|
pub fn i16_out(x : UInt16) -> Int16 {
  Int16::from_int(x.to_int())
}

///|
pub fn i32_in(x : Int32) -> UInt32 {
  x.reinterpret_as_uint()
}

///|
pub fn i32_out(x : UInt32) -> Int32 {
  x.reinterpret_as_int()
}

///|
pub fn i64_in(x : Int64) -> UInt64 {
  x.reinterpret_as_uint64()
}

///|
pub fn i64_out(x : UInt64) -> Int64 {
  x.reinterpret_as_int64()
}
