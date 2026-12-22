// Native evaluation of `Nat` and `ByteArray` primitives on literals
// (`reduce_nat` and friends in `kernel/type_checker.cpp`).

///|
/// Upper bound, in bytes, on numerals the kernel computes (`LEAN_NAT_MAX_SIZE`).
pub let nat_max_size : Ref[Int32] = Ref(128 * 1024 * 1024)

///|
fn nat_size_in_bytes(n : BigInt) -> Int32 {
  n.bit_length() / 8 + 1
}

///|
fn check_nat_size(num_bytes : Int32) -> Unit raise KernelError {
  if num_bytes > nat_max_size.val {
    raise Other(
      "the kernel refused a `Nat` numeral because its size exceeds the maximum; increase the LEAN_NAT_MAX_SIZE environment variable to allow it",
    )
  }
}

///|
/// The second argument of `Nat.pow` / `Nat.shiftLeft` must fit in 32 bits.
fn get_count_arg(count : BigInt, op : String) -> Int32 raise KernelError {
  if count.compare_uint64(0xFFFFFFFFUL) > 0 {
    raise Other(
      "the kernel refused to evaluate `\{op}` because its second argument does not fit in a 32-bit unsigned integer",
    )
  }
  count.to_int64().to_int()
}

///|
fn nat_gcd(a : BigInt, b : BigInt) -> BigInt {
  let mut x = a
  let mut y = b
  while !y.is_zero() {
    let r = x % y
    x = y
    y = r
  }
  x
}

///|
priv enum NatBinOp {
  Add
  Sub
  Mul
  Gcd
  Mod
  Div
  Land
  Lor
  Xor
  ShiftRight
}

///|
fn NatBinOp::apply(self : NatBinOp, a : BigInt, b : BigInt) -> BigInt {
  match self {
    Add => a + b
    Sub => if a < b { 0N } else { a - b }
    Mul => a * b
    Gcd => nat_gcd(a, b)
    Mod => if b.is_zero() { a } else { a % b }
    Div => if b.is_zero() { 0N } else { a / b }
    Land => a.land(b)
    Lor => a.lor(b)
    Xor => a.lxor(b)
    // A shift beyond the bit length is 0.
    ShiftRight =>
      if b.compare_int(a.bit_length()) >= 0 {
        0N
      } else {
        a.shr(b.to_int())
      }
  }
}

///|
/// Weak-head normalize both arguments of a binary `Nat` application to literals.
fn TypeChecker::nat_args(
  self : TypeChecker,
  e : Expr,
) -> (BigInt, BigInt)? raise KernelError {
  guard e is App(f, a2) && f is App(_, a1) else { return None }
  let arg1 = self.whnf(a1)
  if !is_nat_lit_ext(arg1) {
    return None
  }
  let arg2 = self.whnf(a2)
  if !is_nat_lit_ext(arg2) {
    return None
  }
  Some((get_nat_val(arg1), get_nat_val(arg2)))
}

///|
fn TypeChecker::reduce_bin_nat_op(
  self : TypeChecker,
  op : NatBinOp,
  e : Expr,
  check_size : Bool,
) -> Expr? raise KernelError {
  guard self.nat_args(e) is Some((v1, v2)) else { return None }
  let r = op.apply(v1, v2)
  if check_size {
    check_nat_size(nat_size_in_bytes(r))
  }
  Some(Expr::nat_lit(r))
}

///|
fn TypeChecker::reduce_pow(
  self : TypeChecker,
  e : Expr,
) -> Expr? raise KernelError {
  guard self.nat_args(e) is Some((base, exp)) else { return None }
  let k = get_count_arg(exp, "Nat.pow")
  if base > 1N && k != 0 && nat_size_in_bytes(base) > nat_max_size.val / k {
    raise Other(
      "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment variable to allow it",
    )
  }
  Some(Expr::nat_lit(base.pow(exp)))
}

///|
fn TypeChecker::reduce_shift_left(
  self : TypeChecker,
  e : Expr,
) -> Expr? raise KernelError {
  guard self.nat_args(e) is Some((v, shift)) else { return None }
  if v.is_zero() {
    return Some(Expr::nat_lit(0N))
  }
  let k = get_count_arg(shift, "Nat.shiftLeft")
  check_nat_size(nat_size_in_bytes(v) + k / 8 + 1)
  Some(Expr::nat_lit(v.shl(k)))
}

///|
fn TypeChecker::reduce_bin_nat_pred(
  self : TypeChecker,
  is_le : Bool,
  e : Expr,
) -> Expr? raise KernelError {
  guard self.nat_args(e) is Some((v1, v2)) else { return None }
  let r = if is_le { v1 <= v2 } else { v1 == v2 }
  Some(if r { expr_bool_true } else { expr_bool_false })
}

///|
fn TypeChecker::reduce_byte_array_size(
  self : TypeChecker,
  e : Expr,
) -> Expr? raise KernelError {
  guard! e is App(_, a)
  match self.whnf(a) {
    Lit(ByteArrayVal(bs)) => Some(Expr::nat_lit(BigInt::from_int(bs.length())))
    _ => None
  }
}

///|
fn TypeChecker::reduce_byte_array_get_as_nat(
  self : TypeChecker,
  e : Expr,
) -> Expr? raise KernelError {
  guard! e is App(f, a2) && f is App(_, a1)
  guard self.whnf(a1) is Lit(ByteArrayVal(bs)) else { return None }
  let arg2 = self.whnf(a2)
  if !is_nat_lit_ext(arg2) {
    return None
  }
  let i = get_nat_val(arg2)
  if i.compare_int(bs.length()) < 0 {
    Some(Expr::nat_lit(BigInt::from_int(bs[i.to_int()].to_int())))
  } else {
    Some(Expr::nat_lit(0N))
  }
}

///|
/// Evaluate `Nat.add 2 3`, `Nat.succ 4`, `Nat.ble ...`, `ByteArray.size ...`, etc.
fn TypeChecker::reduce_nat(
  self : TypeChecker,
  e : Expr,
) -> Expr? raise KernelError {
  let nargs = e.get_app_num_args()
  if nargs == 1 {
    guard! e is App(f, a)
    if is_const0(f, name_byte_array_size) {
      return self.reduce_byte_array_size(e)
    }
    if is_const0(f, name_nat_succ) {
      let arg = self.whnf(a)
      if !is_nat_lit_ext(arg) {
        return None
      }
      let v = get_nat_val(arg) + 1N
      check_nat_size(nat_size_in_bytes(v))
      return Some(Expr::nat_lit(v))
    }
  } else if nargs == 2 {
    guard! e is App(ff, _) && ff is App(f, _)
    guard f is Const(n, ls) && ls.is_empty() else { return None }
    guard n.node is Str(p, op) else { return None }
    if p == name_nat {
      return match op {
        "add" => self.reduce_bin_nat_op(Add, e, true)
        "sub" => self.reduce_bin_nat_op(Sub, e, true)
        "mul" => self.reduce_bin_nat_op(Mul, e, true)
        "pow" => self.reduce_pow(e)
        "gcd" => self.reduce_bin_nat_op(Gcd, e, false)
        "mod" => self.reduce_bin_nat_op(Mod, e, false)
        "div" => self.reduce_bin_nat_op(Div, e, false)
        "beq" => self.reduce_bin_nat_pred(false, e)
        "ble" => self.reduce_bin_nat_pred(true, e)
        "land" => self.reduce_bin_nat_op(Land, e, false)
        "lor" => self.reduce_bin_nat_op(Lor, e, false)
        "xor" => self.reduce_bin_nat_op(Xor, e, false)
        "shiftLeft" => self.reduce_shift_left(e)
        "shiftRight" => self.reduce_bin_nat_op(ShiftRight, e, false)
        _ => None
      }
    }
    if p == name_byte_array && op == "getAsNat!" {
      return self.reduce_byte_array_get_as_nat(e)
    }
  }
  None
}
