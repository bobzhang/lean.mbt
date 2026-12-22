// Names and constants the kernel treats specially.

///|
fn n_(s : String) -> Name {
  Name::from_string(s)
}

///|
fn const0(s : String) -> Expr {
  Expr::const_(n_(s), [])
}

///|
let name_nat : Name = n_("Nat")

///|
let name_nat_zero : Name = n_("Nat.zero")

///|
let name_nat_succ : Name = n_("Nat.succ")

///|
let name_string : Name = n_("String")

///|
let name_byte_array : Name = n_("ByteArray")

///|
let name_byte_array_size : Name = n_("ByteArray.size")

///|
let name_out_param : Name = n_("outParam")

///|
let name_semi_out_param : Name = n_("semiOutParam")

///|
let name_opt_param : Name = n_("optParam")

///|
let name_auto_param : Name = n_("autoParam")

///|
let expr_nat : Expr = const0("Nat")

///|
let expr_string : Expr = const0("String")

///|
let expr_byte_array : Expr = const0("ByteArray")

///|
let name_bool_true : Name = n_("Bool.true")

///|
let name_eager_reduce : Name = n_("eagerReduce")

///|
let name_quot : Name = n_("Quot")

///|
let name_quot_mk : Name = n_("Quot.mk")

///|
let name_quot_lift : Name = n_("Quot.lift")

///|
let name_quot_ind : Name = n_("Quot.ind")

///|
let name_eq : Name = n_("Eq")

///|
let expr_nat_zero : Expr = const0("Nat.zero")

///|
let expr_nat_succ : Expr = const0("Nat.succ")

///|
let expr_bool_true : Expr = const0("Bool.true")

///|
let expr_bool_false : Expr = const0("Bool.false")

///|
let expr_dont_care : Expr = const0("dontcare")

///|
let name_kernel_fresh : Name = n_("_kernel_fresh")

///|
/// Is `e` the constant `n` with no universe arguments?
fn is_const0(e : Expr, n : Name) -> Bool {
  e is Const(c, ls) && ls.is_empty() && c == n
}

///|
/// `Nat.zero` or a `Nat` literal.
fn is_nat_lit_ext(e : Expr) -> Bool {
  is_const0(e, name_nat_zero) || e is Lit(NatVal(_))
}

///|
fn get_nat_val(e : Expr) -> BigInt {
  match e {
    Lit(NatVal(v)) => v
    _ => 0N
  }
}

///|
/// `Nat.succ (lit n-1)` for a nonzero literal, `Nat.zero` for 0.
fn nat_lit_to_constructor(v : BigInt) -> Expr {
  if v.is_zero() {
    expr_nat_zero
  } else {
    Expr::app(expr_nat_succ, Expr::nat_lit(v - 1N))
  }
}

///|
/// The reduct of `s.1` for a string literal `s`: its UTF-8 bytes.
fn string_lit_bytes(s : String) -> Expr {
  Expr::lit(ByteArrayVal(@utf8.encode(s)))
}

///|
/// The reduct of `b.1` for a byte array literal: `Array.mk [UInt8.ofNat b₁, ...]`.
fn byte_array_lit_data(bs : Bytes) -> Expr {
  let uint8 = const0("UInt8")
  let cons = Expr::app(Expr::const_(n_("List.cons"), [level_zero]), uint8)
  let of_nat = const0("UInt8.ofNat")
  let mut r = Expr::app(Expr::const_(n_("List.nil"), [level_zero]), uint8)
  for i = bs.length() - 1; i >= 0; i = i - 1 {
    r = Expr::mk_app(cons, [
      Expr::app(of_nat, Expr::nat_lit(BigInt::from_int(bs[i].to_int()))),
      r,
    ])
  }
  Expr::app(Expr::app(Expr::const_(n_("Array.mk"), [level_zero]), uint8), r)
}
