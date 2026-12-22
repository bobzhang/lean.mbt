///|
#derive(Eq, Debug)
/// Why a call of a translated function did not return a value.
pub(all) suberror CallError {
  /// An argument has a value that the Lean type does not have, such as a negative `Nat`.
  InvalidArgument(String)
  /// The recursion was too deep for the stack. Only with `--limit-depth`.
  TooDeep
}

///|
/// How much of the stack recursive functions may use, in a code translated with
/// `--limit-depth`. The unit is roughly one variable of one call. The default fits the stack that
/// the usual engines and operating systems give to a program. Raise it if yours is larger, and
/// lower it if the caller itself is deep in a recursion.
pub let max_depth : Ref[Int32] = { val: default_max_depth, }

///|
let depth : Ref[Int32] = { val: 0, }

///|
/// At the start of a recursive function.
pub fn enter(weight : Int32) -> Unit raise CallError {
  let d = depth.val + weight
  if d > max_depth.val {
    raise TooDeep
  }
  depth.val = d
}

///|
/// Before it returns. After an error `limited` corrects the depth instead.
pub fn leave(weight : Int32) -> Unit {
  depth.val -= weight
}

///|
/// Around a call from MoonBit.
pub fn[T] limited(f : () -> T raise CallError) -> T raise CallError {
  let before = depth.val
  errdefer {
    depth.val = before
  }
  f()
}
