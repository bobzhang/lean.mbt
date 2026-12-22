///|
fn data(a : Obj) -> Array[Obj] {
  match a {
    Arr(data~, ..) => data
    _ => {
      bad("an array")
      []
    }
  }
}

///|
/// An array that owns the elements of `xs`.
pub fn array(xs : Array[Obj]) -> Obj {
  Arr(rc=1, data=xs)
}

///|
/// owned: an exclusive array with the elements of `a`, which is `a` itself if possible.
fn exclusive_array(a : Obj) -> Obj {
  if is_exclusive(a) {
    return a
  }
  let xs = data(a).copy()
  for x in xs {
    inc(x)
  }
  dec(a)
  Arr(rc=1, data=xs)
}

///|
/// The index of a `Nat`, or -1 if it is out of bounds.
fn index(xs : Array[Obj], i : Obj) -> Int32 {
  match i {
    Scalar(n) if n >= 0L && n < xs.length().to_int64() => n.to_int()
    _ => -1
  }
}

///|
fn out_of_bounds() -> Unit {
  (on_panic.val)("Error: index out of bounds")
}

///|
/// borrowed capacity
pub fn lean_mk_empty_array_with_capacity(capacity : Obj) -> Obj {
  let n = match capacity {
    Scalar(n) if n >= 0L && n <= 0x1000000L => n.to_int()
    _ => 0
  }
  array(Array(capacity=n))
}

///|
/// owned
pub fn lean_mk_array(n : Obj, v : Obj) -> Obj {
  let n = amount(n)
  if n == 0 {
    dec(v)
  } else {
    inc_n(v, n - 1)
  }
  array(Array::make(n, v))
}

///|
/// borrowed
pub fn lean_array_get_size(a : Obj) -> Obj {
  box(data(a).length())
}

///|
/// borrowed
pub fn lean_array_size(a : Obj) -> UInt64 {
  data(a).length().to_uint64()
}

///|
/// owned: `Array.size` of an owned array as a `Nat`
pub fn lean_array_sz(a : Obj) -> Obj {
  let r = lean_array_get_size(a)
  dec(a)
  r
}

///|
/// borrowed; the result is owned
pub fn lean_array_fget(a : Obj, i : Obj) -> Obj {
  let x = lean_array_fget_borrowed(a, i)
  inc(x)
  x
}

///|
/// borrowed; the result is borrowed from `a`
pub fn lean_array_fget_borrowed(a : Obj, i : Obj) -> Obj {
  let xs = data(a)
  xs[index(xs, i)]
}

///|
/// borrowed; the result is owned
pub fn lean_array_uget(a : Obj, i : UInt64) -> Obj {
  let x = data(a)[i.to_int()]
  inc(x)
  x
}

///|
/// borrowed; the result is borrowed from `a`
pub fn lean_array_uget_borrowed(a : Obj, i : UInt64) -> Obj {
  data(a)[i.to_int()]
}

///|
/// borrowed; the result is owned
pub fn lean_array_get(default : Obj, a : Obj, i : Obj) -> Obj {
  let x = lean_array_get_borrowed(default, a, i)
  inc(x)
  x
}

///|
/// borrowed; the result is borrowed
pub fn lean_array_get_borrowed(default : Obj, a : Obj, i : Obj) -> Obj {
  let xs = data(a)
  let k = index(xs, i)
  if k < 0 {
    out_of_bounds()
    default
  } else {
    xs[k]
  }
}

///|
fn put(a : Obj, i : Int32, v : Obj) -> Obj {
  let a = exclusive_array(a)
  let xs = data(a)
  let old = xs[i]
  xs[i] = v
  dec(old)
  a
}

///|
/// owned `a` and `v`, borrowed `i`
pub fn lean_array_fset(a : Obj, i : Obj, v : Obj) -> Obj {
  put(a, index(data(a), i), v)
}

///|
/// owned `a` and `v`
pub fn lean_array_uset(a : Obj, i : UInt64, v : Obj) -> Obj {
  put(a, i.to_int(), v)
}

///|
/// owned `a` and `v`, borrowed `i`
pub fn lean_array_set(a : Obj, i : Obj, v : Obj) -> Obj {
  let k = index(data(a), i)
  if k < 0 {
    out_of_bounds()
    dec(v)
    a
  } else {
    put(a, k, v)
  }
}

///|
/// owned
pub fn lean_array_push(a : Obj, v : Obj) -> Obj {
  let a = exclusive_array(a)
  data(a).push(v)
  a
}

///|
/// owned
pub fn lean_array_pop(a : Obj) -> Obj {
  let a = exclusive_array(a)
  if data(a).pop() is Some(x) {
    dec(x)
  }
  a
}

///|
/// owned `a`, borrowed `i` and `j`
pub fn lean_array_fswap(a : Obj, i : Obj, j : Obj) -> Obj {
  lean_array_swap(a, i, j)
}

///|
/// owned `a`, borrowed `i` and `j`; out of bounds, `a` is unchanged
pub fn lean_array_swap(a : Obj, i : Obj, j : Obj) -> Obj {
  let i = index(data(a), i)
  let j = index(data(a), j)
  if i < 0 || j < 0 {
    return a
  }
  let a = exclusive_array(a)
  data(a).swap(i, j)
  a
}

///|
/// owned: the array of a list
pub fn lean_array_mk(l : Obj) -> Obj {
  array(list_elements(l))
}

///|
/// owned: the owned elements of a list
fn list_elements(l : Obj) -> Array[Obj] {
  let xs = []
  let mut rest = l
  while rest is Ctor(objs~, ..) {
    inc(objs[0])
    xs.push(objs[0])
    rest = objs[1]
  }
  dec(l)
  xs
}

///|
/// owned: the list of an array
pub fn lean_array_to_list(a : Obj) -> Obj {
  let xs = data(a)
  let mut l = small[0]
  for i = xs.length() - 1; i >= 0; i = i - 1 {
    inc(xs[i])
    l = ctor(1, [xs[i], l], 0)
  }
  dec(a)
  l
}

///|
/// borrowed `a`, owned `b`. Lean's linearity marks only help to find accidental copies.
pub fn lean_array_propagate_mark(a : Obj, b : Obj) -> Obj {
  ignore(a)
  b
}

///|
/// owned
pub fn lean_array_mark_linear(a : Obj) -> Obj {
  a
}
