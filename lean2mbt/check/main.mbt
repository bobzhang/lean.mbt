// Prints what the translated code computes, in the format of `Oracle.lean`.

///|
fn timed(name : String, f : () -> String) -> Unit {
  let start = @env.now()
  let r = f()
  println("\{name} \{r} \{@env.now() - start}ms")
}

///|
fn number(s : String) -> Int32 {
  let mut n = 0
  for c in s {
    n = n * 10 + (c.to_int() - 48)
  }
  n
}

///|
fn main {
  // The report panics on purpose. On wasm-gc the messages would go to stdout.
  @runtime.on_panic.val = _ => ()
  // The program name comes first, and on js the path of the script too.
  let args = @env.args().filter(a => {
    a == "bench" || a == "libm" || a.iter().all(c => c is ('0'..<='9'))
  })
  if args is ["bench", n] {
    let n = BigInt::from_int(number(n))
    timed("bench", () => (try! @generated.bench(n)).to_string())
    timed("tree", () => (try! @generated.bench_tree(n)).to_string())
    let xs = (try! @generated.randoms(5, 3000)).map(x => BigInt::from_uint64(x))
    timed("sort", () => {
      (try! @generated.insertion_sort(xs)).length().to_string()
    })
  } else if args is ["libm"] {
    for row in @generated.libm_table(try! @generated.randoms(1, 2000)) {
      println("\{row.0} [\{row.1.map(x => x.to_string()).join(", ")}]")
    }
  } else {
    for a in args {
      let seed = number(a)
      for
        l in (try! @generated.report(
          seed.to_uint64(),
          BigInt::from_int(20 + seed % 50),
        )) {
        println(l)
      }
    }
  }
}
