// Prints what `regex/RegexOracle.lean` prints, see `regex/test.sh`.

///|
fn main {
  // What else is in the arguments depends on the backend.
  let seeds = @env.args().filter(a => {
    !a.is_empty() && a.iter().all(c => c is ('0'..<='9'))
  })
  try {
    for s in seeds {
      for l in @regex.report(@string.parse_uint64(s), 1000N) {
        println(l)
      }
    }
  } catch {
    _ => println("error")
  }
}
