// What the regex page calls.

///|
fn failure(message : String, by : String) -> String {
  let result : Json = { "error": Json::string(message), "by": Json::string(by) }
  result.stringify()
}

///|
/// For every match, the start and end of its groups in UTF-16 units, or null. An error says in `by`
/// whether it comes from the pattern, the text or the limit for the depth.
#export_name("search")
pub fn search(pattern : String, text : String, backtrack : Bool) -> String {
  let found = @regex.search(pattern, text, backtrack) catch {
    InvalidArgument(message) => return failure(message, "types")
    TooDeep => return failure("the recursion got too deep", "depth")
  }
  match found {
    Err(message) => failure(message, "pattern")
    Ok(matches) => {
      // Lean counts UTF-8 bytes, and JavaScript UTF-16 units.
      let units = []
      let mut unit = 0
      for c in text {
        let n = c.to_int()
        let bytes = if n < 0x80 {
          1
        } else if n < 0x800 {
          2
        } else if n < 0x10000 {
          3
        } else {
          4
        }
        for _ in 0..<bytes {
          units.push(unit)
        }
        unit += if n < 0x10000 { 1 } else { 2 }
      }
      units.push(unit)
      let position = (at : BigInt) => {
        Json::number(units[at.to_int()].to_double())
      }
      let result : Json = {
        "matches": Json::array(
          matches.map(groups => {
            Json::array(
              groups.map(g => {
                match g {
                  Some((start, end)) => [position(start), position(end)]
                  None => null
                }
              }),
            )
          }),
        ),
      }
      result.stringify()
    }
  }
}
