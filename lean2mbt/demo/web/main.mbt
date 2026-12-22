// What the page calls. Every function takes text and returns JSON, `{"error": ...}` if it fails.

///|
/// Text that is not even a number.
priv suberror Unreadable {
  Unreadable(String)
}

///|
/// `by` says what has noticed the error: the types of Lean, the limit for the depth, or the page.
fn failure(message : String, by : String) -> Json {
  { "error": Json::string(message), "by": Json::string(by) }
}

///|
fn respond(f : () -> Json raise) -> String {
  let result = f() catch {
    @runtime.InvalidArgument(message) => failure(message, "types")
    @runtime.TooDeep => failure("the recursion got too deep", "depth")
    Unreadable(message) => failure(message, "page")
    _ => failure("unexpected error", "page")
  }
  result.stringify()
}

///|
/// The numbers in a text, separated by commas or spaces.
fn numbers(text : String) -> Array[BigInt] raise {
  let result = []
  for
    word in text
    .replace_all(old=",", new=" ")
    .replace_all(old="\n", new=" ")
    .split(" ") {
    if !word.is_empty() {
      result.push(number(word.to_owned()))
    }
  }
  result
}

///|
fn number(word : String) -> BigInt raise {
  let digits = if word.has_prefix("-") { word[1:].to_owned() } else { word }
  if digits.is_empty() || !digits.iter().all(c => c is ('0'..<='9')) {
    raise Unreadable("“\{word}” is not a whole number")
  }
  let n = @string.parse_bigint(digits)
  if word.has_prefix("-") {
    -n
  } else {
    n
  }
}

///|
fn texts(xs : Array[BigInt]) -> Json {
  Json::array(xs.map(x => Json::string(x.to_string())))
}

///|
#export_name("sort")
pub fn sort(text : String) -> String {
  respond(() => {
    let xs = numbers(text)
    { "input": texts(xs), "output": texts(@verified.insertion_sort(xs)) }
  })
}

///|
/// One entry in each line: the key, a space and the value.
fn entries(text : String) -> Array[(BigInt, String)] raise {
  let result = []
  for line in text.split("\n") {
    if line.is_empty() {
      continue
    }
    let line = line.to_owned()
    let (key, value) = match line.find(" ") {
      Some(i) => (line[:i].to_owned(), line[i + 1:].to_owned())
      None => (line, "")
    }
    result.push((number(key), value))
  }
  result
}

///|
fn node(t : @verified.Tree) -> Json {
  match t {
    Leaf => null
    Node(color~, left~, key~, value~, right~) =>
      {
        "red": Json::boolean(color is Red),
        "key": Json::string(key.to_string()),
        "value": Json::string(value),
        "left": node(left),
        "right": node(right),
      }
  }
}

///|
#export_name("tree")
pub fn tree(text : String) -> String {
  respond(() => {
    let t = @verified.build(entries(text))
    {
      "tree": node(t),
      "size": Json::string(@verified.size(t).to_string()),
      "depth": Json::string(@verified.depth(t).to_string()),
    }
  })
}

///|
#export_name("find")
pub fn find(text : String, key : String) -> String {
  respond(() => {
    match @verified.lookup(@verified.build(entries(text)), number(key)) {
      Some(value) => { "value": Json::string(value) }
      None => { "value": null }
    }
  })
}

///|
fn show(i : @verified.Instr) -> Json {
  Json::string(
    match i {
      Push(n~) => "push \{n}"
      Add => "add"
      Sub => "sub"
      Mul => "mul"
    },
  )
}

///|
#export_name("calculate")
pub fn calculate(text : String) -> String {
  respond(() => {
    let term = match @verified.parse(text) {
      Ok(term) => term
      Err(message) => raise Unreadable(message)
    }
    let code = @verified.compile(term)
    let result = match @verified.run(code, []) {
      Some([x]) => Json::string(x.to_string())
      _ => null
    }
    {
      "value": Json::string(@verified.value(term).to_string()),
      "code": Json::array(code.map(show)),
      "steps": Json::array(@verified.trace(code, []).map(texts)),
      "result": result,
    }
  })
}
