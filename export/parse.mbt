// Reader for the Lean 4 NDJSON export format. Port of `src/LeanExport/Parse.lean`.
//
// Names, levels and expressions are numbered densely from 0 in the order of
// their lines (name 0 is anonymous and level 0 is zero; neither is written),
// so each table is an array and a line must bind the next index.
//
// Format 3.x files (from the standalone `lean4export`) lack the inductive
// flags `isImpredicative`, `isK`, `hasProjections`, `hasEta` and
// `hasLargeElim` that the current kernel validates; they are derived from
// the exported recursors (see `derive_flags`).

///|
pub suberror ExportError {
  /// `ParseError(line, message)`
  ParseError(Int32, String)
}

///|
pub impl Show for ExportError with fn output(self, logger) {
  match self {
    ParseError(line, msg) => logger.write_string("line \{line}: \{msg}")
  }
}

///|
/// The constants of an export, keyed by name, and the order they appeared in.
pub struct ExportedEnv {
  constants : Map[@kernel.Name, @kernel.ConstantInfo]
  order : Array[@kernel.Name]
  /// The `format.version` of the header, if any.
  format_version : String?
}

///|
/// Line-by-line parser state.
pub struct Parser {
  names : Array[@kernel.Name]
  levels : Array[@kernel.Level]
  exprs : Array[@kernel.Expr]
  constants : Map[@kernel.Name, @kernel.ConstantInfo]
  order : Array[@kernel.Name]
  mut format_version : String?
  mut line_no : Int32
  /// The bytes of an incomplete line, for `feed_chunk`.
  carry : Array[Byte]
}

///|
pub fn Parser::new() -> Parser {
  {
    names: [@kernel.anonymous],
    levels: [@kernel.level_zero],
    exprs: [],
    constants: Map([]),
    order: [],
    format_version: None,
    line_no: 0,
    carry: [],
  }
}

///|
fn Parser::fail(self : Parser, msg : String) -> ExportError {
  ParseError(self.line_no, msg)
}

// ---------------------------------------------------------------------------
// JSON field access

///|
fn Parser::field(
  self : Parser,
  obj : Map[String, Json],
  key : String,
) -> Json raise ExportError {
  match obj.get(key) {
    Some(v) => v
    None => raise self.fail("missing key '\{key}'")
  }
}

///|
/// `key`, or its format 3.0 spelling `old_key`.
fn Parser::field_alt(
  self : Parser,
  obj : Map[String, Json],
  key : String,
  old_key : String,
) -> Json raise ExportError {
  match obj.get(key) {
    Some(v) => v
    None => self.field(obj, old_key)
  }
}

///|
fn Parser::as_obj(
  self : Parser,
  j : Json,
) -> Map[String, Json] raise ExportError {
  match j {
    Object(m) => m
    _ => raise self.fail("expected a JSON object")
  }
}

///|
fn Parser::as_nat(self : Parser, j : Json) -> Int32 raise ExportError {
  match j {
    Number(d, ..) if d >= 0.0 && d == d.floor() && d < 2147483648.0 =>
      d.to_int()
    _ => raise self.fail("expected a natural number")
  }
}

///|
fn Parser::as_str(self : Parser, j : Json) -> String raise ExportError {
  match j {
    String(s) => s
    _ => raise self.fail("expected a JSON string")
  }
}

///|
fn Parser::as_bool(self : Parser, j : Json) -> Bool raise ExportError {
  match j {
    True => true
    False => false
    _ => raise self.fail("expected true or false")
  }
}

///|
fn Parser::as_arr(self : Parser, j : Json) -> Array[Json] raise ExportError {
  match j {
    Array(a) => a
    _ => raise self.fail("expected a JSON list")
  }
}

///|
fn Parser::nat_field(
  self : Parser,
  obj : Map[String, Json],
  key : String,
) -> Int32 raise ExportError {
  self.as_nat(self.field(obj, key))
}

///|
fn Parser::bool_field(
  self : Parser,
  obj : Map[String, Json],
  key : String,
) -> Bool raise ExportError {
  self.as_bool(self.field(obj, key))
}

// ---------------------------------------------------------------------------
// Tables

///|
fn Parser::get_name(self : Parser, i : Int32) -> @kernel.Name raise ExportError {
  match self.names.get(i) {
    Some(n) => n
    None => raise self.fail("Name not found \{i}")
  }
}

///|
fn Parser::get_level(
  self : Parser,
  i : Int32,
) -> @kernel.Level raise ExportError {
  match self.levels.get(i) {
    Some(l) => l
    None => raise self.fail("Level not found \{i}")
  }
}

///|
fn Parser::get_expr(self : Parser, i : Int32) -> @kernel.Expr raise ExportError {
  match self.exprs.get(i) {
    Some(e) => e
    None => raise self.fail("Expr not found \{i}")
  }
}

///|
fn Parser::name_field(
  self : Parser,
  obj : Map[String, Json],
  key : String,
) -> @kernel.Name raise ExportError {
  self.get_name(self.nat_field(obj, key))
}

///|
fn Parser::expr_field(
  self : Parser,
  obj : Map[String, Json],
  key : String,
) -> @kernel.Expr raise ExportError {
  self.get_expr(self.nat_field(obj, key))
}

///|
fn Parser::names_field(
  self : Parser,
  obj : Map[String, Json],
  key : String,
) -> Array[@kernel.Name] raise ExportError {
  self.as_arr(self.field(obj, key)).map(j => self.get_name(self.as_nat(j)))
}

///|
fn Parser::check_next(
  self : Parser,
  what : String,
  idx : Int32,
  next : Int32,
) -> Unit raise ExportError {
  if idx != next {
    raise self.fail("\{what} index \{idx} out of order, expected \{next}")
  }
}

///|
fn Parser::add_const(
  self : Parser,
  info : @kernel.ConstantInfo,
) -> Unit raise ExportError {
  let name = info.name()
  if self.constants.contains(name) {
    raise self.fail("Duplicate declaration: \{name}")
  }
  self.constants[name] = info
  self.order.push(name)
}

// ---------------------------------------------------------------------------
// Primitives

///|
fn Parser::read_name(
  self : Parser,
  obj : Map[String, Json],
) -> Unit raise ExportError {
  self.check_next("Name", self.nat_field(obj, "in"), self.names.length())
  let n = if obj.get("str") is Some(s) {
    let s = self.as_obj(s)
    self.name_field(s, "pre").str(self.as_str(self.field(s, "str")))
  } else if obj.get("num") is Some(s) {
    let s = self.as_obj(s)
    let i = match self.field(s, "i") {
      Number(d, ..) if d >= 0.0 && d == d.floor() => d.to_uint64()
      _ => raise self.fail("expected a natural number")
    }
    self.name_field(s, "pre").num(i)
  } else {
    raise self.fail("unknown name record")
  }
  self.names.push(n)
}

///|
fn Parser::read_level(
  self : Parser,
  obj : Map[String, Json],
) -> Unit raise ExportError {
  self.check_next("Level", self.nat_field(obj, "il"), self.levels.length())
  // The core constructors keep the exported structure exactly.
  let l = if obj.get("succ") is Some(u) {
    @kernel.Level::succ(self.get_level(self.as_nat(u)))
  } else if obj.get("max") is Some(uv) {
    let (u, v) = self.level_pair(uv)
    @kernel.Level::max_core(u, v)
  } else if obj.get("imax") is Some(uv) {
    let (u, v) = self.level_pair(uv)
    @kernel.Level::imax_core(u, v)
  } else if obj.get("param") is Some(n) {
    @kernel.Level::param(self.get_name(self.as_nat(n)))
  } else {
    raise self.fail("unknown level record")
  }
  self.levels.push(l)
}

///|
fn Parser::level_pair(
  self : Parser,
  j : Json,
) -> (@kernel.Level, @kernel.Level) raise ExportError {
  let a = self.as_arr(j)
  if a.length() != 2 {
    raise self.fail("expected a pair of levels")
  }
  (self.get_level(self.as_nat(a[0])), self.get_level(self.as_nat(a[1])))
}

///|
fn Parser::binder_info(
  self : Parser,
  obj : Map[String, Json],
) -> @kernel.BinderInfo raise ExportError {
  match self.as_str(self.field(obj, "binderInfo")) {
    "default" => Default
    "implicit" => Implicit
    "strictImplicit" => StrictImplicit
    "instImplicit" => InstImplicit
    _ => raise self.fail("unknown binderInfo")
  }
}

///|
fn hex_value(c : Char) -> Int32? {
  if c >= '0' && c <= '9' {
    Some(c.to_int() - '0'.to_int())
  } else if c >= 'a' && c <= 'f' {
    Some(c.to_int() - 'a'.to_int() + 10)
  } else {
    None
  }
}

///|
fn Parser::parse_hex(self : Parser, s : String) -> Bytes raise ExportError {
  let chars = s.to_array()
  if chars.length() % 2 != 0 {
    raise self.fail("malformed byteArrayVal literal")
  }
  let out = FixedArray::make(chars.length() / 2, b'\x00')
  for i in 0..<out.length() {
    match (hex_value(chars[2 * i]), hex_value(chars[2 * i + 1])) {
      (Some(hi), Some(lo)) => out[i] = (hi * 16 + lo).to_byte()
      _ => raise self.fail("malformed byteArrayVal literal")
    }
  }
  Bytes::from_array(out)
}

///|
fn Parser::read_expr(
  self : Parser,
  obj : Map[String, Json],
) -> Unit raise ExportError {
  self.check_next("Expr", self.nat_field(obj, "ie"), self.exprs.length())
  let e = if obj.get("bvar") is Some(k) {
    @kernel.Expr::bvar(self.as_nat(k))
  } else if obj.get("sort") is Some(u) {
    @kernel.Expr::sort(self.get_level(self.as_nat(u)))
  } else if obj.get("const") is Some(c) {
    let c = self.as_obj(c)
    let us = self
      .as_arr(self.field(c, "us"))
      .map(j => self.get_level(self.as_nat(j)))
    @kernel.Expr::const_(self.name_field(c, "name"), us)
  } else if obj.get("app") is Some(a) {
    let a = self.as_obj(a)
    @kernel.Expr::app(self.expr_field(a, "fn"), self.expr_field(a, "arg"))
  } else if obj.get("lam") is Some(b) {
    let b = self.as_obj(b)
    @kernel.Expr::lam(
      self.name_field(b, "name"),
      self.expr_field(b, "type"),
      self.expr_field(b, "body"),
      bi=self.binder_info(b),
    )
  } else if obj.get("forallE") is Some(b) {
    let b = self.as_obj(b)
    @kernel.Expr::pi(
      self.name_field(b, "name"),
      self.expr_field(b, "type"),
      self.expr_field(b, "body"),
      bi=self.binder_info(b),
    )
  } else if obj.get("letE") is Some(b) {
    let b = self.as_obj(b)
    @kernel.Expr::let_(
      self.name_field(b, "name"),
      self.expr_field(b, "type"),
      self.expr_field(b, "value"),
      self.expr_field(b, "body"),
      nondep=self.bool_field(b, "nondep"),
    )
  } else if obj.get("proj") is Some(p) {
    let p = self.as_obj(p)
    @kernel.Expr::proj(
      self.name_field(p, "typeName"),
      self.nat_field(p, "idx"),
      self.expr_field(p, "struct"),
    )
  } else if obj.get("natVal") is Some(v) {
    let s = self.as_str(v)
    if s.is_empty() || !s.iter().all(c => c >= '0' && c <= '9') {
      raise self.fail("malformed natVal literal")
    }
    let n = @string.parse_bigint(s) catch {
      _ => raise self.fail("malformed natVal literal")
    }
    @kernel.Expr::nat_lit(n)
  } else if obj.get("strVal") is Some(v) {
    @kernel.Expr::str_lit(self.as_str(v))
  } else if obj.get("byteArrayVal") is Some(v) {
    @kernel.Expr::lit(ByteArrayVal(self.parse_hex(self.as_str(v))))
  } else if obj.get("mdata") is Some(m) {
    // The metadata values are not needed for checking.
    let m = self.as_obj(m)
    @kernel.Expr::mdata({ entries: [], }, self.expr_field(m, "expr"))
  } else {
    raise self.fail("unknown expression record")
  }
  self.exprs.push(e)
}

// ---------------------------------------------------------------------------
// Declarations

///|
fn Parser::constant_val(
  self : Parser,
  obj : Map[String, Json],
) -> @kernel.ConstantVal raise ExportError {
  {
    name: self.name_field(obj, "name"),
    lparams: self.names_field(obj, "levelParams"),
    type_: self.expr_field(obj, "type"),
  }
}

///|
fn Parser::hints(
  self : Parser,
  j : Json,
) -> @kernel.ReducibilityHints raise ExportError {
  match j {
    String("opaque") => Opaque
    String("abbrev") => Abbrev
    String(_) => raise self.fail("malformed hints field")
    _ => {
      let o = self.as_obj(j)
      Regular(self.nat_field(o, "regular"))
    }
  }
}

///|
fn Parser::read_decl(
  self : Parser,
  key : String,
  d : Map[String, Json],
) -> Unit raise ExportError {
  match key {
    "axiom" =>
      self.add_const(
        AxiomInfo({
          cv: self.constant_val(d),
          is_unsafe: self.bool_field(d, "isUnsafe"),
        }),
      )
    "def" => {
      let safety : @kernel.DefinitionSafety = match
        self.as_str(self.field(d, "safety")) {
        "unsafe" => Unsafe
        "safe" => Safe
        "partial" => Partial
        s => raise self.fail("Unknown safety parameter: \{s}")
      }
      self.add_const(
        DefnInfo({
          cv: self.constant_val(d),
          value: self.expr_field(d, "value"),
          hints: self.hints(self.field(d, "hints")),
          safety,
          all: self.names_field(d, "all"),
        }),
      )
    }
    "thm" =>
      self.add_const(
        ThmInfo({
          cv: self.constant_val(d),
          value: self.expr_field(d, "value"),
          all: self.names_field(d, "all"),
        }),
      )
    "opaque" =>
      self.add_const(
        OpaqueInfo({
          cv: self.constant_val(d),
          value: self.expr_field(d, "value"),
          is_unsafe: self.bool_field(d, "isUnsafe"),
          all: self.names_field(d, "all"),
        }),
      )
    "quot" => {
      let kind : @kernel.QuotKind = match self.as_str(self.field(d, "kind")) {
        "type" => Type
        "ctor" => Ctor
        "lift" => Lift
        "ind" => Ind
        s => raise self.fail("unknown quot kind: \{s}")
      }
      self.add_const(QuotInfo({ cv: self.constant_val(d), kind, }))
    }
    "inductive" => self.read_inductive(d)
    _ => raise self.fail("unknown key '\{key}'")
  }
}

///|
fn Parser::read_inductive(
  self : Parser,
  d : Map[String, Json],
) -> Unit raise ExportError {
  let recs = self
    .as_arr(self.field_alt(d, "recs", "recursorVals"))
    .map(j => self.read_rec(self.as_obj(j)))
  for j in self.as_arr(self.field_alt(d, "types", "inductiveVals")) {
    self.add_const(InductInfo(self.read_induct_type(self.as_obj(j), recs)))
  }
  for j in self.as_arr(self.field_alt(d, "ctors", "constructorVals")) {
    let c = self.as_obj(j)
    self.add_const(
      CtorInfo({
        cv: self.constant_val(c),
        induct: self.name_field(c, "induct"),
        cidx: self.nat_field(c, "cidx"),
        num_params: self.nat_field(c, "numParams"),
        num_fields: self.nat_field(c, "numFields"),
        is_unsafe: self.bool_field(c, "isUnsafe"),
      }),
    )
  }
  for r in recs {
    self.add_const(RecInfo(r))
  }
}

///|
fn Parser::read_rec(
  self : Parser,
  r : Map[String, Json],
) -> @kernel.RecursorVal raise ExportError {
  let rules = self
    .as_arr(self.field(r, "rules"))
    .map(j => {
      let rule = self.as_obj(j)
      @kernel.RecursorRule::{
        ctor: self.name_field(rule, "ctor"),
        nfields: self.nat_field(rule, "nfields"),
        rhs: self.expr_field(rule, "rhs"),
      }
    })
  {
    cv: self.constant_val(r),
    all: self.names_field(r, "all"),
    num_params: self.nat_field(r, "numParams"),
    num_indices: self.nat_field(r, "numIndices"),
    num_motives: self.nat_field(r, "numMotives"),
    num_minors: self.nat_field(r, "numMinors"),
    rules,
    k: self.bool_field(r, "k"),
    is_unsafe: self.bool_field(r, "isUnsafe"),
  }
}

///|
fn Parser::read_induct_type(
  self : Parser,
  t : Map[String, Json],
  recs : Array[@kernel.RecursorVal],
) -> @kernel.InductiveVal raise ExportError {
  let cv = self.constant_val(t)
  let ctors = self.names_field(t, "ctors")
  let num_indices = self.nat_field(t, "numIndices")
  let is_rec = self.bool_field(t, "isRec")
  let base : @kernel.InductiveVal = {
    cv,
    num_params: self.nat_field(t, "numParams"),
    num_indices,
    all: self.names_field(t, "all"),
    ctors,
    num_nested: self.nat_field(t, "numNested"),
    is_rec,
    is_unsafe: self.bool_field(t, "isUnsafe"),
    is_impredicative: false,
    is_k: false,
    has_projections: false,
    has_eta: false,
    has_large_elim: false,
  }
  if t.contains("isK") {
    {
      ..base,
      is_impredicative: self.bool_field(t, "isImpredicative"),
      is_k: self.bool_field(t, "isK"),
      has_projections: self.bool_field(t, "hasProjections"),
      has_eta: self.bool_field(t, "hasEta"),
      has_large_elim: self.bool_field(t, "hasLargeElim"),
    }
  } else {
    derive_flags(base, recs)
  }
}

///|
/// Flags for a format 3.x inductive, which predates them. The recursor says
/// whether the type eliminates into every universe (it has an extra universe
/// parameter) and whether it is K-like; small elimination means the type is
/// impredicative; and structure-like types (one constructor, no indices, not
/// recursive) get projections and eta unless they are impredicative.
fn derive_flags(
  v : @kernel.InductiveVal,
  recs : Array[@kernel.RecursorVal],
) -> @kernel.InductiveVal {
  let rec_name = v.cv.name.str("rec")
  let rec_val = recs.search_by(r => r.cv.name == rec_name).map(i => recs[i])
  let (has_large_elim, is_k) = match rec_val {
    Some(r) => (r.cv.lparams.length() > v.cv.lparams.length(), r.k)
    None => (true, false)
  }
  let is_impredicative = !has_large_elim
  let structure_like = v.ctors.length() == 1 && v.num_indices == 0 && !v.is_rec
  let has_projections = structure_like && !is_impredicative
  {
    ..v,
    is_impredicative,
    is_k,
    has_projections,
    has_eta: has_projections,
    has_large_elim,
  }
}

// ---------------------------------------------------------------------------
// Lines

///|
/// Apply one line of the export.
pub fn Parser::feed_line(
  self : Parser,
  line : StringView,
) -> Unit raise ExportError {
  self.line_no += 1
  let json = @json.parse(line) catch {
    e => raise self.fail("invalid JSON: \{e}")
  }
  let obj = self.as_obj(json)
  let first = self.line_no == 1
  if obj.get("meta") is Some(m) {
    if !first {
      raise self.fail("the `meta` header may only be the first line")
    }
    self.format_version = if m
      is Object({ "format": Object({ "version": String(v), .. }), .. }) {
      Some(v)
    } else {
      None
    }
    return
  }
  if first {
    raise self.fail("the first line must be the `meta` header")
  }
  if obj.contains("in") {
    self.read_name(obj)
  } else if obj.contains("il") {
    self.read_level(obj)
  } else if obj.contains("ie") {
    self.read_expr(obj)
  } else if obj.length() == 1 {
    for key, d in obj {
      match d {
        // Format 3.0 lists a mutual group of definitions as an array.
        Array(ds) =>
          for d in ds {
            self.read_decl(key, self.as_obj(d))
          }
        _ => self.read_decl(key, self.as_obj(d))
      }
    }
  } else {
    raise self.fail("unknown record")
  }
}

///|
pub fn Parser::finish(self : Parser) -> ExportedEnv {
  {
    constants: self.constants,
    order: self.order,
    format_version: self.format_version,
  }
}

///|
/// Parse a whole export file.
pub fn parse_export(text : StringView) -> ExportedEnv raise ExportError {
  let p = Parser::new()
  for line in text.split("\n") {
    if line.length() > 0 {
      p.feed_line(line)
    } else {
      // Blank lines still count, so that error line numbers match the file.
      p.line_no += 1
    }
  }
  p.finish()
}

///|
/// Feed raw bytes of an export, in chunks of any size; complete lines are
/// applied as they arrive. Call `end_input` after the last chunk.
pub fn Parser::feed_chunk(
  self : Parser,
  chunk : ArrayView[Byte],
) -> Unit raise ExportError {
  let mut start = 0
  for i in 0..<chunk.length() {
    if chunk[i] == b'\n' {
      if self.carry.is_empty() {
        self.feed_line_bytes(chunk[start:i])
      } else {
        self.carry.append(chunk[start:i])
        let line = self.carry[:]
        self.feed_line_bytes(line)
        self.carry.clear()
      }
      start = i + 1
    }
  }
  self.carry.append(chunk[start:])
}

///|
/// Apply the last line, if no newline ended it.
pub fn Parser::end_input(self : Parser) -> Unit raise ExportError {
  if !self.carry.is_empty() {
    let line = self.carry[:]
    self.feed_line_bytes(line)
    self.carry.clear()
  }
}

///|
fn Parser::feed_line_bytes(
  self : Parser,
  line : ArrayView[Byte],
) -> Unit raise ExportError {
  if line.length() == 0 {
    self.line_no += 1
    return
  }
  let s = @utf8.decode(Bytes::from_array(line)) catch {
    _ => {
      self.line_no += 1
      raise self.fail("string is not valid UTF-8")
    }
  }
  self.feed_line(s)
}
