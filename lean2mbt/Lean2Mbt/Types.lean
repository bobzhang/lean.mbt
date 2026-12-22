import Lean2Mbt.Emit

/-! # Types at the boundary

A translated function works on runtime objects. Its public wrapper takes and returns ordinary
MoonBit values instead, and this file works out the conversions from the Lean types.

A type that carries a proof, such as `Fin n` or a structure with an invariant, is allowed only
in results. As an argument it would let a MoonBit caller claim something nobody has proved, so
the translation is refused. -/

open Lean Meta Lean.IR Lean.Compiler.LCNF

namespace Lean2Mbt

/-- How a Lean type appears in MoonBit. `enc` and `dec` map a MoonBit expression to one that
converts it to and from the representation `rep`. -/
structure Ty where
  mbt : String
  rep : IRType
  enc : String → String
  dec : String → String

instance : Inhabited Ty := ⟨{ mbt := "", rep := .erased, enc := id, dec := id }⟩

/-- The conversions to and from a boxed value, as stored in lists, arrays and type parameters. -/
def Ty.encBoxed (t : Ty) (e : String) : Except String String := do
  if t.rep.isScalar then return s!"@rt.box_{← suffix t.rep}({t.enc e})" else return t.enc e

def Ty.decBoxed (t : Ty) (e : String) : Except String String := do
  if t.rep.isScalar then return t.dec s!"@rt.unbox_{← suffix t.rep}({e})" else return t.dec e

structure TypesState where
  /-- MoonBit types by the Lean type they translate. -/
  known : Array (Lean.Expr × Ty) := #[]
  names : Std.HashSet String := {}
  /-- The definitions of the types and their conversions. -/
  lines : Array String := #[]
  /-- Whether the conversions of recursive types limit their depth (`--limit-depth`). -/
  limited : Bool := false

abbrev TypesM := StateRefT TypesState MetaM

def liftE {α : Type} (x : Except String α) : TypesM α := ofExcept x

def scalarTy (mbt : String) (rep : IRType) : Ty := { mbt, rep, enc := id, dec := id }

/-- Words that MoonBit rejects as the name of a function, parameter or field, or warns about
because it may reject them later. -/
def reserved : Std.HashSet String := .ofList <| " ".intercalate [
  "and as async break catch const continue declare defer derive else enum enumview errdefer",
  "extend extenum extern false fn for guard if impl import in init is let letrec lexmatch",
  "lexscan loop main match mut nobreak nocancel noraise priv proof_assert proof_let pub raise",
  "readonly return struct suberror test throw trait true try type using var where while with",
  "abstract alias assert atomic await define do downcast dyn final finally include inherit isnot",
  "lazy local macro member method mixin module move namespace override package protected recur ref",
  "resume static super typealias typeof unsafe upcast use virtual void volatile yield"]
  |>.splitOn " "

/-- Types that MoonBit does not allow to redefine, and others that the generated code uses. -/
def reservedTypes : Std.HashSet String := .ofList <| " ".intercalate [
  "Bool Byte Bytes BytesView Char Double Error FixedArray Float FuncRef Int Int16 Int32 Int64",
  "Option ReadOnlyArray Self String StringView UInt UInt16 UInt32 UInt64 Unit V128",
  "Array BigInt CallError Debug Eq Repr Result"]
  |>.splitOn " "

/-- `base`, or `base` with a number if that name is taken. -/
partial def fresh (used : Std.HashSet String) (base : String) (i : Nat := 2) : String :=
  if !used.contains base then base
  else if used.contains s!"{base}{i}" then fresh used base (i + 1)
  else s!"{base}{i}"

/-- `insertionSort` → `insertion_sort`. The result has no uppercase letters. -/
def snake (n : Name) : String := Id.run do
  let s := match n.eraseMacroScopes with | .str _ s => s | n => n.toString
  let mut r := ""
  let mut prevLower := false
  for c in s.toList do
    if c.isUpper then
      if prevLower then r := r.push '_'
      r := r.push c.toLower
    else if c.isAlphanum || c == '_' then r := r.push c
    prevLower := c.isLower || c.isDigit
  if r.all (· == '_') || !(r.front.isAlpha || r.front == '_') then r := "x" ++ r
  return if reserved.contains r then r ++ "_" else r

def pascal (n : Name) : String :=
  let s := match n.eraseMacroScopes with | .str _ s => s | n => n.toString
  let s := String.ofList (s.toList.filter Char.isAlphanum)
  if s.isEmpty then "T" else if s.front.isAlpha then s.capitalize else "T" ++ s

/-- The part of a MoonBit type that can be used in a name. -/
def tag (mbt : String) : String := String.ofList (mbt.toList.filter Char.isAlphanum)

/-- How the runtime calls the errors of a call. -/
def raiseMark (raises : Bool) : String := if raises then " raise @rt.CallError" else ""

/-- Whether values of a type can contain others of the same type. -/
def isRecursive (info : InductiveVal) : Bool := info.isRec || info.isNested || info.all.length > 1

mutual

partial def toTy (type : Lean.Expr) : TypesM Ty := do
  let type ← instantiateMVars type
  let type ← whnfR type
  if type.hasFVar then throwError "the type `{type}` depends on a value"
  for (t, ty) in (← get).known do
    -- The same type can be written with different levels or abbreviations.
    if ← withReducible (isDefEq t type) then return ty
  let builtin (t : Ty) := pure t
  match type.getAppFnArgs with
  | (``Nat, _) => builtin { mbt := "BigInt", rep := .tobject, enc := (s!"@rt.nat_in({·})"), dec := (s!"@rt.to_big({·})") }
  | (``Int, _) => builtin { mbt := "BigInt", rep := .tobject, enc := (s!"@rt.norm({·})"), dec := (s!"@rt.to_big({·})") }
  | (``Bool, _) => builtin { mbt := "Bool", rep := .uint8, enc := (s!"@rt.bool({·})"), dec := (s!"({·} != b'\\x00')") }
  | (``UInt8, _) => builtin (scalarTy "Byte" .uint8)
  | (``UInt16, _) => builtin (scalarTy "UInt16" .uint16)
  | (``UInt32, _) => builtin (scalarTy "UInt" .uint32)
  | (``UInt64, _) => builtin (scalarTy "UInt64" .uint64)
  | (``USize, _) => builtin (scalarTy "UInt64" .usize)
  | (``Int8, _) => builtin (signed "Int32" "i8" .uint8)
  | (``Int16, _) => builtin (signed "Int16" "i16" .uint16)
  | (``Int32, _) => builtin (signed "Int32" "i32" .uint32)
  | (``Int64, _) => builtin (signed "Int64" "i64" .uint64)
  | (``ISize, _) => builtin (signed "Int64" "i64" .usize)
  | (``Float, _) => builtin (scalarTy "Double" .float)
  | (``Char, _) => builtin { mbt := "Char", rep := .uint32, enc := (s!"@rt.char_in({·})"), dec := (s!"@rt.char_out({·})") }
  | (``String, _) => builtin { mbt := "String", rep := .object, enc := (s!"@rt.string_in({·})"), dec := (s!"@rt.to_string({·})") }
  | (``ByteArray, _) => builtin { mbt := "Bytes", rep := .object, enc := (s!"@rt.bytes_in({·})"), dec := (s!"@rt.bytes_out({·})") }
  | (``FloatArray, _) => container (← toTy (mkConst ``Float)) "Array[" "]" "array_in" "array_out" .object
  | (``List, #[a]) => container (← toTy a) "Array[" "]" "list_in" "list_out" .tobject
  | (``Array, #[a]) => container (← toTy a) "Array[" "]" "array_in" "array_out" .object
  | (``Option, #[a]) => container (← toTy a) "" "?" "option_in" "option_out" .tobject
  | (``Prod, #[a, b]) =>
    let a ← toTy a
    let b ← toTy b
    let (ea, eb) := (← liftE (a.encBoxed "p.0"), ← liftE (b.encBoxed "p.1"))
    let (da, db) := (← liftE (a.decBoxed "@rt.proj(p, 0)"), ← liftE (b.decBoxed "@rt.proj(p, 1)"))
    return {
      mbt := s!"({a.mbt}, {b.mbt})", rep := .object
      enc := fun e => s!"\{ let p = {e}; @rt.ctor(0, [{ea}, {eb}], 0) }"
      dec := fun e => s!"\{ let p = {e}; ({da}, {db}) }" }
  | (``Except, #[a, b]) =>
    let a ← toTy a
    let b ← toTy b
    let (ea, eb) := (← liftE (a.encBoxed "x"), ← liftE (b.encBoxed "x"))
    let (da, db) := (← liftE (a.decBoxed "x"), ← liftE (b.decBoxed "x"))
    return {
      mbt := s!"Result[{b.mbt}, {a.mbt}]", rep := .object
      enc := fun e => s!"@rt.result_in({e}, x => {eb}, x => {ea})"
      dec := fun e => s!"@rt.result_out({e}, x => {db}, x => {da})" }
  | (``Subtype, #[a, _]) =>
    toTy a
  | (``Fin, _) =>
    toTy (mkConst ``Nat)
  | (n, args) =>
    match (← getEnv).find? n with
    | some (.inductInfo info) => userTy type info args
    | _ => throwError "the type `{type}` has no MoonBit counterpart yet"
where
  signed (mbt fn : String) (rep : IRType) : Ty :=
    { mbt, rep, enc := (s!"@rt.{fn}_in({·})"), dec := (s!"@rt.{fn}_out({·})") }
  container (a : Ty) (before after inFn outFn : String) (rep : IRType) : TypesM Ty := do
    let ea ← liftE (a.encBoxed "x")
    let da ← liftE (a.decBoxed "x")
    return {
      mbt := s!"{before}{a.mbt}{after}", rep
      enc := fun e => s!"@rt.{inFn}({e}, x => {ea})"
      dec := fun e => s!"@rt.{outFn}({e}, x => {da})" }

/-- A structure or inductive type of the user: a MoonBit struct or enum. -/
partial def userTy (type : Lean.Expr) (info : InductiveVal) (args : Array Lean.Expr) : TypesM Ty := do
  if info.numIndices != 0 then throwError "`{type}` is an indexed family"
  if info.isUnsafe || (← isProp type) || (← inferType type).isProp then
    throwError "`{type}` has no values at run time"
  if (``Monad).isPrefixOf info.name || isClass (← getEnv) info.name then
    throwError "`{type}` is a type class; translate an instance of the function instead"
  let levels := type.getAppFn.constLevels!
  let mut name := pascal info.name
  for a in args do name := name ++ (← argTag a)
  if reservedTypes.contains name then name := "Lean" ++ name
  if (← get).names.contains name then throwError "two types would both be called `{name}`"
  let rep ← match ← hasTrivialImpureStructure? info.name with
    | some t =>
      -- Represented by its only relevant field.
      let c ← getConstInfoCtor t.ctorName
      let fields ← ctorFields c levels args
      match fields[t.fieldIdx]? with
      | some (some f) => pure (← toTy f.2).rep
      -- The field is a proof only for these universe levels, so it still has a representation.
      | some none => pure (toIRType (← toImpureType (← toMonoType (← toLCNFType type))))
      | none => throwError "unexpected layout of `{type}`"
    | none => pure (toIRType (← nameToImpureType info.name))
  let (encName, decName) := (s!"encode_{name}", s!"decode_{name}")
  let isStruct := info.ctors.length == 1 && !info.isRec
  let ty : Ty := {
    mbt := name, rep
    enc := (s!"{encName}({·})"), dec := (s!"{decName}({·})") }
  -- Recursive occurrences find the type here.
  modify fun s => { s with known := s.known.push (type, ty), names := s.names.insert name }
  let repName ← liftE (typeName rep)
  let mut decl := #["///|", s!"pub(all) {if isStruct then "struct" else "enum"} {name} \{"]
  -- What one call needs is measured, as in `limitDepth`.
  let weight ← do
    if !(← get).limited || !isRecursive info then pure none
    else
      let sizes ← info.ctors.mapM fun c => return (← getConstInfoCtor c).numFields
      pure (some (20 + 4 * sizes.foldl (· + ·) 0))
  let encRaise := raiseMark (weight.isSome || (← canBeInvalid type))
  let mut encs := #["///|", s!"fn {encName}(v : {name}) -> {repName}{encRaise} \{"]
  let mut decs := #["///|", s!"fn {decName}(o : {repName}) -> {name}{raiseMark (← canBeTooDeep type)} \{"]
  if let some w := weight then
    encs := encs ++ #[s!"  @rt.enter({w})", "  let result = match v {"]
    decs := decs ++ #[s!"  @rt.enter({w})", "  let result ="]
  else encs := encs.push "  match v {"
  let scrutinee := match rep with
    | .uint8 | .uint16 => "o.to_int()"
    | .uint32 => "o.reinterpret_as_int()"
    | _ => "@rt.tag(o)"
  let trivial := (← hasTrivialImpureStructure? info.name).isSome
  unless isStruct do decs := decs.push s!"  match {scrutinee} \{"
  let mut variants : Std.HashSet String := {}
  for h : ci in [0:info.ctors.length] do
    let c ← getConstInfoCtor info.ctors[ci]
    let fields ← ctorFields c levels args
    -- `v`, `o` and `r` are variables of the conversions.
    let mut used : Std.HashSet String := .ofList ["v", "o", "r"]
    let mut names : Array String := #[]
    for f in fields do
      let n := match f with | some (n, _) => fresh used (snake n) | none => "_"
      used := used.insert n
      names := names.push n
    let mut tys : Array (Option Ty) := #[]
    for f in fields do
      let t ← f.mapM fun (_, t) => toTy t
      tys := tys.push t
    let shown := (names.zip tys).filterMap fun (n, t) => t.map (n, ·)
    let cname := fresh variants (pascal c.name)
    variants := variants.insert cname
    let binders := commas (shown.map fun (n, _) => s!"{n}~")
    let pat := if isStruct then s!"\{ {", ".intercalate (shown.map (·.1)).toList} }"
      else if shown.isEmpty then cname else s!"{cname}({binders})"
    if isStruct then
      for (n, t) in shown do decl := decl.push s!"  {n} : {t.mbt}"
    else
      let fs := commas (shown.map fun (n, t) => s!"{n}~ : {t.mbt}")
      decl := decl.push (if shown.isEmpty then s!"  {cname}" else s!"  {cname}({fs})")
    let pat := if isStruct && shown.isEmpty then "_" else pat
    -- Encoding and decoding of the fields, by the layout the compiler chose.
    let mut inits : Array String := #[]
    if trivial then
      if let some (n, t) := shown[0]? then
        encs := encs.push s!"    {pat} => {t.enc n}"
        decs := decs.push s!"  \{ {n}: {t.dec "o"} }"
      else
        encs := encs.push s!"    {pat} => {← liftE (defaultValue rep)}"
        decs := decs ++ #["  let _ = o", s!"  {name}::\{  }"]
    else
      let layout ← getCtorLayout c.name
      let ci' := layout.ctorInfo
      let mut objs : Array String := .replicate ci'.size "@rt.erased"
      let mut sets : Array String := #[]
      let scalarBase := ci'.size + ci'.usize
      for h : i in [0:fields.size] do
        let some (some t) := tys[i]? | continue
        let n := names[i]!
        let sep := if isStruct then ": " else "="
        match layout.fieldInfo[i]! with
        | .object k _ =>
          objs := objs.set! k (← liftE (t.encBoxed n))
          inits := inits.push s!"{n}{sep}{← liftE (t.decBoxed s!"@rt.proj(o, {k})")}"
        | .usize k =>
          sets := sets.push s!"@rt.sset_u64(r, {k}, 0, {t.enc n})"
          inits := inits.push s!"{n}{sep}{t.dec s!"@rt.sget_u64(o, {k}, 0)"}"
        | .scalar _ off _ =>
          let s ← liftE (suffix t.rep)
          sets := sets.push s!"@rt.sset_{s}(r, {scalarBase}, {off}, {t.enc n})"
          inits := inits.push s!"{n}{sep}{t.dec s!"@rt.sget_{s}(o, {scalarBase}, {off})"}"
        | _ => throwError "unsupported layout of the constructor `{c.name}`"
      if ci'.isScalar then
        encs := encs.push s!"    {pat} => {← liftE (natLit ci'.cidx rep)}"
      else
        let make := s!"@rt.ctor({ci'.cidx}, [{commas objs}], {8 * ci'.usize + ci'.ssize})"
        if sets.isEmpty then encs := encs.push s!"    {pat} => {make}"
        else
          encs := encs ++ #[s!"    {pat} => \{", s!"      let r = {make}"]
            ++ sets.map ("      " ++ ·) ++ #["      r", "    }"]
      if isStruct then
        decs := if shown.isEmpty then decs ++ #["  let _ = o", s!"  {name}::\{  }"]
          else decs.push s!"  \{ {commas inits} }"
      else
        let p := if ci + 1 == info.ctors.length then "_" else toString ci'.cidx
        -- Another type may have a constructor with the same name.
        let value := if inits.isEmpty then s!"{name}::{cname}" else s!"{name}::{cname}({commas inits})"
        decs := decs.push s!"    {p} => {value}"
  decl := decl ++ #["} derive(Eq, Debug)", ""]
  encs := encs.push "  }"
  unless isStruct do decs := decs.push "  }"
  if let some w := weight then
    encs := encs ++ #[s!"  @rt.leave({w})", "  result"]
    decs := decs ++ #[s!"  @rt.leave({w})", "  result"]
  encs := encs ++ #["}", ""]
  decs := decs ++ #["}", ""]
  modify fun s => { s with lines := s.lines ++ decl ++ encs ++ decs }
  return ty

/-- Whether `p` holds for `type` or for the type of one of its fields, the fields of these, and so
on. -/
partial def anyInside (p : Lean.Expr → Bool) (type : Lean.Expr) :
    StateRefT (Array Lean.Expr) TypesM Bool := do
  let type ← whnfR (← instantiateMVars type)
  if (← get).contains type then return false
  modify (·.push type)
  if p type then return true
  match type.getAppFnArgs with
  | (``Subtype, #[a, _]) => anyInside p a
  | (n, args) =>
    if isRuntimeBuiltinType n && args.isEmpty then return false
    let some (.inductInfo info) := (← getEnv).find? n | return false
    for c in info.ctors do
      for f in ← ctorFields (← getConstInfoCtor c) type.getAppFn.constLevels! (args.extract 0 info.numParams) do
        if let some (_, t) := f then
          if ← anyInside p t then return true
    return false

/-- Whether MoonBit has values for `type` that Lean does not have. -/
partial def canBeInvalid (type : Lean.Expr) : TypesM Bool :=
  (anyInside (fun t => [``Nat, ``Int8, ``Char, ``String].any t.isConstOf) type).run' #[]

/-- Whether the conversion of a value can go deep into it. -/
partial def canBeTooDeep (type : Lean.Expr) : TypesM Bool := do
  if !(← get).limited then return false
  let env ← getEnv
  let isDeep (t : Lean.Expr) := match t.getAppFn.constName?.bind env.find? with
    -- Lists are converted in a loop.
    | some (.inductInfo info) => info.name != ``List && isRecursive info
    | _ => false
  (anyInside isDeep type).run' #[]

/-- What a parameter of a type adds to its name. Propositions, predicates and proofs add nothing,
and a value has to be a literal or a constant. -/
partial def argTag (a : Lean.Expr) : TypesM String := do
  let a ← instantiateMVars a
  if a.hasFVar then throwError "the type parameter `{a}` depends on a value"
  let ta ← inferType a
  if (← isProp ta) || (← forallTelescopeReducing ta fun _ b => return b.isProp) then return ""
  if (← whnf ta).isSort then return tag (← toTy a).mbt
  if let some n := a.nat? <|> a.rawNatLit? then return toString n
  if let .const c _ := a then
    if (← getEnv).find? c matches some (.ctorInfo _) then return pascal c
  throwError "the type parameter `{a}` has no MoonBit counterpart yet"

/-- The names and types of the fields of a constructor, `none` for a proof. `levels` and `args`
are those of the inductive type. The levels matter: a field in `Sort u` is a proof if `u` is 0. -/
partial def ctorFields (c : ConstructorVal) (levels : List Level) (args : Array Lean.Expr) :
    TypesM (Array (Option (Name × Lean.Expr))) := do
  let type ← Meta.instantiateForall (c.type.instantiateLevelParams c.levelParams levels) args
  forallTelescopeReducing type fun xs _ => xs.mapM fun x => do
    let t ← inferType x
    if ← isProp t then return none
    return some (← x.fvarId!.getUserName, t)

end

/-- Why a type can not be the type of an argument: the proof that a value of it carries.
`visited` holds the types that are being checked already, further out. -/
partial def proofInside? (type : Lean.Expr) (visited : Array Lean.Expr := #[]) :
    TypesM (Option String) := do
  let type ← whnfR (← instantiateMVars type)
  if visited.contains type then return none
  match type.getAppFnArgs with
  | (``Subtype, _) => return some s!"`{← ppExpr type}` carries a proof"
  | (``Fin, _) => return some "`Fin` carries a proof"
  | (n, args) =>
    -- `char_in` checks at run time what the proof in a `Char` says.
    if n == ``Char || (isRuntimeBuiltinType n && args.isEmpty) then return none
    let some (.inductInfo info) := (← getEnv).find? n | return none
    for c in info.ctors do
      for f in ← ctorFields (← getConstInfoCtor c) type.getAppFn.constLevels! (args.extract 0 info.numParams) do
        let some (_, t) := f | return some s!"`{← ppExpr type}` has a field that is a proof"
        if let some why ← proofInside? t (visited.push type) then return why
    return none

/-- The public wrapper of a translated function. -/
def wrapper (c : Collected) (root : Name) (d : Decl) : TypesM (Array String) := do
  let info ← getConstInfo root
  if !info.levelParams.isEmpty then
    throwError "{root} is polymorphic; define an instance of it for a specific type"
  forallBoundedTelescope info.type d.params.size fun xs result => do
    if xs.size != d.params.size then throwError "{root}: unexpected number of parameters"
    let mut used : Std.HashSet String := {}
    let mut params := #[]
    let mut args := #[]
    let mut raises := c.raises.contains root
    for x in xs, p in d.params do
      let t ← inferType x
      if ← isProp t then
        throwError "{root} takes a proof of `{t}`, which a MoonBit caller can not give"
      if (← whnf t).isForall then throwError "{root} takes a function, which is not supported yet"
      if t.isSort then throwError "{root} takes a type; define an instance of it for a specific type"
      let ty ← toTy t
      if let some why ← proofInside? t then
        throwError "{root}: the argument type `{t}` is refused because {why}"
      unless ← sameRep ty.rep p.ty do
        throwError "{root}: unexpected representation of `{t}`: {repr p.ty}"
      let n := fresh used (snake (← x.fvarId!.getUserName))
      used := used.insert n
      params := params.push s!"{n} : {ty.mbt}"
      args := args.push (ty.enc n)
      raises := raises || (← canBeInvalid t) || (← canBeTooDeep t)
    if (← whnf result).isForall then throwError "{root} returns a function, which is not supported yet"
    let ty ← toTy result
    unless ← sameRep ty.rep d.resultType do
      throwError "{root}: unexpected representation of `{result}`: {repr d.resultType}"
    let ctx := { c, self := root, params := d.params, resultType := d.resultType }
    let (callStr, _) ← liftE (((call root args).run ctx).run {})
    let doc := (← findDocString? (← getEnv) root).toArray.flatMap fun s =>
      (s.trimAscii.toString.splitOn "\n").toArray.map (s!"/// {·}")
    let deep := c.raises.contains root || (← canBeTooDeep result) || (← xs.anyM fun x => do canBeTooDeep (← inferType x))
    let body := #[s!"  let result = {callStr}", s!"  {ty.dec "result"}"]
    let body := if deep then #["  @rt.limited(() => {"] ++ body.map ("  " ++ ·) ++ #["  })"] else body
    return #["///|"] ++ doc ++ #[s!"pub fn {snake root}({commas params}) -> {ty.mbt}{raiseMark (raises || deep)} \{"]
      ++ body ++ #["}", ""]
where
  /-- Whether two IR types are the same MoonBit type. -/
  sameRep (a b : IRType) : TypesM Bool := return a == b || (!a.isScalar && !b.isScalar)

end Lean2Mbt
