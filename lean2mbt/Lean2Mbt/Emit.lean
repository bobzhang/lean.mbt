import Lean2Mbt.Version

/-! # Lean IR → MoonBit

The input is Lean's final intermediate form, after reference counts, borrowing and in-place
updates have been worked out. Each declaration becomes one MoonBit function that calls the
runtime in `runtime/`. The calling convention follows `Lean/Compiler/LCNF/EmitC.lean`:

- `void` parameters are dropped everywhere, `erased` ones only in calls to externs;
- an extern is called by its C name, which is the name of its implementation in the runtime;
- a declaration without parameters is a global constant, evaluated once and made persistent.
  One that the compiler extracted from a function is evaluated when it is first used, and so
  is one that depends on itself through externs, because MoonBit rejects such a cycle.

Bodies are emitted as statements that never fall through. A join point becomes the code after
a labelled loop that its jumps `break` out of, and a self tail call `continue`s the loop around
the whole body, so neither uses the stack. -/

open Lean Lean.IR

namespace Lean2Mbt

/-! ## Names and literals -/

/-! Names at the top level never collide, because the generated prefixes contain an uppercase
letter and the names of public functions, parameters and fields never do. -/

def fnName (n : Name) : String := n.mangle "leanFn_"

/-- The function that computes a constant. -/
def initName (n : Name) : String := n.mangle "leanInit_"

/-- The cell of a constant that is evaluated when it is first used. -/
def cellName (n : Name) : String := n.mangle "leanOnce_"

def varName (x : VarId) : String := s!"x_{x.idx}"

/-- A name for a comment. Lean allows line breaks in names. -/
def oneLineText (s : String) : String :=
  s.map fun c => if c.isAlphanum || c.toNat > 32 && c.toNat < 127 then c else ' '

def oneLine (n : Name) : String := oneLineText n.toString

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def quote (s : String) : String := Id.run do
  let mut r := "\""
  for c in s.toList do
    r := r ++ if c == '"' then "\\\"" else if c == '\\' then "\\\\"
      else if c.toNat < 32 || c.toNat ≥ 127 then s!"\\u\{{hex c.toNat}}"
      else c.toString
  return r ++ "\""

/-- The MoonBit type of an IR type. -/
def typeName : IRType → Except String String
  | .object | .tobject | .tagged | .erased => .ok "@rt.Obj"
  | .uint8 => .ok "Byte"
  | .uint16 => .ok "UInt16"
  | .uint32 => .ok "UInt"
  | .uint64 | .usize => .ok "UInt64"
  | .float => .ok "Double"
  | .float32 => .error "Float32 is not supported"
  | .void => .error "a value of type void was used"
  | .struct .. | .union .. => .error "unboxed structures are not supported"

/-- The suffix of the runtime functions for a scalar type. -/
def suffix : IRType → Except String String
  | .uint8 => .ok "u8"
  | .uint16 => .ok "u16"
  | .uint32 => .ok "u32"
  | .uint64 | .usize => .ok "u64"
  | .float => .ok "f64"
  | t => .error s!"not a supported scalar type: {repr t}"

def natLit (n : Nat) (ty : IRType) : Except String String :=
  match ty with
  | .uint8 =>
    let d := hex (n % 256)
    .ok s!"b'\\x{if d.length == 1 then "0" ++ d else d}'"
  | .uint16 => .ok s!"({n} : UInt16)"
  | .uint32 => .ok s!"{n}U"
  | .uint64 | .usize => .ok s!"{n}UL"
  | .float => .error "unexpected Float literal"
  | .object | .tobject | .tagged | .erased =>
    .ok <| if n < 2 ^ 31 then s!"@rt.box({n})"
      else if n < 2 ^ 63 then s!"@rt.scalar({n}L)"
      else s!"@rt.big_lit(\"{n}\")"
  | t => .error s!"literal of unsupported type {repr t}"

/-- A value for a variable that is always assigned before it is read. -/
def defaultValue (ty : IRType) : Except String String :=
  match ty with
  | .float => .ok "0.0"
  | ty => natLit 0 ty

/-! ## Collecting declarations -/

/-- What a call to a declaration without a Lean body refers to. -/
def externSymbol? : Decl → Option String
  | .extern _ _ _ ext =>
    match getExternEntryFor ext `c with
    | some (.standard _ s) => some s
    | _ => none
  | _ => none

/-- The function of the runtime that implements a C function. -/
def primitiveName (s : String) : String := if s.startsWith "lean_" then s else "c_" ++ s

partial def callees (b : FnBody) (acc : Array Name := #[]) : Array Name :=
  match b with
  | .vdecl _ _ e k =>
    callees k <| match e with
      | .fap c .. | .pap c .. => acc.push c
      | _ => acc
  | .jdecl _ _ v k => callees k (callees v acc)
  | .case _ _ _ alts => alts.foldl (fun acc a => callees a.body acc) acc
  | .ret _ | .jmp .. | .unreachable => acc
  | b => callees b.body acc

/-- The Lean functions that implement a C symbol, by symbol (`@[export]`). Some primitives of
`Init` are declared with `@[extern]` and defined in Lean in a later module. -/
def exportedFunctions (env : Environment) : Std.HashMap String Name := Id.run do
  let mut r := {}
  for i in [0:env.header.moduleNames.size] do
    for (f, sym) in exportAttr.ext.getModuleEntries env i do
      r := r.insert (sym.toString (escape := false)) f
  return r

structure Collected where
  decls : Std.HashMap Name Decl := {}
  /-- Callees before callers, except inside a recursive group. So a constant that is not part
  of one comes after the constants that its initializer reads. -/
  order : Array Decl := #[]
  /-- Externs that are implemented by a Lean function. -/
  impls : Std.HashMap Name Name := {}
  /-- What can not be translated, with a declaration that needs it. -/
  missing : Array String := #[]
  /-- Constants that are evaluated when they are first used. -/
  lazy : Std.HashSet Name := {}
  /-- Whether the depth of the recursion is limited (`--limit-depth`). If not, the next two are
  empty. -/
  limited : Bool := false
  /-- The functions that can be part of a recursion, with the stack that one call needs. -/
  weights : Std.HashMap Name Nat := {}
  /-- The functions that can raise an error, because they are or call one of these. -/
  raises : Std.HashSet Name := {}

/-- Whether `f` works on native Lean's representation of big numbers, which are byte arrays
there. In the runtime they are not, so `f` would misread them. -/
def onNativeNumbers (env : Environment) (f : Name) : Bool :=
  (env.getModuleIdxFor? f).any fun i => env.header.moduleNames[i.toNat]! == `Init.Data.Nat.BigRuntime

/-- Where the implementation of an extern comes from. -/
structure Externs where
  /-- The C names that the runtime implements. -/
  primitives : Std.HashSet String
  exported : Std.HashMap String Name

partial def collect (env : Environment) (externs : Externs) (root : Name)
    (user : Name) : StateM Collected Unit := do
  if (← get).decls.contains root then return
  let fail (msg : String) := modify fun s => { s with missing := s.missing.push <|
    if user == root then msg else s!"{msg} (used by {user})" }
  let some d := findEnvDecl env root
    | modify fun s => { s with decls := s.decls.insert root default }
      if env.contains root then fail s!"{root}: no compiled code"
      else fail s!"{root}: there is no such declaration"
  modify fun s => { s with decls := s.decls.insert root d }
  match d with
  | .extern .. =>
    match externSymbol? d with
    | some s =>
      if externs.primitives.contains s then return
      match externs.exported[s]? with
      | some f =>
        modify fun c => { c with impls := c.impls.insert root f }
        collect env externs f root
      | none => fail s!"{root}: the runtime has no {s}"
    | none => fail s!"{root}: no translatable implementation"
  | .fdecl (body := b) .. =>
    if onNativeNumbers env root then
      fail s!"{root}: it depends on how native Lean represents big numbers"
      return
    if (getInitFnNameFor? env root).isSome || (getBuiltinInitFnNameFor? env root).isSome then
      fail s!"{root}: [init] declarations are not supported"
    for c in callees b do collect env externs c root
    modify fun s => { s with order := s.order.push d }

/-! ## Constants -/

/-- Whether evaluating a body only builds data: it can neither fail nor take long. -/
def isPlainData : FnBody → Bool
  | .vdecl _ _ e k => (match e with | .ctor .. | .lit .. | .box .. | .pap .. => true | _ => false) && isPlainData k
  | .set _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k => isPlainData k
  | .ret _ => true
  | _ => false

/-- Whether `d` is a closed term that the compiler has moved out of a function. The function
may never use it, so it must not be evaluated before: it may panic or take forever. Lean only
records these terms for the module being compiled, so the name has to tell. -/
def isExtracted (d : Decl) : Bool :=
  match d with
  | .fdecl (.str _ s) ps _ body _ => ps.isEmpty && s.startsWith "_closed_" && !isPlainData body
  | _ => false

/-- Finds the constants that must be lazy. Besides the extracted terms these are the constants
in a recursive group, which is possible when an extern is implemented by a Lean function:
MoonBit does not allow a `let` at the top level to depend on itself, not even in a closure. -/
def findLazy (c : Collected) : Collected := Id.run do
  let successors (f : Name) : List Name :=
    match c.decls[f]? with
    | some (.fdecl (body := b) ..) => (callees b).toList
    | _ => c.impls[f]?.toList
  let mut lazy : Std.HashSet Name := {}
  for group in SCC.scc (c.order.toList.map (·.name)) successors do
    for f in group do
      let some d := c.decls[f]? | continue
      if d matches .fdecl .. && d.params.isEmpty && (group.length > 1 || isExtracted d) then
        lazy := lazy.insert f
  return { c with lazy }

/-! ## Limited depth

Every function that can be part of a recursion adds its weight to a counter, which the runtime
compares with a limit. The other functions need no counter: without a recursion there are only as
many of them on the stack as the program has. -/

def isSelfTailCall (self : Name) : FnBody → Bool
  | .vdecl x _ (.fap f ..) (.ret (.var y)) => x == y && f == self
  | _ => false

/-- The functions that a body calls, the ones it makes closures of, and whether it calls a
closure. A self tail call does not count, because it becomes a loop. -/
structure Uses where
  calls : Array Name := #[]
  closures : Array Name := #[]
  applies : Bool := false
  /-- The number of variables. -/
  size : Nat := 0

partial def uses (self : Name) (b : FnBody) (u : Uses := {}) : Uses :=
  if isSelfTailCall self b then { u with size := u.size + 1 } else
  match b with
  | .vdecl _ _ e k =>
    let u := { u with size := u.size + 1 }
    uses self k <| match e with
      | .fap c .. => { u with calls := u.calls.push c }
      | .pap c .. => { u with closures := u.closures.push c }
      | .ap .. => { u with applies := true }
      | _ => u
  | .jdecl _ ps v k => uses self k (uses self v { u with size := u.size + ps.size })
  | .case _ _ _ alts => alts.foldl (fun u a => uses self a.body u) u
  | .ret _ | .jmp .. | .unreachable => u
  | b => uses self b.body u

/-- The primitive that calls the closure of a thunk. -/
def thunkGet := "lean_thunk_get_own"

/-- Prepares `c` for a limited depth. -/
def limitDepth (c : Collected) : Collected := Id.run do
  let mut us : Std.HashMap Name Uses := {}
  let mut closures : Std.HashSet Name := {}
  for d in c.order do
    let .fdecl (body := b) .. := d | continue
    let u := uses d.name b { size := d.params.size }
    let getsThunk := u.calls.any fun f => (c.decls[f]?.bind externSymbol?) == some thunkGet
    let u := { u with applies := u.applies || getsThunk }
    us := us.insert d.name u
    closures := closures.insertMany u.closures
  for (f, impl) in c.impls do us := us.insert f { calls := #[impl] }
  -- Any closure may be the one that is called.
  let anyClosure := `_closure
  let successors (f : Name) : List Name :=
    if f == anyClosure then closures.toList
    else match us[f]? with
      | some u => (if u.applies then u.calls.push anyClosure else u.calls).toList
      | none => []
  let mut weights : Std.HashMap Name Nat := {}
  for group in SCC.scc (anyClosure :: c.order.toList.map (·.name)) successors do
    for f in group do
      if group.length > 1 || (successors f).contains f then
        if let some u := us[f]? then
          -- The constants are measured: what a call needs besides its variables, and what the
          -- runtime needs to call a closure.
          weights := weights.insert f (u.size + 10 + if closures.contains f then 40 else 0)
  -- Errors go from the callee to the caller, until nothing changes.
  let mut raises : Std.HashSet Name := .ofList (weights.toList.map (·.1))
  let mut changed := true
  while changed do
    changed := false
    for (f, u) in us do
      if !raises.contains f && (u.applies || u.calls.any raises.contains) then
        raises := raises.insert f
        changed := true
  -- A constant that can fail must not be evaluated before `main` starts.
  let mut lazy := c.lazy
  for d in c.order do
    if d.params.isEmpty && raises.contains d.name then lazy := lazy.insert d.name
  return { c with limited := true, weights, raises, lazy }

/-! ## Function bodies -/

structure Ctx where
  c : Collected
  self : Name
  params : Array Param
  resultType : IRType
  jps : Std.HashMap JoinPointId (Array Param) := {}

structure Out where
  lines : Array String := #[]
  indent : Nat := 1

abbrev EmitM := ReaderT Ctx (StateT Out (Except String))

def line (s : String) : EmitM Unit :=
  modify fun o => { o with lines := o.lines.push ("".pushn ' ' (2 * o.indent) ++ s) }

def block (head : String) (body : EmitM Unit) (last : String := "}") : EmitM Unit := do
  line (head ++ " {")
  modify fun o => { o with indent := o.indent + 1 }
  body
  modify fun o => { o with indent := o.indent - 1 }
  line last

def argStr : Arg → String
  | .var x => varName x
  | .erased => "@rt.erased"

/-- An argument for a variable or result of type `ty`, which can be erased in a scalar type too:
the only field of a structure may be a proof for some universe levels. -/
def typedArg (ty : IRType) (y : Arg) : EmitM String :=
  if y matches .erased && ty.isScalar then defaultValue ty else return argStr y

def typedArgs (ps : Array Param) (ys : Array Arg) : EmitM (Array String) :=
  (ps.zip ys).mapM fun (p, y) => if p.ty.isVoid then return argStr y else typedArg p.ty y

def commas (xs : Array String) : String := ", ".intercalate xs.toList

def getDecl (f : Name) : EmitM Decl := do
  let some d := (← read).c.decls[f]? | throw s!"{f} was not collected"
  return d

/-- A full application. -/
def call (f : Name) (ys : Array String) : EmitM String := do
  let d ← getDecl f
  let ps := d.params
  if let some s := externSymbol? d then
    let ys := (ps.zip ys).filter (fun (p, _) => !p.ty.isVoid && !p.ty.isErased) |>.map (·.2)
    let some impl := (← read).c.impls[f]? |
      if s == thunkGet && (← read).c.limited then return s!"@rt.thunk_get_own_limited({commas ys})"
      return s!"@rt.{primitiveName s}({commas ys})"
    let ps := (← getDecl impl).params.filter (!·.ty.isVoid)
    if ps.size != ys.size || ps.any (·.ty.isErased) then
      throw s!"{impl} does not have the parameters of {f}"
    return s!"{fnName impl}({commas ys})"
  if ps.isEmpty then return if (← read).c.lazy.contains f then s!"{fnName f}()" else fnName f
  let ys := (ps.zip ys).filter (fun (p, _) => !p.ty.isVoid) |>.map (·.2)
  return s!"{fnName f}({commas ys})"

def scalarBytes (i : CtorInfo) : Nat := 8 * i.usize + i.ssize

def emitExpr (ty : IRType) : IR.Expr → EmitM String
  | .ctor i ys =>
    if i.isScalar then natLit i.cidx ty
    else return s!"@rt.ctor({i.cidx}, [{commas (ys.map argStr)}], {scalarBytes i})"
  | .reset n x => return s!"@rt.reset({varName x}, {n})"
  | .reuse x i _ ys =>
    return s!"@rt.reuse({varName x}, {i.cidx}, {ys.size}, {scalarBytes i})"
  | .proj i x => return s!"@rt.proj({varName x}, {i})"
  | .uproj i x => return s!"@rt.sget_u64({varName x}, {i}, 0)"
  | .sproj n off x => return s!"@rt.sget_{← suffix ty}({varName x}, {n}, {off})"
  | .fap f ys _ => do call f (← typedArgs (← getDecl f).params ys)
  | .pap f ys _ => do
    let d ← getDecl f
    let args := (Array.range d.params.size).map fun i => s!"a[{i}]"
    return s!"@rt.pap({d.params.size}, a => {← call f args}, [{commas (ys.map argStr)}])"
  | .ap x ys => return s!"@rt.{if (← read).c.limited then "apply_limited" else "apply"}({varName x}, [{commas (ys.map argStr)}])"
  | .box t x => return s!"@rt.box_{← suffix t}({varName x})"
  | .unbox x => return s!"@rt.unbox_{← suffix ty}({varName x})"
  | .lit (.num n) => natLit n ty
  | .lit (.str s) => return s!"@rt.mk_string({quote s})"
  | .lit (.byteArray _) => throw "ByteArray literals are not supported"
  | .isShared x => return s!"@rt.is_shared({varName x})"

/-- Assigns `ys` to the parameters `ps` at the same time. -/
def assign (ps : Array Param) (ys : Array Arg) : EmitM Unit := do
  let moves := (ps.zip ys).filter fun (p, y) => !p.ty.isVoid && y != .var p.x
  -- A parameter that a later assignment still reads needs a temporary.
  let clobbered := Id.run do
    let mut written : Array VarId := #[]
    for (p, y) in moves do
      if let .var y := y then if written.contains y then return true
      written := written.push p.x
    return false
  if clobbered then
    for (p, y) in moves do line s!"let new_{p.x.idx} = {← typedArg p.ty y}"
    for (p, _) in moves do line s!"{varName p.x} = new_{p.x.idx}"
  else
    for (p, y) in moves do line s!"{varName p.x} = {← typedArg p.ty y}"

partial def hasSelfTailCall (self : Name) (b : FnBody) : Bool :=
  isSelfTailCall self b || match b with
    | .jdecl _ _ v k => hasSelfTailCall self v || hasSelfTailCall self k
    | .case _ _ _ alts => alts.any fun a => hasSelfTailCall self a.body
    | .ret _ | .jmp .. | .unreachable => false
    | b => hasSelfTailCall self b.body

partial def emitBody (b : FnBody) : EmitM Unit := do
  match b with
  | .vdecl x ty e k =>
    let ctx ← read
    if isSelfTailCall ctx.self b then
      let .fap _ ys _ := e | unreachable!
      assign ctx.params ys
      line "continue entry~"
    else
      line s!"let {varName x} : {← typeName ty} = {← emitExpr ty e}"
      if let .reuse _ _ _ ys := e then
        for h : i in [0:ys.size] do line s!"@rt.set({varName x}, {i}, {argStr ys[i]})"
      emitBody k
  | .jdecl j ps v k =>
    for p in ps do
      unless p.ty.isVoid do
        line s!"let mut {varName p.x} : {← typeName p.ty} = {← defaultValue p.ty}"
    withReader (fun c => { c with jps := c.jps.insert j ps }) do
      block s!"block_{j.idx}~: while true" (emitBody k)
    emitBody v
  | .set x i y k => line s!"@rt.set({varName x}, {i}, {argStr y})"; emitBody k
  | .setTag x i k => line s!"@rt.set_tag({varName x}, {i})"; emitBody k
  | .uset x i y k => line s!"@rt.sset_u64({varName x}, {i}, 0, {varName y})"; emitBody k
  | .sset x i off y ty k =>
    line s!"@rt.sset_{← suffix ty}({varName x}, {i}, {off}, {varName y})"; emitBody k
  | .inc x n _ _ k =>
    line <| if n == 1 then s!"@rt.inc({varName x})" else s!"@rt.inc_n({varName x}, {n})"
    emitBody k
  | .dec x _ _ _ k => line s!"@rt.dec({varName x})"; emitBody k
  | .del x k => line s!"@rt.del({varName x})"; emitBody k
  | .case _ x ty alts =>
    let scrutinee ← match ty with
      | .uint8 | .uint16 => pure s!"{varName x}.to_int()"
      | .uint32 => pure s!"{varName x}.reinterpret_as_int()"
      | .object | .tobject | .tagged => pure s!"@rt.tag({varName x})"
      | t => throw s!"case on unsupported type {repr t}"
    -- The alternatives are exhaustive, so the last one needs no test.
    let some last := alts.back? | throw "case without alternatives"
    let init := alts.pop
    if init.isEmpty then emitBody last.body
    else if let #[.ctor i b] := init then
      block s!"if {scrutinee} == {i.cidx}" (emitBody b) "} else {"
      modify fun o => { o with indent := o.indent + 1 }
      emitBody last.body
      modify fun o => { o with indent := o.indent - 1 }
      line "}"
    else
      block s!"match {scrutinee}" do
        for a in init do
          let .ctor i b := a | throw "default alternative before the last one"
          block s!"{i.cidx} =>" (emitBody b)
        block "_ =>" (emitBody last.body)
  | .ret y =>
    let { c, self, resultType, .. } ← read
    if let some w := c.weights[self]? then line s!"@rt.leave({w})"
    line s!"return {← typedArg resultType y}"
  | .jmp j ys =>
    let some ps := (← read).jps[j]? | throw s!"unknown join point {j.idx}"
    assign ps ys
    line s!"break block_{j.idx}~"
  | .unreachable => line "return @rt.unreach()"

def emitDecl (c : Collected) (d : Decl) : Except String (Array String) := do
  let .fdecl f ps ty body _ := d | return #[]
  let ps' := ps.filter (!·.ty.isVoid)
  let act : EmitM Unit := do
    if let some w := c.weights[f]? then line s!"@rt.enter({w})"
    if hasSelfTailCall f body then
      for p in ps' do line s!"let mut {varName p.x} = {varName p.x}"
      block "entry~: while true" (emitBody body)
    else
      emitBody body
    line "@rt.unreach()"
  let annotate (e : String) := s!"{f}: {e}"
  let ((), out) ← (act.run { c, self := f, params := ps, resultType := ty }).run {} |>.mapError annotate
  let ret ← (typeName ty).mapError annotate
  let raise := if c.raises.contains f then " raise @rt.CallError" else ""
  let params ← ps'.mapM fun p => return s!"{varName p.x} : {← (typeName p.ty).mapError annotate}"
  let doc := #["///|", s!"// {oneLine f}"]
  if ps.isEmpty then
    let init := initName f
    let value := if ty.isScalar then s!"{init}()" else s!"@rt.persist({init}())"
    let value ← if c.lazy.contains f then
        let placeholder ← (defaultValue ty).mapError annotate
        pure #[s!"let {cellName f} : @rt.Once[{ret}] = @rt.once({placeholder})", "", "///|",
          s!"fn {fnName f}() -> {ret}{raise} \{", s!"  {cellName f}.get(() => {value})", "}"]
      else pure #[s!"let {fnName f} : {ret} = {value}"]
    return doc ++ value ++ #["", "///|", s!"fn {init}() -> {ret}{raise} \{"]
      ++ out.lines ++ #["}", ""]
  return doc ++ #[s!"fn {fnName f}({commas params}) -> {ret}{raise} \{"] ++ out.lines ++ #["}", ""]

end Lean2Mbt
