import Lean2Mbt.Emit

/-! # What the proofs do not cover

Theorems are about the definition of a function. The compiled code can differ from it, and a
theorem can be unfinished. This file finds such places in the code of the user. Those in the
library of Lean itself are not reported: native Lean relies on them just as much. -/

open Lean

namespace Lean2Mbt

/-- Whether `c` belongs to Lean itself. -/
def inCore (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => [`Init, `Std, `Lean, `Lake].contains env.header.moduleNames[i.toNat]!.getRoot
  | none => false

/-- The declaration that the user has written, for one that Lean has derived from it. -/
partial def written (env : Environment) (c : Name) : Name :=
  let c := privateToUserName c
  if c.isInternal && !c.getPrefix.isAnonymous then written env c.getPrefix else c

structure Walk where
  seen : NameSet := {}
  /-- What the proofs do not cover. -/
  notes : Array String := #[]
  /-- Declarations whose axioms matter. -/
  relied : Array Name := #[]

def Walk.note (w : Walk) (s : String) : Walk :=
  if w.notes.contains s then w else { w with notes := w.notes.push s }

/-- Follows the code of `c` through definitions, and replacements as the compiler does. It does not
look into theorems and types, which have no code. -/
partial def walk (env : Environment) (exported : Std.HashMap String Name) (c : Name) :
    StateM Walk Unit := do
  if (← get).seen.contains c then return
  modify fun w => { w with seen := w.seen.insert c }
  let note (s : String) := unless inCore env c do modify (·.note s)
  let go := walk env exported
  let rely (d : Name) := modify fun w => { w with relied := w.relied.push d }
  let name := written env c
  let some info := env.find? c | return
  if let some f := Compiler.getImplementedBy? env c then
    -- Lean derives such implementations too, for example of `ctorIdx`. They have the same name.
    unless written env f == name do
      note s!"`{name}` is replaced by `{written env f}` without a proof (implemented_by)"
    rely f
    go f
    return
  if let some e := (Compiler.CSimp.ext.getState env).map.find? c then
    -- This replacement is proved, so it is fine if its theorem is.
    rely e.thmName
    rely e.toDeclName
    go e.toDeclName
  if let some ext := getExternAttrData? env c then
    let symbol := match getExternEntryFor ext `c with
      | some (.standard _ s) => some s
      | _ => none
    match symbol.bind (exported[·]?) with
    | some f =>
      if f != c then
        note s!"`{name}` is replaced by `{written env f}` without a proof (extern)"
        rely f
        go f
    | none => note s!"`{name}` is implemented by the runtime (extern {symbol.getD "?"})"
    return
  let compiled := Compiler.mkUnsafeRecName c
  match info with
  | .defnInfo v =>
    if v.safety == .unsafe && name == privateToUserName c then
      note s!"`{name}` is unsafe, so nothing is proved about it"
    go (if env.contains compiled then compiled else c)
    v.value.getUsedConstants.forM go
    -- Functions that call each other do not mention each other in the value that the kernel checks.
    v.all.forM go
  | .opaqueInfo v =>
    if env.contains compiled then
      note s!"`{name}` is partial, so nothing is proved about it"
      rely compiled
      go compiled
    else v.value.getUsedConstants.forM go
  | _ => return

/-- The longest prefix of a compiled declaration that is a declaration of the environment. -/
partial def sourceOf? (env : Environment) : Name → Option Name
  | .anonymous => none
  | c => if env.contains c then some c else sourceOf? env c.getPrefix

/-- An axiom that the logic of Lean does not include, and the declarations that mention it. -/
structure ExtraAxiom where
  name : Name
  users : Array Name

/-- How a note says that something depends on an axiom. -/
def axiomNote (env : Environment) (a : Name) : String :=
  if a == ``sorryAx then "depends on `sorry`"
  else if written env a == privateToUserName a then s!"relies on the axiom `{privateToUserName a}`"
  else "relies on running compiled code (native_decide)"

/-- What some declarations depend on. -/
structure Dependencies where
  axioms : Array ExtraAxiom := #[]
  /-- Whether the proof of a theorem was not loaded, so that `axioms` may be incomplete. -/
  hidden : Bool := false

def Dependencies.add (r : Dependencies) (name user : Name) : Dependencies :=
  match r.axioms.findIdx? (·.name == name) with
  | none => { r with axioms := r.axioms.push { name, users := #[user] } }
  | some i =>
    let insert (x : ExtraAxiom) : ExtraAxiom :=
      if x.users.contains user then x else { x with users := x.users.push user }
    { r with axioms := r.axioms.modify i insert }

/-- Looks for axioms in everything that `cs` depend on, proofs included. It stops at declarations of
Lean itself: except for unsafe implementations, they only use the three axioms of its logic. -/
def dependencies (env : Environment) (cs : Array Name) : Dependencies := Id.run do
  let mut seen : NameSet := {}
  let mut todo := cs
  let mut r : Dependencies := {}
  while h : todo.size > 0 do
    let d := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains d || inCore env d then continue
    seen := seen.insert d
    let some info := env.find? d | continue
    -- A theorem without its proof looks like an axiom.
    if (info matches .axiomInfo _) then
      unless (getOriginalConstKind? env d matches some .axiom) do r := { r with hidden := true }
    let mut used := info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    if let .inductInfo v := info then used := used ++ v.ctors
    for a in used do
      if [``propext, ``Classical.choice, ``Quot.sound].contains a then continue
      unless (env.find? a matches some (.axiomInfo _)) do continue
      r := r.add a (written env d)
    todo := todo ++ used
  return r

/-- A lambda without the types, which have no code, and with its free variables numbered in the order
in which they appear. `none` if it is large. -/
partial def lambdaShape (e : Expr) : Option Expr := (go 0 e).run' (#[], 2000)
where
  go (depth : Nat) (e : Expr) : StateT (Array Nat × Nat) Option Expr := do
    let (free, fuel + 1) ← get | failure
    set (free, fuel)
    match e with
    | .bvar i =>
      if i < depth then return e
      match free.idxOf? (i - depth) with
      | some j => return .bvar (depth + j)
      | none =>
        set (free.push (i - depth), fuel)
        return .bvar (depth + free.size)
    | .lam _ _ b _ => return .lam `x (.sort 0) (← go (depth + 1) b) .default
    | .letE _ _ v b _ => return .letE `x (.sort 0) (← go depth v) (← go (depth + 1) b) false
    | .app f a => return .app (← go depth f) (← go depth a)
    | .proj s i a => return .proj s i (← go depth a)
    | .mdata _ a => go depth a
    | e => return e

/-- The lambdas in the definition of `c`. -/
partial def lambdas (env : Environment) (c : Name) (found : Std.HashSet Expr) : Std.HashSet Expr :=
  match env.find? c with
  | some (.defnInfo v) => ((go v.value).run ({}, found)).2.2
  | _ => found
where
  go (e : Expr) : StateM (Std.HashSet Expr × Std.HashSet Expr) Unit := do
    if (← get).1.contains e then return
    modify fun (seen, found) => (seen.insert e, found)
    match e with
    | .lam _ _ b _ =>
      if let some s := lambdaShape e then modify fun (seen, found) => (seen, found.insert s)
      go b
    | .letE _ _ v b _ => go v; go b
    | .app f a => go f; go a
    | .proj _ _ a | .mdata _ a => go a
    | _ => return

/-- Whether `f` is compiled from a lambda. -/
def isLifted : Name → Bool
  | .str p s => s.startsWith "_lam_" || isLifted p
  | .num p _ => isLifted p
  | .anonymous => false

/-- What was found about the translated functions. -/
structure Trust where
  /-- Why the code itself may be wrong although it is proved: it depends on `sorry`. -/
  unfinished : Array String := #[]
  notes : Array String := #[]

/-- Examines `roots` and the declarations `code` that they are compiled to. -/
def examine (env : Environment) (roots code : Array Name) : Trust := Id.run do
  let env := env.setExporting false
  let exported := exportedFunctions env
  let mut w : Walk := { relied := roots }
  for r in roots do w := (walk env exported r w).2
  -- The compiled code must not go anywhere else. It could if an attribute was only local.
  let mut known : Option (Std.HashSet Expr) := none
  for f in code do
    -- Functions share constant parts, which are named after one of them. What these parts use is
    -- in `code` as well.
    if let .str _ s := f then
      if s.startsWith "_closed_" then continue
    let some c := sourceOf? env f | continue
    if inCore env c || w.seen.contains c then continue
    -- They also share equal lambdas. Then the lambda is in one of the definitions too.
    if isLifted f then
      let shapes := known.getD <| w.seen.foldl (init := {}) fun r d =>
        if inCore env d then r else lambdas env d r
      known := some shapes
      if (lambdas env c {}).any shapes.contains then continue
    w := w.note s!"the compiled code uses `{written env c}`, but the definitions do not"
    w := { w with relied := w.relied.push c }
    w := (walk env exported c w).2
  let mut unfinished := #[]
  let mut notes := w.notes
  for c in w.relied do
    if !env.contains c || inCore env c then continue
    let name := written env c
    let r := dependencies env #[c]
    if r.hidden then notes := notes.push s!"not all proofs that `{name}` depends on could be read"
    for a in r.axioms do
      if a.name == ``sorryAx then
        let users := a.users.filter (· != name) |>.toList.take 3 |>.map (s!"`{·}`")
        unfinished := unfinished.push <| s!"`{name}` depends on `sorry`" ++
          (if users.isEmpty then "" else s!" in {", ".intercalate users}")
      else notes := notes.push s!"`{name}` {axiomNote env a.name}"
  -- Theorems about the functions, in the modules of the same project.
  let projects := roots.filterMap fun r =>
    if inCore env r then none
    else (env.getModuleIdxFor? r).map (env.header.moduleNames[·.toNat]!.getRoot)
  let mut theorems := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if projects.contains m.getRoot then
      for c in d.constNames do
        if let some (.thmInfo v) := env.find? c then
          let about := roots.filter v.type.getUsedConstants.contains
          -- Lean derives theorems too, such as the equations of a definition.
          unless about.isEmpty || written env c != privateToUserName c do theorems := theorems.push (c, about)
  -- Usually there is nothing to find, so look at all of them at once first.
  unless (dependencies env (theorems.map (·.1))).axioms.isEmpty do
    for (c, about) in theorems do
      for a in (dependencies env #[c]).axioms do
        notes := notes.push
          s!"the theorem `{written env c}` about {commas (about.map (s!"`{·}`"))} {axiomNote env a.name}"
  let unique (xs : Array String) := xs.foldl (init := #[]) fun r x => if r.contains x then r else r.push x
  return { unfinished := unique unfinished, notes := unique notes }

end Lean2Mbt
