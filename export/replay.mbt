// Replay an export through the kernel. Port of `src/Lean/Replay.lean`.
//
// Every declaration is sent to the kernel, dependencies first. Constructors
// and recursors are not sent: after the inductive types are replayed, the
// ones the kernel generated must be identical to the exported ones.

///|
pub suberror ReplayError {
  ReplayError(String)
}

///|
pub impl Show for ReplayError with fn output(self, logger) {
  match self {
    ReplayError(msg) => logger.write_string(msg)
  }
}

///|
priv struct Replayer {
  constants : Map[@kernel.Name, @kernel.ConstantInfo]
  mut env : @kernel.Environment
  remaining : Set[@kernel.Name]
  pending : Set[@kernel.Name]
  postponed_ctors : Array[@kernel.Name]
  postponed_recs : Array[@kernel.Name]
  /// Called after each declaration the kernel accepts.
  on_added : (@kernel.Name) -> Unit
}

///|
fn err(msg : String) -> ReplayError {
  ReplayError(msg)
}

///|
fn Replayer::is_todo(self : Replayer, n : @kernel.Name) -> Bool {
  if self.remaining.contains(n) {
    self.remaining.remove(n)
    self.pending.insert(n)
    true
  } else {
    false
  }
}

///|
fn Replayer::add_decl(
  self : Replayer,
  name : @kernel.Name,
  d : @kernel.Declaration,
) -> Unit raise ReplayError {
  self.env = self.env.add(d) catch { e => raise err("\{e}") }
  (self.on_added)(name)
}

///|
/// Constants mentioned in the type or value (Lean `ConstantInfo.getUsedConstantsAsSet`).
fn used_constants(ci : @kernel.ConstantInfo) -> Array[@kernel.Name] {
  let out : Array[@kernel.Name] = []
  let seen : Set[@kernel.Name] = Set([])
  let visit = (e : @kernel.Expr) => {
    e.for_each((t, _) => {
      if t is Const(c, _) && seen.insert_and_check(c) {
        out.push(c)
      }
      true
    })
  }
  visit(ci.type_())
  match ci.value() {
    Some(v) => visit(v)
    None =>
      match ci {
        InductInfo(v) => out.append(v.ctors)
        CtorInfo(v) => out.push(v.cv.name)
        RecInfo(v) => out.append(v.all)
        _ => ()
      }
  }
  out
}

///|
fn Replayer::replay_constants(
  self : Replayer,
  names : Array[@kernel.Name],
) -> Unit raise ReplayError {
  for n in names {
    self.replay_constant(n)
  }
}

///|
fn Replayer::get_stored(
  self : Replayer,
  n : @kernel.Name,
) -> @kernel.ConstantInfo? {
  self.constants.get(n)
}

///|
fn thm_matches(a : @kernel.TheoremVal, b : @kernel.TheoremVal) -> Bool {
  a.cv.name == b.cv.name &&
  a.cv.type_ == b.cv.type_ &&
  a.cv.lparams == b.cv.lparams &&
  a.all == b.all
}

///|
fn Replayer::replay_constant(
  self : Replayer,
  name : @kernel.Name,
) -> Unit raise ReplayError {
  if !self.is_todo(name) {
    return
  }
  guard self.get_stored(name) is Some(ci) else { abort("unreachable") }
  self.replay_constants(used_constants(ci))
  // A mutual block may have taken care of it.
  if !self.pending.contains(name) {
    return
  }
  self.replay_one(name, ci) catch {
    ReplayError(msg) =>
      raise err("while replaying declaration '\{name}':\n\{msg}")
  }
  self.pending.remove(name)
}

///|
fn Replayer::replay_one(
  self : Replayer,
  name : @kernel.Name,
  ci : @kernel.ConstantInfo,
) -> Unit raise ReplayError {
  match ci {
    DefnInfo(v) => self.add_decl(name, DefnDecl(v))
    ThmInfo(v) => {
      // Duplicate theorems (from the module system) are skipped.
      if self.env.find(name) is Some(ThmInfo(v2)) && thm_matches(v, v2) {
        return
      }
      self.add_decl(name, ThmDecl(v))
    }
    AxiomInfo(v) => self.add_decl(name, AxiomDecl(v))
    OpaqueInfo(v) => self.add_decl(name, OpaqueDecl(v))
    InductInfo(info) => self.replay_inductive(name, info)
    CtorInfo(v) => self.postponed_ctors.push(v.cv.name)
    RecInfo(v) => self.postponed_recs.push(v.cv.name)
    QuotInfo(_) => self.replay_quot(name)
  }
}

///|
fn Replayer::replay_inductive(
  self : Replayer,
  name : @kernel.Name,
  info : @kernel.InductiveVal,
) -> Unit raise ReplayError {
  if !info.all.contains(name) {
    raise err("inductive type '\{name}' is not listed in its own `all` field")
  }
  let all = info.all.map(n => {
    match self.get_stored(n) {
      Some(InductInfo(v)) => v
      _ =>
        raise err(
          "'\{n}', listed in the `all` field of '\{name}', is not a stored inductive type",
        )
    }
  })
  for o in all {
    self.remaining.remove(o.cv.name)
    self.pending.remove(o.cv.name)
  }
  let ctor_infos = all.map(v => {
    (
      v,
      v.ctors.map(n => {
        match self.get_stored(n) {
          Some(CtorInfo(c)) => c
          _ =>
            raise err(
              "'\{n}', listed as a constructor of '\{v.cv.name}', is not a stored constructor",
            )
        }
      }),
    )
  })
  for p in ctor_infos {
    self.replay_constants(used_constants(InductInfo(p.0)))
    for c in p.1 {
      self.replay_constants(used_constants(CtorInfo(c)))
    }
  }
  let types = ctor_infos.map(p => {
    let v = p.0
    @kernel.InductiveType::new(
      v.cv.name,
      v.cv.type_,
      p.1.map(c => @kernel.Constructor::{ name: c.cv.name, type_: c.cv.type_, }),
      is_impredicative=v.is_impredicative,
      is_k=v.is_k,
      has_projections=v.has_projections,
      has_eta=v.has_eta,
      has_large_elim=v.has_large_elim,
    )
  })
  self.add_decl(
    name,
    InductDecl(info.cv.lparams, info.num_params, types, false),
  )
  // The kernel computes `numIndices`, `isRec`, ... itself; they must agree.
  for v in all {
    match self.env.find(v.cv.name) {
      Some(InductInfo(v2)) if induct_eq(v, v2) => ()
      _ => raise err("Invalid inductive type \{v.cv.name}")
    }
  }
}

///|
fn Replayer::replay_quot(
  self : Replayer,
  name : @kernel.Name,
) -> Unit raise ReplayError {
  let quot_names = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"].map(
    @kernel.Name::from_string,
  )
  if !quot_names.contains(name) {
    raise err("'\{name}' is not a quotient constant")
  }
  for n in quot_names {
    self.remaining.remove(n)
    self.pending.remove(n)
  }
  // The types of `Quot.lift` and `Quot.ind` mention `Eq`.
  self.replay_constant(@kernel.Name::from_string("Eq"))
  self.add_decl(name, QuotDecl)
  for n in quot_names {
    if self.get_stored(n) is Some(QuotInfo(q)) {
      match self.env.find(n) {
        Some(QuotInfo(q2)) if cv_eq(q.cv, q2.cv) && q.kind == q2.kind => ()
        _ => raise err("Invalid quotient constant \{n}")
      }
    } else if self.get_stored(n) is Some(_) {
      raise err("Invalid quotient constant \{n}")
    }
  }
}

///|
fn induct_eq(a : @kernel.InductiveVal, b : @kernel.InductiveVal) -> Bool {
  cv_eq(a.cv, b.cv) &&
  a.num_params == b.num_params &&
  a.num_indices == b.num_indices &&
  a.all == b.all &&
  a.ctors == b.ctors &&
  a.num_nested == b.num_nested &&
  a.is_rec == b.is_rec &&
  a.is_unsafe == b.is_unsafe &&
  a.is_impredicative == b.is_impredicative &&
  a.is_k == b.is_k &&
  a.has_projections == b.has_projections &&
  a.has_eta == b.has_eta &&
  a.has_large_elim == b.has_large_elim
}

///|
fn ctor_eq(a : @kernel.ConstructorVal, b : @kernel.ConstructorVal) -> Bool {
  cv_eq(a.cv, b.cv) &&
  a.induct == b.induct &&
  a.cidx == b.cidx &&
  a.num_params == b.num_params &&
  a.num_fields == b.num_fields &&
  a.is_unsafe == b.is_unsafe
}

///|
fn rec_eq(a : @kernel.RecursorVal, b : @kernel.RecursorVal) -> Bool {
  cv_eq(a.cv, b.cv) &&
  a.all == b.all &&
  a.num_params == b.num_params &&
  a.num_indices == b.num_indices &&
  a.num_motives == b.num_motives &&
  a.num_minors == b.num_minors &&
  a.k == b.k &&
  a.is_unsafe == b.is_unsafe &&
  a.rules.length() == b.rules.length() &&
  a.rules
  .iter()
  .zip(b.rules.iter())
  .all(p => {
    p.0.ctor == p.1.ctor && p.0.nfields == p.1.nfields && p.0.rhs == p.1.rhs
  })
}

///|
fn Replayer::check_postponed(self : Replayer) -> Unit raise ReplayError {
  for n in self.postponed_ctors {
    match (self.env.find(n), self.get_stored(n)) {
      (Some(CtorInfo(a)), Some(CtorInfo(b))) =>
        if !ctor_eq(a, b) {
          raise err("Invalid constructor \{n}")
        }
      _ => raise err("No such constructor \{n}")
    }
  }
  for n in self.postponed_recs {
    match (self.env.find(n), self.get_stored(n)) {
      (Some(RecInfo(a)), Some(RecInfo(b))) =>
        if !rec_eq(a, b) {
          raise err("Invalid recursor \{n}")
        }
      _ => raise err("No such recursor \{n}")
    }
  }
}

///|
fn is_partial(ci : @kernel.ConstantInfo) -> Bool {
  ci is DefnInfo(v) && v.safety is Partial
}

///|
/// Send every safe constant of `exported` to the kernel, starting from `env`.
/// Unsafe and partial constants are skipped.
pub fn replay(
  exported : ExportedEnv,
  env~ : @kernel.Environment = @kernel.Environment::new(),
  on_added~ : (@kernel.Name) -> Unit = _ => (),
) -> @kernel.Environment raise ReplayError {
  for n, ci in exported.constants {
    if n != ci.name() {
      raise err("declaration '\{ci.name()}' is stored under the name '\{n}'")
    }
  }
  let constants : Map[@kernel.Name, @kernel.ConstantInfo] = Map([])
  let order = []
  for n in exported.order {
    let ci = exported.constants[n]
    if !ci.is_unsafe() && !is_partial(ci) {
      constants[n] = ci
      order.push(n)
    }
  }
  let r : Replayer = {
    constants,
    env,
    remaining: Set::from_array(order),
    pending: Set([]),
    postponed_ctors: [],
    postponed_recs: [],
    on_added,
  }
  // The kernel reduces string literals to byte array literals and those to
  // `Array.mk [UInt8.ofNat n, ...]`, which no declaration mentions directly.
  for s in ["String", "ByteArray", "UInt8.ofNat"] {
    r.replay_constant(@kernel.Name::from_string(s))
  }
  // File order keeps the recursion shallow: exports list dependencies first.
  for n in order {
    r.replay_constant(n)
  }
  r.check_postponed()
  r.env
}

///|
fn cv_eq(a : @kernel.ConstantVal, b : @kernel.ConstantVal) -> Bool {
  a.name == b.name && a.lparams == b.lparams && a.type_ == b.type_
}
