// End-to-end tests: build a small prelude through `Environment::add` and
// check declarations against it.

///|
fn pi(n : String, d : @kernel.Expr, b : @kernel.Expr) -> @kernel.Expr {
  @kernel.Expr::pi(nm(n), d, b)
}

///|
fn ipi(n : String, d : @kernel.Expr, b : @kernel.Expr) -> @kernel.Expr {
  @kernel.Expr::pi(nm(n), d, b, bi=Implicit)
}

///|
fn lam(n : String, d : @kernel.Expr, b : @kernel.Expr) -> @kernel.Expr {
  @kernel.Expr::lam(nm(n), d, b)
}

///|
fn srt(l : @kernel.Level) -> @kernel.Expr {
  @kernel.Expr::sort(l)
}

///|
fn lp(s : String) -> @kernel.Level {
  @kernel.Level::param(nm(s))
}

///|
fn cl(s : String, ls : Array[@kernel.Level]) -> @kernel.Expr {
  @kernel.Expr::const_(nm(s), ls)
}

///|
fn lit(n : Int32) -> @kernel.Expr {
  @kernel.Expr::nat_lit(BigInt::from_int(n))
}

///|
fn ctor(n : String, t : @kernel.Expr) -> @kernel.Constructor {
  { name: nm(n), type_: t, }
}

///|
let nat : @kernel.Expr = cnst("Nat")

///|
let type0 : @kernel.Expr = srt(@kernel.level_one)

///|
/// `@Eq.{1} Nat a b`
fn eq_nat(a : @kernel.Expr, b : @kernel.Expr) -> @kernel.Expr {
  ap(cl("Eq", [@kernel.level_one]), [nat, a, b])
}

///|
fn refl_nat(a : @kernel.Expr) -> @kernel.Expr {
  ap(cl("Eq.refl", [@kernel.level_one]), [nat, a])
}

///|
fn induct(
  lparams : Array[String],
  nparams : Int32,
  types : Array[@kernel.InductiveType],
) -> @kernel.Declaration {
  InductDecl(lparams.map(nm), nparams, types, false)
}

///|
fn defn(n : String, t : @kernel.Expr, v : @kernel.Expr) -> @kernel.Declaration {
  DefnDecl(@kernel.DefinitionVal::new(nm(n), [], t, v))
}

///|
fn thm(n : String, t : @kernel.Expr, v : @kernel.Expr) -> @kernel.Declaration {
  ThmDecl({
    cv: { name: nm(n), lparams: [], type_: t, },
    value: v,
    all: [nm(n)],
  })
}

///|
/// `Nat.rec.{1} (motive := fun _ => Nat) zero (fun _ ih => succ ih) major`,
/// with `succ_case` given under binders `_` (#1) and `ih` (#0).
fn nat_rec(
  zero : @kernel.Expr,
  succ_case : @kernel.Expr,
  major : @kernel.Expr,
) -> @kernel.Expr {
  ap(cl("Nat.rec", [@kernel.level_one]), [
    lam("t", nat, nat),
    zero,
    lam("n", nat, lam("ih", nat, succ_case)),
    major,
  ])
}

///|
fn prelude() -> @kernel.Environment raise @kernel.KernelError {
  let u = lp("u")
  let v = lp("v")
  let mut env = @kernel.Environment::new()
  env = env.add(
    induct([], 0, [
      @kernel.InductiveType::new(nm("Nat"), type0, [
        ctor("Nat.zero", nat),
        ctor("Nat.succ", pi("n", nat, nat)),
      ]),
    ]),
  )
  // Eq.{u} {α : Sort u} (a : α) : α → Prop
  env = env.add(
    induct(["u"], 2, [
      @kernel.InductiveType::new(
        nm("Eq"),
        ipi("α", srt(u), pi("a", bv(0), pi("b", bv(1), @kernel.expr_prop))),
        [
          ctor(
            "Eq.refl",
            ipi(
              "α",
              srt(u),
              pi("a", bv(0), ap(cl("Eq", [u]), [bv(1), bv(0), bv(0)])),
            ),
          ),
        ],
        is_k=true,
      ),
    ]),
  )
  env = env.add(QuotDecl)
  env = env.add(
    induct([], 0, [
      @kernel.InductiveType::new(nm("Bool"), type0, [
        ctor("Bool.false", cnst("Bool")),
        ctor("Bool.true", cnst("Bool")),
      ]),
    ]),
  )
  // Prod.{u, v} (α : Type u) (β : Type v) : Type (max u v)
  let su = srt(@kernel.Level::succ(u))
  let sv = srt(@kernel.Level::succ(v))
  env = env.add(
    induct(["u", "v"], 2, [
      @kernel.InductiveType::new(
        nm("Prod"),
        pi(
          "α",
          su,
          pi("β", sv, srt(@kernel.Level::succ(@kernel.Level::max(u, v)))),
        ),
        [
          ctor(
            "Prod.mk",
            ipi(
              "α",
              su,
              ipi(
                "β",
                sv,
                pi(
                  "fst",
                  bv(1),
                  pi("snd", bv(1), ap(cl("Prod", [u, v]), [bv(3), bv(2)])),
                ),
              ),
            ),
          ),
        ],
        has_projections=true,
        has_eta=true,
      ),
    ]),
  )
  // List.{u} (α : Type u) : Type u
  env = env.add(
    induct(["u"], 1, [
      @kernel.InductiveType::new(nm("List"), pi("α", su, su), [
        ctor("List.nil", ipi("α", su, ap(cl("List", [u]), [bv(0)]))),
        ctor(
          "List.cons",
          ipi(
            "α",
            su,
            pi(
              "head",
              bv(0),
              pi(
                "tail",
                ap(cl("List", [u]), [bv(1)]),
                ap(cl("List", [u]), [bv(2)]),
              ),
            ),
          ),
        ),
      ]),
    ]),
  )
  // Nat.add, defined by recursion on the second argument; the kernel
  // evaluates it natively on literals.
  let add_body = lam(
    "m",
    nat,
    lam("n", nat, nat_rec(bv(1), ap(cnst("Nat.succ"), [bv(0)]), bv(0))),
  )
  env = env.add(defn("Nat.add", pi("m", nat, pi("n", nat, nat)), add_body))
  env.add(defn("myadd", pi("m", nat, pi("n", nat, nat)), add_body))
}

///|
test "prelude: generated recursors" {
  let env = prelude()
  inspect(
    env.get(nm("Nat.rec")).type_(),
    content=(
      #|{motive : (t : Nat) -> Sort u} -> (zero : #0 Nat.zero) -> (succ : (n : Nat) -> (n_ih : #2 #0) -> #3 (Nat.succ #1)) -> (t : Nat) -> #3 #0
    ),
  )
  inspect(
    env.get(nm("Eq.rec")).lparams().map(Show::to_string).join(", "),
    content="u_1, u",
  )
  inspect(
    env.get(nm("Eq.rec")).type_(),
    content=(
      #|{α : Sort u} -> {a : #0} -> {motive : (b : #1) -> (t : Eq.{u} #2 #1 #0) -> Sort u_1} -> (refl : #0 #1 (Eq.refl.{u} #2 #1)) -> {b : #3} -> (t : Eq.{u} #4 #3 #0) -> #3 #1 #0
    ),
  )
  guard env.get(nm("Eq")) is InductInfo(eq_val) else { fail("Eq") }
  assert_true(eq_val.is_k)
  guard env.get(nm("Prod")) is InductInfo(prod_val) else { fail("Prod") }
  assert_true(prod_val.has_eta)
  guard env.get(nm("Prod.mk")) is CtorInfo(mk_val) else { fail("Prod.mk") }
  inspect("\{mk_val.num_params} \{mk_val.num_fields}", content="2 2")
  assert_true(env.contains(nm("Quot.lift")))
}

///|
test "definitional unfolding and iota reduction on literals" {
  let env = prelude()
  // myadd goes through Nat.rec: 2 + 3 = 5 by computation.
  let env = env.add(
    thm(
      "two_add_three",
      eq_nat(ap(cnst("myadd"), [lit(2), lit(3)]), lit(5)),
      refl_nat(lit(5)),
    ),
  )
  // Nat.add is evaluated natively: unary recursion here would never finish.
  let big = @kernel.Expr::nat_lit(100000000000000000000N)
  let _ = env.add(
    thm(
      "big_add",
      eq_nat(
        ap(cnst("Nat.add"), [big, big]),
        @kernel.Expr::nat_lit(200000000000000000000N),
      ),
      refl_nat(@kernel.Expr::nat_lit(200000000000000000000N)),
    ),
  )
  // Literals and constructors agree.
  let _ = env.add(
    thm(
      "lit_succ",
      eq_nat(lit(3), ap(cnst("Nat.succ"), [lit(2)])),
      refl_nat(lit(3)),
    ),
  )
  // A wrong proof is rejected.
  let bad = add_err(
    env,
    thm(
      "bad",
      eq_nat(ap(cnst("myadd"), [lit(2), lit(2)]), lit(5)),
      refl_nat(lit(5)),
    ),
  )
  assert_true(bad != "ok")
}

///|
test "theorem types must be propositions" {
  let env = prelude()
  let r = add_err(env, thm("not_prop", nat, lit(0)))
  inspect(
    r,
    content=(
      #|(kernel) type of theorem 'not_prop' is not a proposition
      #|  Nat
    ),
  )
  let dup = add_err(env, defn("Nat.add", nat, lit(0)))
  inspect(
    dup,
    content=(
      #|(kernel) already declared 'Nat.add'
    ),
  )
}

///|
test "structure eta and projections" {
  let env = prelude()
  let prod_nn = ap(cl("Prod", [@kernel.level_zero, @kernel.level_zero]), [
    nat, nat,
  ])
  let mk = cl("Prod.mk", [@kernel.level_zero, @kernel.level_zero])
  let fst = (e : @kernel.Expr) => @kernel.Expr::proj(nm("Prod"), 0, e)
  let snd = (e : @kernel.Expr) => @kernel.Expr::proj(nm("Prod"), 1, e)
  // ∀ p, p = ⟨p.1, p.2⟩
  let _ = env.add(
    thm(
      "prod_eta",
      pi(
        "p",
        prod_nn,
        ap(cl("Eq", [@kernel.level_one]), [
          prod_nn,
          bv(0),
          ap(mk, [nat, nat, fst(bv(0)), snd(bv(0))]),
        ]),
      ),
      lam(
        "p",
        prod_nn,
        ap(cl("Eq.refl", [@kernel.level_one]), [prod_nn, bv(0)]),
      ),
    ),
  )
  // ⟨1, 2⟩.2 = 2
  let _ = env.add(
    thm(
      "prod_snd",
      eq_nat(snd(ap(mk, [nat, nat, lit(1), lit(2)])), lit(2)),
      refl_nat(lit(2)),
    ),
  )
  let bad_proj = add_err(
    env,
    defn(
      "bad_proj",
      nat,
      @kernel.Expr::proj(nm("Prod"), 2, ap(mk, [nat, nat, lit(1), lit(2)])),
    ),
  )
  assert_true(bad_proj != "ok")
}

///|
test "K-like reduction of Eq.rec on a variable proof" {
  let env = prelude()
  // fun (h : 1 = 1) => @Eq.rec Nat 1 (fun _ _ => Nat) 5 1 h
  let rec_app = ap(cl("Eq.rec", [@kernel.level_one, @kernel.level_one]), [
    nat,
    lit(1),
    lam("x", nat, lam("h", eq_nat(lit(1), bv(0)), nat)),
    lit(5),
    lit(1),
    bv(0),
  ])
  let env = env.add(
    defn(
      "k_test",
      pi("h", eq_nat(lit(1), lit(1)), nat),
      lam("h", eq_nat(lit(1), lit(1)), rec_app),
    ),
  )
  let _ = env.add(
    thm(
      "k_test_eq",
      pi(
        "h",
        eq_nat(lit(1), lit(1)),
        eq_nat(ap(cnst("k_test"), [bv(0)]), lit(5)),
      ),
      lam("h", eq_nat(lit(1), lit(1)), refl_nat(lit(5))),
    ),
  )
}

///|
test "quotient lift reduces on Quot.mk" {
  let env = prelude()
  let tc = @kernel.TypeChecker::new(env)
  let u1 = @kernel.level_one
  let mk_a = ap(cl("Quot.mk", [u1]), [nat, cnst("r"), cnst("a")])
  let e = ap(cl("Quot.lift", [u1, u1]), [
    nat,
    cnst("r"),
    nat,
    cnst("f"),
    cnst("h"),
    mk_a,
    cnst("extra"),
  ])
  inspect(tc.whnf(e), content="f a extra")
  let e2 = ap(cl("Quot.ind", [u1]), [
    nat,
    cnst("r"),
    cnst("β"),
    cnst("h"),
    mk_a,
  ])
  inspect(tc.whnf(e2), content="h a")
}

///|
test "inductive declarations that must be rejected" {
  let env = prelude()
  let bad = cnst("Bad")
  // Non-positive occurrence.
  let r1 = add_err(
    env,
    induct([], 0, [
      @kernel.InductiveType::new(nm("Bad"), type0, [
        ctor("Bad.mk", pi("f", pi("x", bad, nat), bad)),
      ]),
    ]),
  )
  inspect(
    r1,
    content="(kernel) arg #1 of 'Bad.mk' has a non positive occurrence of the datatypes being declared",
  )
  // A field in a universe that is too large.
  let r2 = add_err(
    env,
    induct([], 0, [
      @kernel.InductiveType::new(nm("Bad"), type0, [
        ctor("Bad.mk", pi("t", type0, bad)),
      ]),
    ]),
  )
  inspect(
    r2,
    content="(kernel) universe level of type_of(arg #1) of 'Bad.mk' is too big for the corresponding inductive datatype",
  )
  // Wrong result type.
  let r3 = add_err(
    env,
    induct([], 0, [
      @kernel.InductiveType::new(nm("Bad"), type0, [ctor("Bad.mk", nat)]),
    ]),
  )
  inspect(r3, content="(kernel) invalid return type for 'Bad.mk'")
  // A Prop with two constructors cannot eliminate into Type.
  let r4 = add_err(
    env,
    induct([], 0, [
      @kernel.InductiveType::new(nm("Or2"), @kernel.expr_prop, [
        ctor("Or2.a", cnst("Or2")),
        ctor("Or2.b", cnst("Or2")),
      ]),
    ]),
  )
  inspect(
    r4,
    content="(kernel) type is incorrectly marked as having large elimination: It can live in Prop but has more than one constructor",
  )
}

///|
test "nested inductive: rose trees through List" {
  let env = prelude()
  let tree = cnst("Tree")
  let env = env.add(
    induct([], 0, [
      @kernel.InductiveType::new(nm("Tree"), type0, [
        ctor(
          "Tree.node",
          pi("children", ap(cl("List", [@kernel.level_zero]), [tree]), tree),
        ),
      ]),
    ]),
  )
  guard env.get(nm("Tree")) is InductInfo(tree_val) else { fail("Tree") }
  inspect(
    "\{tree_val.num_nested} \{tree_val.is_rec} \{tree_val.all.length()}",
    content="1 true 1",
  )
  inspect(
    env.get(nm("Tree.node")).type_(),
    content="(children : List.{0} Tree) -> Tree",
  )
  inspect(
    env.get(nm("Tree.rec")).type_(),
    content=(
      #|{motive_1 : (t : Tree) -> Sort u} -> {motive_2 : (t : List.{0} Tree) -> Sort u} -> (node : (children : List.{0} Tree) -> (children_ih : #1 #0) -> #3 (Tree.node #1)) -> (nil : #1 (List.nil.{0} Tree)) -> (cons : (head : Tree) -> (tail : List.{0} Tree) -> (head_ih : #5 #1) -> (tail_ih : #5 #1) -> #6 (List.cons.{0} Tree #3 #2)) -> (t : Tree) -> #5 #0
    ),
  )
  guard env.get(nm("Tree.rec_1")) is RecInfo(rec1) else { fail("Tree.rec_1") }
  inspect(
    rec1.rules.map(r => Show::to_string(r.ctor)).join(", "),
    content="List.nil, List.cons",
  )
  // A nested occurrence must not mention local variables in parameters.
  let r = add_err(
    env,
    induct([], 0, [
      @kernel.InductiveType::new(nm("Bad"), type0, [
        ctor(
          "Bad.mk",
          pi(
            "T",
            type0,
            pi(
              "xs",
              ap(cl("List", [@kernel.level_zero]), [
                ap(cl("Prod", [@kernel.level_zero, @kernel.level_zero]), [
                  cnst("Bad"),
                  bv(0),
                ]),
              ]),
              cnst("Bad"),
            ),
          ),
        ),
      ]),
    ]),
  )
  assert_true(r != "ok")
}

///|
/// The kernel's error message for adding `d`, or "ok".
fn add_err(env : @kernel.Environment, d : @kernel.Declaration) -> String {
  try {
    let _ = env.add(d)
    "ok"
  } catch {
    e => Show::to_string(e)
  }
}
