import Examples.Sort
import Examples.Tree

/-! # The functions of the web demo, and their proofs

`demo/` shows them in a web page. The sort is `Examples.insertionSort`. -/

open Examples (Color Tree)
open Examples.Tree (leaf node keys ins balance blacken insertKey depth)

namespace Demo

/-! ## A search tree that stays balanced -/

/-- Stores all entries in a red-black tree, one after the other. -/
def build (entries : List (Nat × String)) : Tree :=
  entries.foldl (fun t (k, v) => t.insertKey k v) .leaf

def lookup (t : Tree) (key : Nat) : Option String := t.find? key

def size : Tree → Nat
  | .leaf => 0
  | .node _ l _ _ r => size l + size r + 1

/-- Every key is greater than those on its left and smaller than those on its right. -/
def Ordered : Tree → Prop
  | .leaf => True
  | .node _ l k _ r => (∀ x ∈ l.keys, x < k) ∧ (∀ x ∈ r.keys, k < x) ∧ Ordered l ∧ Ordered r

theorem ordered_balance {c l k v r} (h : Ordered (.node c l k v r)) : Ordered (balance c l k v r) := by
  unfold balance
  split <;> simp only [Ordered, keys, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at h ⊢ <;> grind

theorem ordered_ins (k : Nat) (v : String) (t : Tree) (h : Ordered t) : Ordered (ins k v t) := by
  induction t with
  | leaf => simp [ins, Ordered, keys]
  | node c l k' v' r ihl ihr =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold ins
    split
    · refine ordered_balance ⟨fun x hx => ?_, h2, ihl h3, h4⟩
      rcases (Tree.mem_ins x k v l).mp hx with rfl | hx
      · assumption
      · exact h1 x hx
    · split
      · refine ordered_balance ⟨h1, fun x hx => ?_, h3, ihr h4⟩
        rcases (Tree.mem_ins x k v r).mp hx with rfl | hx
        · assumption
        · exact h2 x hx
      · have : k = k' := by omega
        subst this; exact ⟨h1, h2, h3, h4⟩

theorem find?_balance (x : Nat) {c l k v r} (h : Ordered (.node c l k v r)) :
    (balance c l k v r).find? x = (Tree.node c l k v r).find? x := by
  unfold balance
  split <;> simp only [Ordered, keys, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at h <;>
    simp only [Tree.find?] <;> grind

theorem find?_ins (x k : Nat) (v : String) (t : Tree) (h : Ordered t) :
    (ins k v t).find? x = if x = k then some v else t.find? x := by
  induction t with
  | leaf => simp only [ins, Tree.find?]; grind
  | node c l k' v' r ihl ihr =>
    have ho := ordered_ins k v _ h
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold ins at ho ⊢
    split
    · rename_i hk
      rw [find?_balance]
      · simp only [Tree.find?, ihl h3]; grind
      · refine ⟨fun y hy => ?_, h2, ordered_ins _ _ _ h3, h4⟩
        rcases (Tree.mem_ins y k v l).mp hy with rfl | hy
        · exact hk
        · exact h1 y hy
    · split
      · rename_i hk
        rw [find?_balance]
        · simp only [Tree.find?, ihr h4]; grind
        · refine ⟨h1, fun y hy => ?_, h3, ordered_ins _ _ _ h4⟩
          rcases (Tree.mem_ins y k v r).mp hy with rfl | hy
          · exact hk
          · exact h2 y hy
      · simp only [Tree.find?]; grind

theorem ordered_blacken {t : Tree} (h : Ordered t) : Ordered t.blacken := by
  cases t with
  | leaf => trivial
  | node => exact h

theorem find?_blacken (t : Tree) (x : Nat) : t.blacken.find? x = t.find? x := by
  cases t <;> simp [blacken, Tree.find?]

theorem ordered_foldl (entries : List (Nat × String)) (t : Tree) (h : Ordered t) :
    Ordered (entries.foldl (fun t (k, v) => t.insertKey k v) t) := by
  induction entries generalizing t with
  | nil => exact h
  | cons e es ih => exact ih _ (ordered_blacken (ordered_ins _ _ _ h))

/-- Looking a key up gives the value that was stored last. -/
theorem lookup_build (entries : List (Nat × String)) (k : Nat) (v : String) (x : Nat) :
    lookup (build (entries ++ [(k, v)])) x = if x = k then some v else lookup (build entries) x := by
  have := ordered_foldl entries .leaf trivial
  simp only [lookup, build, List.foldl_append, List.foldl_cons, List.foldl_nil, insertKey, find?_blacken]
  exact find?_ins _ _ _ _ this

/-- A red-black tree with `n` black nodes on every path: no red node has a red child. -/
inductive Balanced : Nat → Color → Tree → Prop
  | leaf : Balanced 0 .black .leaf
  | red {n l k v r} : Balanced n .black l → Balanced n .black r → Balanced n .red (.node .red l k v r)
  | black {n a b l k v r} : Balanced n a l → Balanced n b r → Balanced (n + 1) .black (.node .black l k v r)

/-- The same, but the root may be red and have a red child. -/
inductive Nearly : Nat → Tree → Prop
  | leaf : Nearly 0 .leaf
  | red {n a b l k v r} : Balanced n a l → Balanced n b r → (a = .black ∨ b = .black) → Nearly n (.node .red l k v r)
  | black {n a b l k v r} : Balanced n a l → Balanced n b r → Nearly (n + 1) (.node .black l k v r)

theorem Balanced.nearly {n c t} (h : Balanced n c t) : Nearly n t := by
  cases h with
  | leaf => exact .leaf
  | red a b => exact .red a b (.inl rfl)
  | black a b => exact .black a b

/-- A red root whose children are not both black is what `balance` looks for. -/
theorem Nearly.balanced {n t} (h : Nearly n t)
    (hl : ∀ a kx vx b ky vy c, t = .node .red (.node .red a kx vx b) ky vy c → False)
    (hr : ∀ a kx vx b ky vy c, t = .node .red a kx vx (.node .red b ky vy c) → False) :
    ∃ c, Balanced n c t := by
  cases h with
  | leaf => exact ⟨_, .leaf⟩
  | black a b => exact ⟨_, .black a b⟩
  | red a b =>
    cases a with
    | red => exact (hl _ _ _ _ _ _ _ rfl).elim
    | leaf => cases b with
      | red => exact (hr _ _ _ _ _ _ _ rfl).elim
      | leaf => exact ⟨_, .red .leaf .leaf⟩
    | black p q => cases b with
      | red => exact (hr _ _ _ _ _ _ _ rfl).elim
      | black r s => exact ⟨_, .red (.black p q) (.black r s)⟩

theorem balance_left {n b l k v r} (hl : Nearly n l) (hr : Balanced n b r) :
    ∃ c, Balanced (n + 1) c (balance .black l k v r) := by
  unfold balance
  split
  · cases hl with | red p q => cases p with | red a b => exact ⟨_, .red (.black a b) (.black q hr)⟩
  · cases hl with | red p q => cases q with | red a b => exact ⟨_, .red (.black p a) (.black b hr)⟩
  · cases hr with | red p q => cases p
  · cases hr with | red p q => cases q
  · obtain ⟨c, h⟩ := hl.balanced (by grind) (by grind)
    exact ⟨_, .black h hr⟩

theorem balance_right {n a l k v r} (hl : Balanced n a l) (hr : Nearly n r) :
    ∃ c, Balanced (n + 1) c (balance .black l k v r) := by
  unfold balance
  split
  · cases hl with | red p q => cases p
  · cases hl with | red p q => cases q
  · cases hr with | red p q => cases p with | red a b => exact ⟨_, .red (.black hl a) (.black b q)⟩
  · cases hr with | red p q => cases q with | red a b => exact ⟨_, .red (.black hl p) (.black a b)⟩
  · obtain ⟨c, h⟩ := hr.balanced (by grind) (by grind)
    exact ⟨_, .black hl h⟩

theorem balance_red (l k v r) : balance .red l k v r = .node .red l k v r := by
  unfold balance; split <;> simp_all

theorem balanced_ins (k : Nat) (v : String) {t n c} (h : Balanced n c t) :
    Nearly n (ins k v t) ∧ (c = .black → ∃ c', Balanced n c' (ins k v t)) := by
  induction h with
  | leaf => exact ⟨.red .leaf .leaf (.inl rfl), fun _ => ⟨_, .red .leaf .leaf⟩⟩
  | red hl hr ihl ihr =>
    refine ⟨?_, fun h => by cases h⟩
    unfold ins
    split
    · obtain ⟨c, h⟩ := ihl.2 rfl
      rw [balance_red]; exact .red h hr (.inr rfl)
    · split
      · obtain ⟨c, h⟩ := ihr.2 rfl
        rw [balance_red]; exact .red hl h (.inl rfl)
      · exact .red hl hr (.inl rfl)
  | black hl hr ihl ihr =>
    suffices ∃ c', Balanced _ c' (ins k v (.node .black _ _ _ _)) from ⟨this.choose_spec.nearly, fun _ => this⟩
    unfold ins
    split
    · exact balance_left ihl.1 hr
    · split
      · exact balance_right hl ihr.1
      · exact ⟨_, .black hl hr⟩

theorem balanced_insertKey (k : Nat) (v : String) {t n} (h : Balanced n .black t) :
    ∃ m, Balanced m .black (t.insertKey k v) := by
  have := (balanced_ins k v h).1
  unfold insertKey
  generalize ins k v t = t' at this
  cases this with
  | leaf => exact ⟨_, .leaf⟩
  | red a b => exact ⟨_, .black a b⟩
  | black a b => exact ⟨_, .black a b⟩

theorem balanced_build (entries : List (Nat × String)) : ∃ n, Balanced n .black (build entries) := by
  suffices ∀ t n, Balanced n .black t →
      ∃ m, Balanced m .black (entries.foldl (fun t (k, v) => t.insertKey k v) t) from this _ _ .leaf
  induction entries with
  | nil => exact fun _ n h => ⟨n, h⟩
  | cons e es ih =>
    intro t n h
    obtain ⟨m, h⟩ := balanced_insertKey e.1 e.2 h
    exact ih _ _ h

theorem Balanced.bounds {n c t} (h : Balanced n c t) :
    2 ^ n ≤ size t + 1 ∧ t.depth ≤ 2 * n + (match c with | .red => 1 | .black => 0) := by
  induction h with
  | leaf => simp [size, depth]
  | red _ _ ihl ihr => simp only [size, depth] at *; omega
  | @black n a b _ _ _ _ _ _ ihl ihr =>
    refine ⟨?_, ?_⟩
    · simp only [size, Nat.pow_succ]; omega
    · simp only [depth]; cases a <;> cases b <;> simp only at ihl ihr ⊢ <;> omega

/-- However the keys arrive, the tree is never deeper than twice the logarithm of its size. -/
theorem depth_build (entries : List (Nat × String)) :
    (build entries).depth ≤ 2 * Nat.log2 (size (build entries) + 1) := by
  obtain ⟨n, h⟩ := balanced_build entries
  have ⟨h1, h2⟩ := h.bounds
  have := (Nat.le_log2 (by omega)).mpr h1
  simp only at h2; omega

/-! ## A compiler for arithmetic -/

inductive Term where
  | num (n : Nat)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)

/-- What an expression means. -/
def Term.value : Term → Int
  | num n => n
  | add a b => a.value + b.value
  | sub a b => a.value - b.value
  | mul a b => a.value * b.value

/-- The instructions of a small stack machine. -/
inductive Instr where
  | push (n : Nat)
  | add
  | sub
  | mul

def Term.compile : Term → List Instr
  | num n => [.push n]
  | add a b => a.compile ++ b.compile ++ [.add]
  | sub a b => a.compile ++ b.compile ++ [.sub]
  | mul a b => a.compile ++ b.compile ++ [.mul]

/-- One step of the machine. It is stuck if the stack is too small. -/
def step : Instr → List Int → Option (List Int)
  | .push n, s => some ((n : Int) :: s)
  | .add, b :: a :: s => some ((a + b) :: s)
  | .sub, b :: a :: s => some ((a - b) :: s)
  | .mul, b :: a :: s => some ((a * b) :: s)
  | _, _ => none

def run : List Instr → List Int → Option (List Int)
  | [], s => some s
  | i :: is, s => (step i s).bind (run is)

theorem run_append (p q : List Instr) (s : List Int) :
    run (p ++ q) s = (run p s).bind (run q) := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih => simp only [List.cons_append, run]; cases step i s <;> simp [ih]

theorem run_compile_stack (e : Term) (s : List Int) : run e.compile s = some (e.value :: s) := by
  induction e generalizing s with
  | num n => rfl
  | add a b iha ihb => simp [Term.compile, run_append, iha, ihb, run, step, Term.value]
  | sub a b iha ihb => simp [Term.compile, run_append, iha, ihb, run, step, Term.value]
  | mul a b iha ihb => simp [Term.compile, run_append, iha, ihb, run, step, Term.value]

/-- The compiled program never gets stuck, and leaves the value of the expression. -/
theorem run_compile (e : Term) : run e.compile [] = some [e.value] := run_compile_stack e []

/-- The stack after every instruction, for the page to show. -/
def trace : List Instr → List Int → List (List Int)
  | [], _ => []
  | i :: is, s => match step i s with
    | some s => s :: trace is s
    | none => []

/-! ## Reading an expression

This is ordinary Lean code without a proof. `fuel` is larger than the number of steps. -/

def spaces (s : List Char) : List Char := s.dropWhile (·.isWhitespace)

mutual
def parseSum (fuel : Nat) (s : List Char) : Except String (Term × List Char) := do
  match fuel with
  | 0 => throw "the expression is too long"
  | fuel + 1 =>
    let (a, s) ← parseProduct fuel s
    parseSumRest fuel a s

def parseSumRest (fuel : Nat) (a : Term) (s : List Char) : Except String (Term × List Char) := do
  match fuel, spaces s with
  | 0, _ => throw "the expression is too long"
  | fuel + 1, '+' :: s => let (b, s) ← parseProduct fuel s; parseSumRest fuel (.add a b) s
  | fuel + 1, '-' :: s => let (b, s) ← parseProduct fuel s; parseSumRest fuel (.sub a b) s
  | _, s => return (a, s)

def parseProduct (fuel : Nat) (s : List Char) : Except String (Term × List Char) := do
  match fuel with
  | 0 => throw "the expression is too long"
  | fuel + 1 =>
    let (a, s) ← parseAtom fuel s
    parseProductRest fuel a s

def parseProductRest (fuel : Nat) (a : Term) (s : List Char) : Except String (Term × List Char) := do
  match fuel, spaces s with
  | 0, _ => throw "the expression is too long"
  | fuel + 1, '*' :: s => let (b, s) ← parseAtom fuel s; parseProductRest fuel (.mul a b) s
  | _, s => return (a, s)

def parseAtom (fuel : Nat) (s : List Char) : Except String (Term × List Char) := do
  match fuel, spaces s with
  | 0, _ => throw "the expression is too long"
  | _, [] => throw "something is missing at the end"
  | fuel + 1, '(' :: s =>
    let (a, s) ← parseSum fuel s
    match spaces s with
    | ')' :: s => return (a, s)
    | _ => throw "a closing parenthesis is missing"
  | _, c :: s =>
    if c.isDigit then
      let digits := (c :: s).takeWhile (·.isDigit)
      return (.num (digits.foldl (fun n d => 10 * n + (d.toNat - 48)) 0), (c :: s).dropWhile (·.isDigit))
    else throw s!"unexpected {c}"
end

def parse (s : String) : Except String Term := do
  let (e, rest) ← parseSum (6 * s.length + 6) s.toList
  match spaces rest with
  | [] => return e
  | c :: _ => throw s!"unexpected {c}"

end Demo
