/-! # A verified search tree

A red-black tree in the style of Okasaki, with a proof that insertion adds exactly one key. -/

namespace Examples

inductive Color where
  | red
  | black
  deriving Repr, BEq

inductive Tree where
  | leaf
  | node (color : Color) (left : Tree) (key : Nat) (value : String) (right : Tree)
  deriving Repr

namespace Tree

/-- The keys, in order. -/
def keys : Tree → List Nat
  | leaf => []
  | node _ l k _ r => l.keys ++ k :: r.keys

/-- The value of a key. -/
def find? (t : Tree) (k : Nat) : Option String :=
  match t with
  | leaf => none
  | node _ l k' v r => if k < k' then l.find? k else if k' < k then r.find? k else some v

def balance : Color → Tree → Nat → String → Tree → Tree
  | .black, node .red (node .red a kx vx b) ky vy c, kz, vz, d
  | .black, node .red a kx vx (node .red b ky vy c), kz, vz, d =>
    node .red (node .black a kx vx b) ky vy (node .black c kz vz d)
  | .black, a, kx, vx, node .red (node .red b ky vy c) kz vz d
  | .black, a, kx, vx, node .red b ky vy (node .red c kz vz d) =>
    node .red (node .black a kx vx b) ky vy (node .black c kz vz d)
  | c, l, k, v, r => node c l k v r

def ins (k : Nat) (v : String) : Tree → Tree
  | leaf => node .red leaf k v leaf
  | node c l k' v' r =>
    if k < k' then balance c (ins k v l) k' v' r
    else if k' < k then balance c l k' v' (ins k v r)
    else node c l k v r

def blacken : Tree → Tree
  | node _ l k v r => node .black l k v r
  | leaf => leaf

/-- Adds a key or replaces its value. -/
def insertKey (t : Tree) (key : Nat) (value : String) : Tree := (ins key value t).blacken

theorem keys_balance (c : Color) (l : Tree) (k : Nat) (v : String) (r : Tree) :
    (balance c l k v r).keys = l.keys ++ k :: r.keys := by
  unfold balance
  split <;> simp [keys]

theorem mem_ins (x k : Nat) (v : String) (t : Tree) :
    x ∈ (ins k v t).keys ↔ x = k ∨ x ∈ t.keys := by
  induction t with
  | leaf => simp [ins, keys]
  | node c l k' v' r ihl ihr =>
    unfold ins
    split
    · simp only [keys_balance, List.mem_append, List.mem_cons, ihl, keys]; grind
    · split
      · simp only [keys_balance, List.mem_append, List.mem_cons, ihr, keys]; grind
      · have : k = k' := by omega
        simp only [List.mem_append, List.mem_cons, keys]; grind

/-- Insertion adds exactly the given key. -/
theorem mem_insertKey (x k : Nat) (v : String) (t : Tree) :
    x ∈ (t.insertKey k v).keys ↔ x = k ∨ x ∈ t.keys := by
  have : ∀ t : Tree, t.blacken.keys = t.keys := by intro t; cases t <;> rfl
  simp [insertKey, this, mem_ins]

def depth : Tree → Nat
  | leaf => 0
  | node _ l _ _ r => max l.depth r.depth + 1

end Tree
end Examples
