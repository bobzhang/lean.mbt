import Examples.Report

/-! # Deep recursion

Functions whose recursion is as deep as their argument, in every way that the translator has to
find: `--limit-depth` must turn a stack overflow into an error for each of them. -/

namespace Deep

/-- Keeps many variables on the stack during the call. -/
def wide (n a b c d e f g h : Nat) : Nat :=
  match n with
  | 0 => a + b + c + d + e + f + g + h
  | n + 1 =>
    let (p, q, r, s) := (a + b, b * c, c + d, d * e)
    let (t, u, v, w) := (e + f, f + 3, g + h, h + a)
    let (i, j, k, l) := (a % 7 + n, b % 5 + n, c % 3 + n, d % 11 + n)
    let x := wide n (a % 100) (b % 100) (c % 100) (d % 100) (e % 100) (f % 100) (g % 100) (h % 100)
    (x + p + q * 2 + r + s * 3 + t + u * 5 + v + w * 7 + i + j * 2 + k + l * 3 + a + b + c + d + e + f + g + h) % 1000003
def wideSum (n : Nat) : Nat := wide n 1 2 3 4 5 6 7 8

/-- Only calls closures: no function calls itself. -/
def compose : Nat → (Nat → Nat) → Nat → Nat
  | 0, f => f
  | n + 1, f => compose n (fun x => f (x + 1) + 1)
def composed (n : Nat) : Nat := compose n (· * 2) 1

/-- Recursion below a function of the library. -/
inductive Rose where
  | node (value : Nat) (children : List Rose)
partial def Rose.sum : Rose → Nat
  | .node v cs => v + (cs.map Rose.sum).foldl (· + ·) 0
def tower (n : Nat) : Rose := (List.range n).foldl (fun t i => .node i [t]) (.node 0 [])
def towerSum (n : Nat) : Nat := (tower n).sum

/-- A deep argument, and a deep result. -/
def roseValue : Rose → Nat | .node v _ => v
def roseTower (n : Nat) : Rose := tower n

/-- In a monad the recursion goes through `bind`. -/
def countdown : Nat → StateT Nat (Except String) Nat
  | 0 => do
    if (← get) % 2 == 7 then throw "never"
    return 0
  | n + 1 => do modify (· + 2); let x ← countdown n; return x + (← get)
def countdownFrom (n : Nat) : Except String Nat := (countdown n).run' 0

mutual
def ping (n : Nat) (s : String) : Nat := match n with | 0 => s.length | n + 1 => pong n s + 1
def pong (n : Nat) (s : String) : Nat := match n with | 0 => 1 | n + 1 => ping n s + 2
end

def addUp : Nat → Nat | 0 => 0 | n + 1 => addUp n + n % 3
/-- Evaluating this constant goes deep, too deep for wasm and js. -/
@[noinline] def constant : Nat := addUp 100000
def usesConstant (n : Nat) : Nat := if n > 5 then constant + n else n

/-- Every thunk evaluates the one before. -/
def lazyChain (n : Nat) : Nat :=
  ((List.range n).foldl (fun (t : Thunk Nat) i => .mk fun _ => t.get + i % 3) (.pure 1)).get

/-- Its thunk stays the same from call to call. -/
def lazySum : Thunk Nat := .mk fun _ => addUp 300
def usesLazySum (n : Nat) : Nat := lazySum.get + n

/-- Not deep, however large the argument is. -/
def loop (n : Nat) (acc : Nat := 0) : Nat := match n with | 0 => acc | n + 1 => loop n ((acc + n) % 1000003)
def looped (n : Nat) : Nat := loop n

/-- Returns the results of all functions that take a number. -/
def deepReport (n : Nat) : List Nat :=
  [wideSum n, composed n, towerSum n, (countdownFrom n).toOption.getD 0, ping n "abc", addUp n, looped n]

end Deep
