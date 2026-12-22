import Regex

/-! # A regex tester

`demo/site/regex.html` uses lean-regex through these functions. -/

namespace RegexDemo

def compile (pattern : String) (backtrack : Bool) : Except String Regex :=
  match Regex.parse pattern with
  | .ok r => .ok { r with useBacktracker := backtrack }
  | .error e => .error (toString e)

/-- For every match, where its groups start and end in the UTF-8 bytes of the text. Group 0 is the
whole match, and a group is `none` if it takes no part in the match. -/
def search (pattern text : String) (backtrack : Bool) :
    Except String (Array (Array (Option (Nat × Nat)))) := do
  let r ← compile pattern backtrack
  return (r.captureAll text).map fun g =>
    (Array.range (r.maxTag / 2 + 1)).map fun i =>
      (g.get i).map fun s => (s.startInclusive.offset.byteIdx, s.endExclusive.offset.byteIdx)

/-! ## Output to compare with native Lean -/

/-- A generator of random numbers. -/
abbrev Rand := StateM UInt64

def below (n : Nat) : Rand Nat := do
  let mut x ← get
  x := x ^^^ (x <<< 13)
  x := x ^^^ (x >>> 7)
  x := x ^^^ (x <<< 17)
  set x
  return (x >>> 11).toNat % n

def pick (xs : Array String) : Rand String := return xs[← below xs.size]!

def alphabet : Array String :=
  "aabbcAB1_ -\nßΣσςé日😀kK\u212a".toList.toArray.map String.singleton

def literal : Rand String := do
  let c ← pick alphabet
  return if c == "\n" then "\\n" else c

def characterClass : Rand String := do
  let mut s := if (← below 3) == 0 then "[^" else "["
  for _ in [0:1 + (← below 3)] do
    let l ← literal
    s := s ++ (← pick #[if l == "-" then "\\-" else l, "a-c", "A-Z", "0-9", "\\w", "\\d", "\\s", "\\W", "α-ω", "[b-k]", "[^a]"])
  if (← below 7) == 0 then s := s ++ (← pick #["&&", "--", "||", "~~"]) ++ "[a-k\\d]"
  return s ++ "]"

def randomPattern : Nat → Rand String
  | 0 => atom
  | n + 1 => do
    let k ← below 100
    if k < 20 then atom
    else if k < 50 then return (← randomPattern n) ++ (← randomPattern n)
    else if k < 65 then
      let s := (← randomPattern n) ++ "|" ++ (← randomPattern n)
      pick #[s, s!"({s})", s!"(?:{s})"]
    else if k < 92 then
      let x ← randomPattern n
      let x ← if x.length == 1 then pure x else pick #[s!"({x})", s!"(?:{x})"]
      return x ++ (← pick #["*", "+", "?", "{2}", "{1,3}", "{0,2}", "{2,}"]) ++ (← pick #["", "", "?"])
    else if k < 97 then return s!"(?i:{← randomPattern n})"
    else return s!"({← randomPattern n})"
where
  atom : Rand String := do
    match ← below 5 with
    | 0 | 1 => literal
    | 2 => characterClass
    | _ => pick #[".", "\\w", "\\d", "\\s", "\\b", "\\B", "^", "$", "\\W", "\\S"]

def randomCase : Rand (String × String) := do
  let mut p ← randomPattern (1 + (← below 5))
  if (← below 20) == 0 then
    -- Often an invalid pattern.
    let i ← below (p.length + 1)
    p := String.ofList (p.toList.take i) ++ (← pick #["(", ")", "[", "]", "{", "}", "*", "\\", "|", "?"]) ++
      String.ofList (p.toList.drop i)
  if (← below 10) == 0 then p := "(?i)" ++ p
  let mut t := ""
  for _ in [0:← below 26] do t := t ++ (← pick alphabet)
  return (p, t)

/-- Patterns that need care, most of them from the tests of lean-regex. -/
def fixedCases : Array (String × String) := #[
  ("", "aé"), ("a*", "baac"), ("bool|boolean", "boolean"), ("|x", "x"), ("b|", "abc"), ("(?:|a)*", "aaa"),
  ("(a|b)*c|(a|ab)*c", "aabac"), ("(a*)*b", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"), ("(a*)+", "b"),
  ("(\\d{4})-(\\d{2})-(\\d{2})", "2026-12-22 and 1999-01-31"), ("\\b\\w+\\b", "one two\nthree"),
  ("^a|b$", "ab"), ("(?i)straße|ΣΑΣ|k", "STRASSE straße σας \u212a"), ("[^\\W\\d_]+", "ab1_é"),
  ("[a-z&&[^aeiou]]+", "consonants"), ("(a)|(b)", "ab"), ("x{2,1}", ""), ("(", ""), ("[", ""), ("a**", "aa"),
  ("\\", ""), ("(?=a)", "a"), ("\\1", "a"), ("[[:alpha:]]", "a"), ("\\x41\\u{e9}", "Aé")]

def codes (s : String) : String := ".".intercalate (s.toList.map (toString ·.toNat))

def report (seed : UInt64) (count : Nat) : Array String := Id.run do
  let (cases, _) := (Array.range count).mapM (fun _ => randomCase) |>.run (seed * 2 + 1)
  let mut out := #[]
  for (p, t) in fixedCases ++ cases do
    out := out.push s!"{codes p} {codes t}"
    for backtrack in [false, true] do
      out := out.push <| match search p t backtrack with
        | .error e => s!"error {e}"
        | .ok ms => " ".intercalate <| ms.toList.map fun g => ",".intercalate <| g.toList.map fun
          | some (a, b) => s!"{a}-{b}"
          | none => "."
    if let .ok r := compile p false then
      out := out.push (codes (r.replaceAll t "<é>"))
      out := out.push (" ".intercalate ((r.split t).toList.map (codes ·.copy)))
  return out

end RegexDemo
