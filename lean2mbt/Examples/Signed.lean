/-! Signed fixed-width integers. -/

namespace Examples

/-- What there is to know about two numbers of a signed type. -/
macro "signedLine% " a:ident b:ident : term => `(
  s!"{$a} {$b}: {$a + $b} {$a - $b} {$a * $b} {$a / $b} {$a % $b} {$a &&& $b} {$a ||| $b} {$a ^^^ $b} {$a <<< $b} {$a >>> $b} \
    {~~~$a} {-$a} {($a).abs} {$a == $b} {decide ($a < $b)} {decide ($a ≤ $b)} {($a).toInt} {($a).toInt * 3} {repr (compare $a $b)}")

def signedLines (a b : Int) : String :=
  let (a8, b8) := (a.toInt8, b.toInt8)
  let (a16, b16) := (a.toInt16, b.toInt16)
  let (a32, b32) := (a.toInt32, b.toInt32)
  let (a64, b64) := (a.toInt64, b.toInt64)
  let (az, bz) := (ISize.ofInt a, ISize.ofInt b)
  s!"i8 {signedLine% a8 b8}; i16 {signedLine% a16 b16}; i32 {signedLine% a32 b32}; i64 {signedLine% a64 b64}; isize {signedLine% az bz}; \
    to {a8.toInt16} {a8.toInt32} {a8.toInt64} {a8.toISize} {a16.toInt8} {a16.toInt32} {a16.toInt64} {a16.toISize} \
    {a32.toInt8} {a32.toInt16} {a32.toInt64} {a32.toISize} {a64.toInt8} {a64.toInt16} {a64.toInt32} {a64.toISize} \
    {az.toInt8} {az.toInt16} {az.toInt32} {az.toInt64}; \
    nat {Int8.ofNat a.natAbs} {Int16.ofNat a.natAbs} {Int32.ofNat a.natAbs} {Int64.ofNat a.natAbs} {ISize.ofNat a.natAbs}; \
    bool {(decide (a < b)).toInt8} {(decide (a < b)).toInt16} {(decide (a < b)).toInt32} {(decide (a < b)).toInt64} {(decide (a < b)).toISize}"

/-- Numbers where a width ends. -/
def signedEdges : List Int :=
  [0, 1, -1, 2, -3, 7, 8, 100, -100, 127, 128, -128, -129, 255, 32767, 32768, -32768, 2 ^ 31 - 1, 2 ^ 31, -2 ^ 31, 2 ^ 63 - 1, 2 ^ 63, -2 ^ 63,
   -2 ^ 63 - 1, 2 ^ 64 - 1, -2 ^ 64 + 5, 10 ^ 30, -10 ^ 30]

def signedReport (r : Array UInt64) : List String := Id.run do
  let mut out := #[]
  for a in signedEdges do for b in signedEdges do out := out.push s!"signed {signedLines a b}"
  for i in [0:r.size - 1] do
    let (a, b) := (r[i]!.toInt64.toInt, r[i + 1]!.toInt64.toInt)
    out := out.push s!"signed {signedLines a b}"
    out := out.push s!"signed {signedLines (a >>> (b % 64).toNat) (b % 40 - 20)}"
  return out.toList

/-- The middle of two numbers, without overflow. -/
def middle32 (a b : Int32) : Int32 := (a &&& b) + ((a ^^^ b) >>> 1)

/-- Adds two small numbers and stops at the ends of the range. -/
def addClamped (a b : Int8) : Int8 :=
  let s := a.toInt16 + b.toInt16
  if s > 127 then 127 else if s < -128 then -128 else s.toInt8

end Examples
