/-! Floating-point numbers. The results are printed with all their bits. -/

namespace Examples

def bits (x : Float) : String := s!"{x}/{x.toBits}"

/-- Operations on one number. -/
def floatLine (x : Float) : String :=
  let (m, e) := x.frExp
  s!"{bits x}: {bits (-x)} {bits x.abs} {bits x.sqrt} {bits x.floor} {bits x.ceil} {bits x.round} {bits x.trunc} {bits m} {e} \
    {x.isNaN} {x.isInf} {x.isFinite} {x.toUInt8} {x.toUInt16} {x.toUInt32} {x.toUInt64} {x.toUSize} \
    {x.toInt8} {x.toInt16} {x.toInt32} {x.toInt64} {x.toISize} \
    {[0, 1, -1, 52, -52, 53, -1000, 1000, -1074, 2100, -2200, 2 ^ 40, -2 ^ 40, 2 ^ 80, -2 ^ 80].map fun n => (x.scaleB n).toBits}"

/-- Operations on several numbers. -/
def floatLine2 (x y z : Float) : String :=
  s!"{bits x} {bits y}: {bits (x + y)} {bits (x - y)} {bits (x * y)} {bits (x / y)} {bits (x.fmod y)} {bits (x.remainder y)} {bits (x.nextAfter y)} \
    {bits (x.fma y z)} {bits (x.minimum y)} {bits (x.maximum y)} {bits (x.minimumNumber y)} {bits (x.maximumNumber y)} \
    {x == y} {decide (x < y)} {decide (x ≤ y)} {x != y}"

def floatEdges : List Float := [
  0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 1.5, 2.5, -2.5, 0.49999999999999994, 0.1, 1e-7, 0.0000005, 0.0000015, 2.5e-7, 127.9, 128.0, -128.9, -129.0, 255.5, 65535.9,
  2147483647.5, 2147483648.0, -2147483648.9, 4294967295.9, 4503599627370495.5, 4503599627370497.0, 9007199254740993.0, 9223372036854775807.0,
  -9223372036854775808.0, 1.8446744073709552e19, 1e22, 1e23, 1e300, -1e300, 1.7976931348623157e308, 2.2250738585072014e-308, 2.225073858507201e-308, 5e-324, -5e-324,
  3.0, 7.0, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0]

def intToFloat (a : UInt64) : String :=
  s!"{bits a.toFloat} {bits a.toUInt32.toFloat} {bits a.toUInt16.toFloat} {bits a.toUInt8.toFloat} {bits a.toUSize.toFloat} \
    {bits a.toInt64.toFloat} {bits a.toInt64.toInt32.toFloat} {bits a.toInt64.toInt16.toFloat} {bits a.toInt64.toInt8.toFloat} {bits a.toInt64.toISize.toFloat} \
    {bits (Float.ofNat a.toNat)} {bits (Float.ofInt (-(a.toNat : Int)))} {bits (Float.ofNat (a.toNat ^ 5))} {bits (Float.ofScientific a.toNat true (a % 330).toNat)}"

@[noinline] def scaleAll (xs : FloatArray) (k : Float) : FloatArray := Id.run do
  let mut xs := xs
  for i in [0:xs.size] do xs := xs.set! i (xs.get! i * k)
  return xs

/-- The average, spread and an updated copy of a list of numbers. -/
def summary (xs : FloatArray) : String :=
  let n := xs.size.toFloat
  let mean := xs.foldl (init := 0.0) (· + ·) / n
  let var := xs.foldl (init := 0.0) (fun a x => a + (x - mean) * (x - mean)) / n
  let ys := scaleAll xs 2.0
  s!"{mean} {var.sqrt} {xs.data} {ys.data} {(ys.push 1.0).size} {xs.usize} {xs.get! 1000}"

structure Point where
  x : Float
  y : Float
  tag : UInt8
  deriving Repr

def Point.turn (p : Point) : Point := { p with x := -p.y, y := p.x }

/-- Results that round once only if the arithmetic is careful: into the subnormal range, or
exactly between two numbers. -/
def roundingLines (x y : Float) : String :=
  let small (n : Int) := x.scaleB n
  s!"{[-1023, -1030, -1041, -1052, -1060, -1066].map fun n => ((small n).toBits, (small (n + 500)).scaleB (-500) |>.toBits)} \
    {[-1030, -1045, -1060].map fun n => ((small (n + 500)).fma (y.scaleB (-500)) (small (n - 3))).toBits} \
    {[(3, 2), (5, 2), (7, 2), (1, 2), (9, 6), (15, 6)].map fun (a, b) => ((Float.ofBits a).remainder (Float.ofBits b)).toBits} \
    {[0, 1, 1023, 1024, 1025, 2047, 2048, 3071, 3072, 3073].map fun d => ((0x8000000000000000 + d : UInt64).toFloat.toBits, (0xc000000000000000 + d : UInt64).toFloat.toBits)}"

/-- Numbers just beside the middle between two subnormal numbers. Rounding to 53 bits first would
move them to the middle, and then to the wrong side. -/
def roundedTwice : String :=
  let below := (List.range 40).map fun i =>
    let s : Nat := i + 8
    (((2 ^ 52 + 2 ^ (s + 1) + 2 ^ s - 1 : Nat).toFloat.scaleB (-60)).scaleB (-1015 - Int.ofNat s)).toBits
  let x := (2 ^ 52 + 1 : Nat).toFloat.scaleB (-564)
  s!"{below} {(x.fma x 0.0).toBits} {(x.fma (-x) 0.0).toBits}"

def floatReport (r : Array UInt64) : List String := Id.run do
  let mut out := #[]
  let n := r.size
  for x in floatEdges do
    out := out.push s!"float {floatLine x}"
    for y in floatEdges do out := out.push s!"float2 {floatLine2 x y (if x < y then 1e-30 else -x * y)}"
  for i in [0:n] do
    let (a, b, c) := (r[i]!, r[(i + 1) % n]!, r[(i + 2) % n]!)
    -- Any bits, and numbers of similar size.
    let near (w : UInt64) := Float.ofBits ((w &&& (0x800fffffffffffff : UInt64)) ||| ((1015 + w % 17) <<< (52 : UInt64)))
    for (x, y, z) in [(Float.ofBits a, Float.ofBits b, Float.ofBits c), (near a, near b, near c), (near a, near b, -near a * near b), (Float.ofBits a, near b, 0.0)] do
      out := out.push s!"float {floatLine x} float2 {floatLine2 x y z}"
    out := out.push s!"tiny {floatLine (Float.ofBits (a >>> (12 + a % 50)))} {floatLine2 (Float.ofBits (a >>> 12)) (Float.ofBits (b >>> 13)) (Float.ofBits c)}"
    out := out.push s!"rounding {roundingLines (near a) (near b)}"
    out := out.push s!"convert {intToFloat a} {intToFloat (a >>> (b % 64))}"
    out := out.push s!"parts {(Float.ofBits a).toBits == a} {(near a * 1000.0).toUInt64} {(near a * 1000.0).toInt32} {(near a).toString} {repr (near b)}"
  let xs : FloatArray := ⟨r.map fun w => (w % 1000).toFloat / 8.0⟩
  let p : Point := { x := 1.5, y := 2.5, tag := 7 }
  out := out.push s!"twice {roundedTwice}"
  out := out.push s!"floats {summary xs} {repr p.turn.turn} {repr p.turn}"
  return out.toList

/-- Functions of the C library, whose last digits depend on the library. -/
def libmTable (r : Array UInt64) : List (String × List UInt64) :=
  let fs : List (String × (Float → Float)) := [
    ("sin", Float.sin), ("cos", Float.cos), ("tan", Float.tan), ("asin", fun x => (x / 1000.0).asin), ("acos", fun x => (x / 1000.0).acos), ("atan", Float.atan),
    ("sinh", Float.sinh), ("cosh", Float.cosh), ("tanh", Float.tanh), ("asinh", Float.asinh), ("acosh", Float.acosh), ("atanh", fun x => (x / 1000.0).atanh),
    ("exp", Float.exp), ("expm1", Float.expm1), ("log", Float.log), ("log1p", Float.log1p), ("log2", Float.log2), ("log10", Float.log10), ("cbrt", Float.cbrt),
    ("pow", fun x => x.abs.pow 1.7), ("atan2", fun x => x.atan2 3.7), ("hypot", fun x => x.hypot 12.3)]
  let inputs := floatEdges ++ (r.map fun w => (w % 100000000).toInt64.toFloat / 1000000.0 - 50.0).toList
  fs.map fun (n, f) => (n, inputs.map fun x => (f x).toBits)

/-- The distance between two points. -/
def distance (p q : Point) : Float := ((p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y)).sqrt

def average (xs : FloatArray) : Option Float :=
  if xs.size == 0 then none else some (xs.foldl (· + ·) 0.0 / xs.size.toFloat)

end Examples
