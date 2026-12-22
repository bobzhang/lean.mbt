import Examples

/-! Prints what native Lean computes, for comparison with the translated code. -/

open Examples

def timed (name : String) (f : Unit → String) : IO Unit := do
  let start ← IO.monoMsNow
  let r ← IO.lazyPure f
  IO.println s!"{name} {r} {(← IO.monoMsNow) - start}ms"

def main (args : List String) : IO Unit := do
  match args with
  | ["bench", n] =>
    let n := n.toNat!
    timed "bench" fun _ => toString (bench n)
    timed "tree" fun _ => toString (benchTree n)
    timed "sort" fun _ => toString (insertionSort (((randoms 5 3000).map (·.toNat)).toList)).length
  | ["libm"] =>
    for (f, xs) in libmTable (randoms 1 2000) do IO.println s!"{f} {xs}"
  | seeds =>
    for s in seeds do
      for l in report s.toNat!.toUInt64 (20 + s.toNat! % 50) do IO.println l
