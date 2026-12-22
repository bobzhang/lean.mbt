import RegexDemo

/-- Prints the report for every seed. -/
def main (seeds : List String) : IO Unit := do
  for s in seeds do
    for l in RegexDemo.report s.toNat!.toUInt64 1000 do IO.println l
