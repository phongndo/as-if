import AsIf.Optimizations.OddBits

open AsIf AsIf.Fused AsIf.Odd

def same (f : Format) (x y : Nat) : Bool :=
  x == y || (x % f.sign > f.inf && y % f.sign > f.inf)

def check {f : Format} (h : Extension f .binary32)
    (a b c x y z lo hi row oracle : Nat) : IO Unit := do
  let g := Format.binary32
  let ext := widen h (g.inf + 1)
  unless same g (ext a) x && same g (ext b) y && same g (ext c) z do
    throw <| IO.userError s!"widen {a} {b} {c}: {x} {y} {z}"
  let l := fma g .downward (g.inf + 1) (read g x) (read g y) (read g z)
  let u := fmaUp g (g.inf + 1) (read g x) (read g y) (read g z)
  let answer := fma f .nearest (f.inf + 1) (read f a) (read f b) (read f c)
  unless same g l lo && same g u hi && same f answer row && same f answer oracle do
    throw <| IO.userError s!"{a} {b} {c}: model {l} {u} {answer}, CPU {lo} {hi} {row}, oracle {oracle}"

def main : IO Unit := do
  let input ← IO.getStdin
  for i in [:16384] do
    let line := (← input.getLine).trimAscii.toString
    let some [bf, a, b, c, x, y, z, lo, hi, row, oracle] := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"missing observation {i}"
    unless bf == i / 8192 && [a, b, c, row, oracle].all (· < 2^16) &&
        [x, y, z, lo, hi].all (· < 2^32) do
      throw <| IO.userError s!"malformed observation {i}"
    if bf = 0 then check half a b c x y z lo hi row oracle
    else check bfloat a b c x y z lo hi row oracle
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "odd: 16384 triples matched widening, FMA {rd,ru}, compiled output and integer oracle"
