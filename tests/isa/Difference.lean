import AsIf.Optimizations.DivideDifference

open AsIf AsIf.Division AsIf.Division.Difference

def same (f : Format) (x y : Nat) :=
  x == y || (x % f.sign > f.inf && y % f.sign > f.inf)

def main : IO Unit := do
  let input ← IO.getStdin
  for j in [:16384] do
    let line := (← input.getLine).trimAscii.toString
    if j == 0 && line == "skip" then
      IO.println "skipping signed quotient comparison (FMA unavailable)"
      return
    let some [width,x,y,d,q,a,b,sign,half,one] := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"observation {j}"
    let (f, nan, c, m₂, m₃) := if j < 8192 then
      (Format.binary32, 0x7fc00000, 0x3f000000, 0x40000000, 0x40400000)
    else
      (Format.binary64, 0x7ff8000000000000, 0x3fe0000000000000,
        0x4000000000000000, 0x4008000000000000)
    let diff := NMS.IoU.sub f nan y x
    let quotient := divide f nan x diff
    unless width == (if j < 8192 then 32 else 64) && [x,y,d,q,a,b].all (· < 2*f.sign) &&
        same f d diff && same f q quotient && same f a (residual f m₃ nan x y) &&
        same f b (residual f m₂ nan x y) && sign == (gt f x y).toNat &&
        half == (gt f quotient c).toNat && one == (gt f quotient (c+f.n)).toNat &&
        half == (gt f (adjusted f m₃ nan x y) 0).toNat &&
        one == (gt f (adjusted f m₂ nan x y) 0).toNat do
      throw <| IO.userError s!"difference {j}: {line}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "difference: 8192 pairs per width matched Lean, 1048576 per width matched integer arithmetic"
