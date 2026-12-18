import AsIf.Optimizations.RootBits

/-! Differential tests only. Accept either NaN sign and any payload. -/
open AsIf AsIf.Fused

def same (f : Format) (x y : Nat) := x == y ||
  (x % f.sign > f.inf && y % f.sign > f.inf)

def check (f : Format) (a b c rn rd sq : Nat) : IO Unit := do
  let nan := f.inf + 1
  let predict m := fma f m nan (read f a) (read f b) (read f c)
  let near := predict .nearest
  let down := predict .downward
  let root := match f.classify a with
    | .nonneg x => if x = 0 then a else RootCompare.sqrt f x
    | _ => nan
  unless same f rn near && same f rd down && same f sq root do
    throw <| IO.userError s!"inputs {a} {b} {c}\nmodel {near} {down} {root}\nCPU {rn} {rd} {sq}"

def main : IO Unit := do
  let input ← IO.getStdin
  for i in [:13312] do
    let l := (← input.getLine).trimAscii.toString
    if i = 0 && l == "skip" then
      IO.println "fused: skipped (requires AVX-512F and FMA)"
      return
    let some [w, a, b, c, rn, rd, sq] := (l.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"missing observation {i}"
    unless w = (if i % 2 = 0 then 32 else 64) &&
        [a, b, c, rn, rd, sq].all (· < 2^w) do
      throw <| IO.userError s!"malformed observation {i}"
    check (if w = 32 then Format.binary32 else Format.binary64) a b c rn rd sq
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "x86: binary32 + binary64, 13312 triples matched FMA {rn,rd} and sqrt {rn}"
