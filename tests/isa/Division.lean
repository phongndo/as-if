import AsIf.Optimizations.Divide

open AsIf AsIf.Division

def same (f : Format) (x y : Nat) :=
  x == y || (x % f.sign > f.inf && y % f.sign > f.inf)

def main : IO Unit := do
  let input ← IO.getStdin
  let formats : Array Format := #[.binary16, .bfloat16, .binary32, .binary64]
  for i in [:16384] do
    let line := (← input.getLine).trimAscii.toString
    let some [k, x, y, q, p, hw] := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"observation {i}"
    let f := formats[i%4]'(Nat.mod_lt i (by decide : 0 < 4))
    unless k == i%4 && [x, y, q, p, hw].all (· < 2*f.sign) do
      throw <| IO.userError s!"format error {i}"
    let d := divide f (f.inf + 1) x y
    let m := mul f (f.inf + 1) x y
    unless same f q d && same f p m && (if k < 2 then hw == 0 else same f hw d) do
      throw <| IO.userError s!"format={k} {x}/{y}: division={d} oracle={q} cpu={hw}\n\
        product={m} oracle={p}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "division: 16384 integer quotients/products and 8192 binary32/64 CPU quotients matched Lean"
