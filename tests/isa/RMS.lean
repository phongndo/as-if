import AsIf.Optimizations.RMS

/-! Check hardware rounded division, subsequent square root and all three
integer preimages against the exact numerical reference. -/
open AsIf

def check {f : Format} (l : RMS.Layout f) (d y r t k x q s : Nat) : IO Unit := do
  unless 0 < d && d < f.inf && y ≤ f.inf && x ≤ f.inf do
    throw <| IO.userError s!"invalid d={d} y={y} x={x}"
  let expect := if x = f.inf then f.inf else
    Grid.round f (Grid.value f.n d) (Grid.value f.n x * 2^f.q)
  let sqrt := RootCompare.sqrt f expect
  let cut := RMS.rootCut l y
  let quotient := RMS.divCut l d y
  let combined := RMS.threshold l d y
  unless r = cut && t = quotient && k = combined && q = expect && s = sqrt do
    throw <| IO.userError s!"d={d} y={y} x={x}\nC: {r} {t} {k} {q} {s}\n\
      Lean: {cut} {quotient} {combined} {expect} {sqrt}"

def main : IO Unit := do
  let input ← IO.getStdin
  for i in [:8192] do
    let line := (← input.getLine).trimAscii.toString
    let some [w, d, y, r, t, k, x, q, s] := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"observation {i}"
    unless w = (if i % 2 = 0 then 32 else 64) do throw <| IO.userError s!"width {i}"
    if w = 32 then check RMS.single d y r t k x q s
    else check RMS.double d y r t k x q s
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "RMS: 8192 binary32/64 hardware /, sqrt and C cuts matched Lean"
