import AsIf.Optimizations.DivideGuard

open AsIf AsIf.Division

def same (f : Format) (x y : Nat) :=
  x == y || (x % f.sign > f.inf && y % f.sign > f.inf)

def main : IO Unit := do
  let input ← IO.getStdin
  for i in [:16384] do
    let line := (← input.getLine).trimAscii.toString
    if i == 0 && line == "skip" then
      IO.println "skipping hardware residuals (FMA unavailable)"
      return
    let some [w, x, y, c, k, m, r, d, t, up, down, z, q, shifted, mixed, pred, second] :=
        (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"observation {i}"
    let f := if i%2 == 0 then Format.binary32 else Format.binary64
    let bias := if i%2 == 0 then 127 else 1023
    unless w == (if i%2 == 0 then 32 else 64) && k == i/2 % bias &&
        [x, y, c, up, down, z, q, mixed].all (· < 2*f.sign) &&
        f.n ≤ c && c < f.inf && k + Dyadic.shift f.n c == f.q+1 &&
        m == f.n*(f.q+1) + Dyadic.mant f.n c &&
        r == f.n*(bias+k) && d == f.n*(bias-k) && t == f.n*(k+1) do
      throw <| IO.userError s!"plan error {i}"
    let a := x ^^^ (y &&& f.sign)
    let b := y % f.sign
    let n := f.inf + 1
    let hi := mul f n a r
    let lo := mul f n b d
    let u := if b < t then hi else a
    let v := if b < t then b else lo
    let h := Fused.fma f .nearest n (Fused.read f (f.pack true m))
      (Fused.read f v) (Fused.read f u)
    let lower := (BitVec.ofNat w b - BitVec.ofNat w (f.n*k)).toNat
    let alt := Fused.fma f .nearest n (Fused.read f (f.pack true (if b < t then m else c)))
      (Fused.read f b) (Fused.read f u)
    let src := divide f n x y
    unless same f hi up && same f lo down && same f z h && same f q src &&
        shifted == lower && same f mixed alt &&
        second == (gt f alt (if b < t then b else lower)).toNat && pred == second &&
        pred == (gt f h v).toNat && pred == (gt f src c).toNat do
      throw <| IO.userError s!"residual {i} x={x} y={y} threshold={c} z={z}/{h} q={q}/{src}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "residual: 16384 plans, products, subtraction, both FMAs, division and decisions matched Lean"
