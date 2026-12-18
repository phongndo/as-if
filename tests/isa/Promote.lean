import AsIf.Optimizations.DividePromote

open AsIf AsIf.Division AsIf.Division.Promote

def same (f : Format) (x y : Nat) :=
  x == y || (x % f.sign > f.inf && y % f.sign > f.inf)

def main : IO Unit := do
  let input ← IO.getStdin
  let n := 0x7fc00000
  let m := 0x7ff8000000000000
  let mut admitted := 0
  for i in [:16384] do
    let line := (← input.getLine).trimAscii.toString
    let some [x, y, u, ok, c, mid, q, wide, prod, pred] := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"observation {i}"
    let a := BitVec.ofNat 32 x
    let b := BitVec.ofNat 32 y
    let t := BitVec.ofNat 64 u
    let d := divide F n x y
    let extend := Odd.widen single.toExtension m
    unless [x,y,c,q].all (· < 2^32) && [u,mid,wide,prod].all (· < 2^64) &&
        (accept t).toNat == ok && same F d q && same G (extend d) wide &&
        (gt G (extend d) u).toNat == pred &&
        (Promote.filter n m m m m a b t).toNat == pred do
      throw <| IO.userError s!"promoted quotient {i}: {x}/{y} > {u}"
    if ok == 1 then
      admitted := admitted + 1
      unless c == (floor32 t).toNat && mid == (middle64 t).toNat &&
          mid == (midpoint64 (BitVec.ofNat 32 c)).toNat && (gt F d c).toNat == pred &&
          same G (mul G m (extend (absolute b).toNat) mid) prod &&
          (c != 0x3f000000 || (powerLane F 1 0x40000000 n a b).toNat == pred) do
        throw <| IO.userError s!"threshold {i}: {u} floor={c} midpoint={mid}"
    else if c != 0 || mid != 0 || prod != 0 then
      throw <| IO.userError s!"unexpected fast path {i}"
  unless (← input.getLine).isEmpty && admitted ≥ 8192 && admitted < 16384 do
    throw <| IO.userError s!"bad coverage ({admitted})"
  IO.println s!"promote: 16384 quotients matched Lean, {admitted} cutoffs, midpoints and products"
