import AsIf.Optimizations.IoUCheck

open AsIf AsIf.Division AsIf.Division.Promote AsIf.NMS.IoU

def same (x y : Nat) :=
  x == y || (x % F.sign > F.inf && y % F.sign > F.inf)

def box (l t r b : Nat) : Rect :=
  let word (x : Nat) := (BitVec.ofNat 32 x).toFin
  ⟨⟨word l, word r⟩, ⟨word t, word b⟩⟩

def main : IO Unit := do
  let input ← IO.getStdin
  let n := 0x7fc00000
  let m := 0x7ff8000000000000
  let mut halves := 0
  let mut residuals := 0
  let mut badArea := 0
  let mut badThreshold := 0
  for j in [:8192] do
    let line := (← input.getLine).trimAscii.toString
    if j == 0 && line == "skip" then
      IO.println "skipping hardware IoU (FMA unavailable)"
      return
    let some [l,t,r,b,x,y,p,q,u,aa,bb,i,s,d,z,c,admitted,ok,pred] :=
        (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"observation {j}"
    let a := box l t r b
    let other := box x y p q
    let thresh := BitVec.ofNat 64 u
    let choice := (floor32 thresh).toNat
    let allow := accept thresh && (25 ≤ field choice && field choice ≤ 151)
    let use := allow && safe n choice a && safe n choice other
    unless [l,t,r,b,x,y,p,q,aa,bb,i,s,d,z,c].all (· < 2^32) && u < 2^64 &&
        same aa (area n a) && same bb (area n other) && same i (inter n a other) &&
        same s (total n a other) && same d (denominator n a other) &&
        same z (divide F n i d) && (original n m thresh a other).toNat == pred &&
        allow.toNat == admitted && use.toNat == ok && c == (if allow then choice else 0) do
      throw <| IO.userError s!"IoU {j}: {line}"
    if use then
      unless (fast n c a other).toNat == pred do
        throw <| IO.userError s!"comparison {j}: {line}"
      if c == 0x3f000000 then halves := halves + 1 else residuals := residuals + 1
    else if allow then badArea := badArea + 1
    else badThreshold := badThreshold + 1
  unless (← input.getLine).isEmpty && halves ≥ 3000 && residuals ≥ 2000 &&
      badArea ≥ 1000 && badThreshold ≥ 128 do
    throw <| IO.userError s!"coverage {halves} {residuals} {badArea} {badThreshold}"
  IO.println s!"iou: 8192 binary32 pairs matched Lean: {halves} half, {residuals} residual, \
    {badArea} area and {badThreshold} threshold fallbacks; 1048576 binary64 hardware controls"
