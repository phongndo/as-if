import AsIf.MathCore.ErfcInvAll
import AsIf.MathCore.ErfInvStart

/-!
The checks behind `erfcinvf` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.ErfcInv
open ErfInv MathCore EFT EFT.Lane Alg Packed Grid Mills

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The strips -/

/-- A strip with listed midpoints. -/
def one : Strip := tail0.getD 1 quarter.2
noncomputable def clears (s : Strip) : Bool := lanes 178 6 15 fun ok => s.clear ok side
noncomputable def runsAt (s : Strip) : Bool := s.runs side (tailCode hard)
def onBand (f : Erf.Band → Erf.Band) (s : Strip) : Strip := { s with band := f s.band }

theorem one_accepted : clears one = true ∧ runsAt one = true ∧ one.band.skip ≠ [] := by decide +kernel
/-- The listed inputs are really close to midpoints. -/
theorem needs_listed : clears (onBand (fun b => { b with skip := [] }) one) = false := by decide +kernel
/-- Eight times the distance is not true, and a quarter of it is not enough. -/
theorem needs_distance : clears (onBand (fun b => { b with D := 8*b.D }) one) = false ∧
    clears (onBand (fun b => { b with D := b.D/4 }) one) = false := by decide +kernel
/-- Midpoints of the next binades are not midpoints here, and the grid of the inputs is not coarser or finer. -/
theorem needs_grid : clears { one with g := one.g+1 } = false ∧ clears { one with g := one.g-1 } = false ∧
    clears { one with H := one.H+1 } = false ∧ clears { one with H := one.H-1 } = false := by decide +kernel
/-- The polynomial belongs to its point of the table. -/
theorem needs_point : clears { one with i := one.i+1 } = false ∧ clears { one with i := one.i-1 } = false := by decide +kernel
/-- The lanes must hold the carries, and all coefficients must be there. -/
theorem needs_lanes : (lanes (178-40) 6 15 fun ok => one.clear ok side) = false ∧ (lanes 178 (6-1) 15 fun ok => one.clear ok side) = false := by
  decide +kernel
/-- Sixteen times the error of the code would be too much. -/
theorem needs_error : (lanes 178 6 15 fun ok => one.clear ok { side with base := 16*side.base, slope := 16*side.slope, wide := 16*side.wide, mid := 16*side.mid }) = false := by
  decide +kernel
/-- The constant factor in front of the integral is needed. -/
theorem needs_factor : one.runs { side with K := side.K + side.K/2^20 } (tailCode hard) = false := by decide +kernel
/-- A result that is one unit off is on the wrong side of a listed midpoint. -/
theorem needs_result : one.runs side (fun H z k => (tailCode hard) H z fun y => k (y+1#32) && k (y-1#32)) = false := by decide +kernel
/-- A list without one of its strips leaves a gap. -/
theorem cover_needs_strips : adjacent 1092647649 (tailStrips.drop 1) 1062222918 = false ∧ adjacent 1092647649 tailStrips.dropLast 1062222918 = false ∧
    adjacent 1062222923 (midStrips.drop 1) 847249408 = false ∧ adjacent 1062222923 midStrips.dropLast 847249408 = false := by decide +kernel

/-! ### The table -/

/-- The arithmetic is wrong for every input in the table of the function. -/
theorem table_needed : (ASIF_HARD_ERFCINV.all fun l => tailF (Sincos.splitOf (at1 l 0#32)).1 (Sincos.splitOf (at1 l 0#32)).2 fun a b => outK a b fun y => !(y == at1 l 1#32)) = true := by
  decide +kernel
/-- The entries of the table have no other accepted value. -/
theorem table_exact : (rows.all fun r => !(onBand (fun b => { b with lo := b.lo+1 }) r.2).exact side r.1 &&
    !(onBand (fun b => { b with lo := b.lo-1 }) r.2).exact side r.1) = true := by decide +kernel
/-- The first value is not accurate enough for a tolerance of a tenth. -/
theorem start_needs_error : nearOk 40 (relOf 40) = true ∧ nearOk 40 (relOf 40/12) = false ∧ farOk 200 16 = true ∧ farOk 200 1 = false := by
  decide +kernel

end AsIf.ErfcInv
