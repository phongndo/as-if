import AsIf.MathCore.NormcdfInvAll

/-!
The checks behind `normcdfinvf` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.NormcdfInv
open ErfInv MathCore EFT EFT.Lane Alg Packed Grid Mills

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The strips -/

/-- A strip with listed midpoints. -/
def one : Strip := tail0.getD 0 eighth.2
noncomputable def clears (s : Strip) : Bool := lanes 178 6 15 fun ok => s.clear ok side
noncomputable def runsAt (s : Strip) : Bool := s.runs side (nTailCode hard)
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
theorem needs_factor : (tail12.all fun s => s.runs { side with K := side.K + side.K/2^20 } (nTailCode hard)) = false := by decide +kernel
/-- A result that is one unit off is on the wrong side of a listed midpoint. -/
theorem needs_result : one.runs side (fun H z k => (nTailCode hard) H z fun y => k (y+1#32) && k (y-1#32)) = false := by decide +kernel
/-- A list without one of its strips leaves a gap. -/
theorem cover_needs_strips : adjacent 1096999239 (tailStrips.drop 1) 1066614436 = false ∧ adjacent 1096999239 tailStrips.dropLast 1066614436 = false ∧
    adjacent 1066614441 (midStrips.drop 1) 864026624 = false ∧ adjacent 1066614441 midStrips.dropLast 864026624 = false := by decide +kernel

/-! ### The table -/

/-- The arithmetic is wrong for every input in the table of the function. -/
theorem table_needed : (ASIF_HARD_NDTRI.all fun l => cond (BitVec.ult (at1 l 0#32) 0x3e000000#32)
    (nTailF (at1 l 0#32) fun y => !(y == at1 l 1#32 &&& 0x7fffffff#32))
    (mulF (fneg 0x40000000#32) (at1 l 0#32) fun q => twoSumF 0x3f800000#32 q fun X => nCenterF X fun y =>
      !(y == at1 l 1#32 &&& 0x7fffffff#32))) = true := by decide +kernel
/-- The entries of the table have no other accepted value. -/
theorem table_exact : (rows.all fun r => !(onBand (fun b => { b with lo := b.lo+1 }) r.2).exact side r.1 &&
    !(onBand (fun b => { b with lo := b.lo-1 }) r.2).exact side r.1) = true := by decide +kernel

end AsIf.NormcdfInv
