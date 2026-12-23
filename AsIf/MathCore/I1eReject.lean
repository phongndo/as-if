import AsIf.MathCore.I1eAll
import AsIf.MathCore.I0eReject

/-! The checks behind `i1ef` reject wrong facts. The definitions and the checks of the series and of the cells are in `I0eReject.lean`. -/

namespace AsIf.I1e
open MathCore EFT.Lane Alg Packed Sweep Poly BesselI
open Erf (Piece Band chain)
open I0e (smallAccepts wideAccepts onlySmall onlyWide tailAccepts branchF)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The sweeps -/

/-- The first pieces of the binade `[2, 4)` and of the cell 40. -/
def smallFirst : Piece := (smallPieces 128).getD 0 ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩
def wideFirst : Piece := (widePieces 40).getD 0 ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩

theorem first_accepted : smallAccepts 1 128 smallFirst = true ∧ wideAccepts 1 40 wideFirst = true := by decide +kernel
/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : smallAccepts 1 128 { smallFirst with band := { smallFirst.band with skip := [] } } = false ∧
    wideAccepts 1 40 { wideFirst with band := { wideFirst.band with skip := [] } } = false := by decide +kernel
/-- Eight times the distance is not true, and half of it is not enough. -/
theorem needs_distance : smallAccepts 1 128 { smallFirst with band := { smallFirst.band with D := 8*smallFirst.band.D } } = false ∧
    smallAccepts 1 128 { smallFirst with band := { smallFirst.band with D := smallFirst.band.D/2 } } = false ∧
    wideAccepts 1 40 { wideFirst with band := { wideFirst.band with D := 8*wideFirst.band.D } } = false ∧
    wideAccepts 1 40 { wideFirst with band := { wideFirst.band with D := wideFirst.band.D/2 } } = false := by decide +kernel
/-- Midpoints of the next binade are not midpoints here. -/
theorem needs_spacing : smallAccepts 1 128 { smallFirst with j := smallFirst.j+1 } = false ∧
    smallAccepts 1 128 { smallFirst with j := smallFirst.j-1 } = false ∧
    wideAccepts 1 40 { wideFirst with j := wideFirst.j+1 } = false ∧
    wideAccepts 1 40 { wideFirst with j := wideFirst.j-1 } = false := by decide +kernel
/-- The function has another order. -/
theorem needs_order : smallAccepts 0 128 smallFirst = false ∧
    wideAccepts 0 0 ((widePieces 0).getD 0 ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩) = false := by decide +kernel
/-- A binade or a cell without its first piece is not covered. -/
theorem cover_needs_pieces : chain (binHi 128) ((smallPieces 128).drop 1) (binLo 128) = false ∧
    chain (9*2^20) ((widePieces 40).drop 1) (8*2^20) = false := by decide +kernel

/-! ### Single inputs -/

/-- Only the right word is accepted. -/
theorem neighbours_rejected : onlySmall 1 22 8393003 (nearF 0) = true ∧ onlyWide 1 40 8440601 (wideF 1) = true ∧
    onlyWide 1 381 0xd36d77 (fun a k => k (closest a)) = true := by decide +kernel

/-- After a factor of 4 the result is half as large. -/
theorem tail_needs_scale : tailAccepts 1 383 15993296 1 1 = true ∧ tailAccepts 1 383 15993296 1 0 = false ∧
    tailAccepts 1 383 15993296 1 2 = false := by decide +kernel

/-- The arithmetic alone is wrong for every input in the table of the function. -/
theorem table_needed : (ASIF_HARD_I1E.all fun l => forceWord (at1 l 0#32) fun a =>
    cond (BitVec.ult a 0x40800000#32) (nearF 0 a fun y => !scaledEntry 1 a y) (wideF 1 a fun y => !scaledEntry 1 a y)) = true := by
  decide +kernel

/-- The polynomial for `x ≥ 16` gives a wrong word below 16. -/
theorem needs_branch : onlyWide 1 0 8388616 (branchF 1 3) = true ∧ onlyWide 1 0 8388616 (branchF 1 1) = false := by decide +kernel

end AsIf.I1e
