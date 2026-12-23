import AsIf.MathCore.ExpNegSqAll

/-!
The checks behind `exp_neg_sqf` reject wrong facts. Each case is one of the real computations with one thing changed,
next to the unchanged one.
-/

namespace AsIf.ExpNegSq
open MathCore EFT.Lane Alg Grid
open Atan (mag)
open Exp (wordOf offset inCell precise pairOk cellOf)
open Sweep (forceNat)

set_option maxRecDepth 100000

/-! A test of the pieces needs its skipped input, and the right one. The input is `8767478/2^20` (one step) and
`11988475/2^23` (blocks). -/

def onceRun (skip : List Nat) : Run := ⟨20, 8766778, [(8768079, -3228), (8768778, -3229)], 7, 11, 136, true, skip⟩
def blockRun (skip : List Nat) : Run := ⟨23, 11987775, [(11989775, -95)], 2, 11, 59, false, skip⟩

theorem once_accepts : (onceRun [700]).swept = true := by decide +kernel
theorem once_needs_skip : (onceRun []).swept = false := by decide +kernel
theorem once_needs_right_skip : (onceRun [701]).swept = false := by decide +kernel
theorem block_accepts : (blockRun [700]).swept = true := by decide +kernel
theorem block_needs_skip : (blockRun []).swept = false := by decide +kernel
theorem block_needs_right_skip : (blockRun [701]).swept = false := by decide +kernel

/-- A piece must lie in the cell it names. -/
theorem piece_needs_cell :
    (⟨20, 8766778, [(8768079, -3229), (8768778, -3229)], 7, 11, 136, true, [700]⟩ : Run).swept = false := by
  decide +kernel

/-- The bound `x^2 ≤ 2^e` that selects the error of the core must hold. -/
theorem run_needs_bound : fits { r20e7_0 with e := 6 } = false ∧ fits r20e7_0 = true := by decide +kernel

/-! The skipped inputs run the code. Without the table, a hard input fails. -/

noncomputable def rawPoint (g m : Nat) : Bool :=
  forceWord (wordOf g m) fun x =>
  forceNat (2^(160-2*g)) fun base =>
  forceInt (-((m*m : Nat) : Int)) fun s =>
  forceInt (cellOf base 60 s) fun c =>
  inCell (offset base 60 s c) && forceInt (precise base 60 s c) fun P =>
  twoProdF x x fun q => dfNegF q fun q => expP q (pairOk P (c/32))

theorem point_accepts : rawPoint 20 8767478 = true := by decide +kernel
/-- `0x40da1f49 = 14294857/2^21`. -/
theorem hard_input_fails : rawPoint 21 14294857 = false := by decide +kernel

/-! A table entry may not be one unit off. -/

theorem hard_rejects : (ASIF_HARD_EXP_NEG_SQ.all fun l => !hardOk (mag (at1 l 0#32)) (at1 l 1#32 + 1#32) &&
    !hardOk (mag (at1 l 0#32)) (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! Every run is needed. -/

theorem cover_needs_first : coverOk (runs.drop 1) = false := by decide +kernel
theorem cover_needs_last : coverOk runs.dropLast = false := by decide +kernel

end AsIf.ExpNegSq
