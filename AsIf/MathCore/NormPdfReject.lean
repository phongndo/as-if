import AsIf.MathCore.NormPdfAll

/-!
The checks behind `norm_pdf_f` reject wrong facts. Each case is one of the real computations with one thing changed,
next to the unchanged one.
-/

namespace AsIf.NormPdf
open MathCore EFT.Lane Alg Grid
open Atan (mag)
open Exp (wordOf offset inCell precise pairOk cellOf)
open ExpNegSq (Run expP)

set_option maxRecDepth 100000

/-! A test of the pieces needs its skipped input, and the right one. The input is `8430739/2^20` (one step) and
`8468090/2^23` (blocks). -/

def onceRun (skip : List Nat) : Run := ⟨20, 8430039, [(8431812, -1535), (8432039, -1536)], 6, 12, 146, true, skip⟩
def blockRun (skip : List Nat) : Run := ⟨23, 8467390, [(8469390, -66)], 0, 12, 62, false, skip⟩

theorem once_accepts : swept (onceRun [700]) = true := by decide +kernel
theorem once_needs_skip : swept (onceRun []) = false := by decide +kernel
theorem once_needs_right_skip : swept (onceRun [701]) = false := by decide +kernel
theorem block_accepts : swept (blockRun [700]) = true := by decide +kernel
theorem block_needs_skip : swept (blockRun []) = false := by decide +kernel
theorem block_needs_right_skip : swept (blockRun [701]) = false := by decide +kernel

/-- A piece must lie in the cell it names. -/
theorem piece_needs_cell :
    swept ⟨20, 8430039, [(8431812, -1536), (8432039, -1536)], 6, 12, 146, true, [700]⟩ = false := by
  decide +kernel

/-- The bound `x^2/2 ≤ 2^e` that selects the error of the core must hold. -/
theorem run_needs_bound : fits { r20e7_0 with e := 6 } = false ∧ fits r20e7_0 = true := by decide +kernel

/-! The skipped inputs run the code, with `log √(2π)` as `S/2^160`. Without the table, a hard input fails; a
constant off by `2^-23` fails. -/

noncomputable def rawPoint (S : Int) (g m : Nat) : Bool :=
  forceWord (wordOf g m) fun x =>
  forceInt (-((m*m*2^(159-2*g) : Nat) : Int) - S) fun s =>
  forceInt (cellOf 1 60 s) fun c =>
  inCell (offset 1 60 s c) && forceInt (precise 1 60 s c) fun P =>
  twoProdF x x fun q => halfF q fun q => expP q fun n h l => dfMulF ⟨h, l⟩ invS2p fun r => pairOk P (c/32) n r.hi r.lo

theorem point_accepts : rawPoint L160 20 8430739 = true := by decide +kernel
theorem shift_up_fails : rawPoint (L160 + 2^137) 20 8430739 = false := by decide +kernel
theorem shift_down_fails : rawPoint (L160 - 2^137) 20 8430739 = false := by decide +kernel
/-- `0x40a95147 = 11096391/2^21`. -/
theorem hard_input_fails : rawPoint L160 21 11096391 = false := by decide +kernel

/-! A table entry may not be one unit off. -/

theorem hard_rejects : (ASIF_HARD_NORM_PDF.all fun l => !hardOk (mag (at1 l 0#32)) (at1 l 1#32 + 1#32) &&
    !hardOk (mag (at1 l 0#32)) (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! Every run is needed. -/

theorem cover_needs_first : coverOk (runs.drop 1) = false := by decide +kernel
theorem cover_needs_last : coverOk runs.dropLast = false := by decide +kernel

end AsIf.NormPdf
