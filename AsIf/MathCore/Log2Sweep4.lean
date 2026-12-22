import AsIf.MathCore.Log2Points

/-! The kernel sweeps the results of `log2f` below 1. -/

namespace AsIf.Log2
open LogTools

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep_ones_0 : (part (ones) 18 0).all (Run.clear) = true := by decide +kernel
theorem sweep_ones_1 : (part (ones) 18 1).all (Run.clear) = true := by decide +kernel
theorem sweep_ones_2 : (part (ones) 18 2).all (Run.clear) = true := by decide +kernel
theorem sweep_ones_3 : (part (ones) 18 3).all (Run.clear) = true := by decide +kernel
theorem sweep_ones_4 : (part (ones) 18 4).all (Run.clear) = true := by decide +kernel

theorem sweep_ones : (ones).all (Run.clear) = true :=
  of_parts 18 5 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep_ones_0
  | 1, _ => sweep_ones_1
  | 2, _ => sweep_ones_2
  | 3, _ => sweep_ones_3
  | 4, _ => sweep_ones_4

theorem sweep_halves_0 : (part (halves) 18 0).all (Run.clear) = true := by decide +kernel
theorem sweep_halves_1 : (part (halves) 18 1).all (Run.clear) = true := by decide +kernel
theorem sweep_halves_2 : (part (halves) 18 2).all (Run.clear) = true := by decide +kernel
theorem sweep_halves_3 : (part (halves) 18 3).all (Run.clear) = true := by decide +kernel
theorem sweep_halves_4 : (part (halves) 18 4).all (Run.clear) = true := by decide +kernel

theorem sweep_halves : (halves).all (Run.clear) = true :=
  of_parts 18 5 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep_halves_0
  | 1, _ => sweep_halves_1
  | 2, _ => sweep_halves_2
  | 3, _ => sweep_halves_3
  | 4, _ => sweep_halves_4

end AsIf.Log2
