import AsIf.MathCore.Log2Points

/-! The kernel sweeps the results of `log2f` in 3 binades from `2^3`. -/

namespace AsIf.Log2
open LogTools

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep21_0 : (part (big 21) 17 0).all (Run.clear) = true := by decide +kernel
theorem sweep21_1 : (part (big 21) 17 1).all (Run.clear) = true := by decide +kernel
theorem sweep21_2 : (part (big 21) 17 2).all (Run.clear) = true := by decide +kernel
theorem sweep21_3 : (part (big 21) 17 3).all (Run.clear) = true := by decide +kernel

theorem sweep21 : (big 21).all (Run.clear) = true :=
  of_parts 17 4 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep21_0
  | 1, _ => sweep21_1
  | 2, _ => sweep21_2
  | 3, _ => sweep21_3

theorem sweep20_0 : (part (big 20) 17 0).all (Run.clear) = true := by decide +kernel
theorem sweep20_1 : (part (big 20) 17 1).all (Run.clear) = true := by decide +kernel
theorem sweep20_2 : (part (big 20) 17 2).all (Run.clear) = true := by decide +kernel
theorem sweep20_3 : (part (big 20) 17 3).all (Run.clear) = true := by decide +kernel

theorem sweep20 : (big 20).all (Run.clear) = true :=
  of_parts 17 4 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep20_0
  | 1, _ => sweep20_1
  | 2, _ => sweep20_2
  | 3, _ => sweep20_3

theorem sweep19_0 : (part (big 19) 17 0).all (Run.clear) = true := by decide +kernel
theorem sweep19_1 : (part (big 19) 17 1).all (Run.clear) = true := by decide +kernel
theorem sweep19_2 : (part (big 19) 17 2).all (Run.clear) = true := by decide +kernel
theorem sweep19_3 : (part (big 19) 17 3).all (Run.clear) = true := by decide +kernel

theorem sweep19 : (big 19).all (Run.clear) = true :=
  of_parts 17 4 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep19_0
  | 1, _ => sweep19_1
  | 2, _ => sweep19_2
  | 3, _ => sweep19_3

end AsIf.Log2
