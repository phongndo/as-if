import AsIf.MathCore.Log2Points

/-! The kernel sweeps the results of `log2f` in 2 binades from `2^6`. -/

namespace AsIf.Log2
open LogTools

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep18_0 : (part (big 18) 17 0).all (Run.clear) = true := by decide +kernel
theorem sweep18_1 : (part (big 18) 17 1).all (Run.clear) = true := by decide +kernel
theorem sweep18_2 : (part (big 18) 17 2).all (Run.clear) = true := by decide +kernel
theorem sweep18_3 : (part (big 18) 17 3).all (Run.clear) = true := by decide +kernel

theorem sweep18 : (big 18).all (Run.clear) = true :=
  of_parts 17 4 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep18_0
  | 1, _ => sweep18_1
  | 2, _ => sweep18_2
  | 3, _ => sweep18_3

theorem sweep17_0 : (part (big 17) 17 0).all (Run.clear) = true := by decide +kernel
theorem sweep17_1 : (part (big 17) 17 1).all (Run.clear) = true := by decide +kernel
theorem sweep17_2 : (part (big 17) 17 2).all (Run.clear) = true := by decide +kernel
theorem sweep17_3 : (part (big 17) 17 3).all (Run.clear) = true := by decide +kernel

theorem sweep17 : (big 17).all (Run.clear) = true :=
  of_parts 17 4 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep17_0
  | 1, _ => sweep17_1
  | 2, _ => sweep17_2
  | 3, _ => sweep17_3

end AsIf.Log2
