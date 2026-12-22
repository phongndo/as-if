import AsIf.MathCore.Log2Points

/-! The kernel sweeps the results of `log2f` in 3 binades from `2^0`. -/

namespace AsIf.Log2
open LogTools

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep24_0 : (part (big 24) 17 0).all (Run.clear) = true := by decide +kernel
theorem sweep24_1 : (part (big 24) 17 1).all (Run.clear) = true := by decide +kernel
theorem sweep24_2 : (part (big 24) 17 2).all (Run.clear) = true := by decide +kernel
theorem sweep24_3 : (part (big 24) 17 3).all (Run.clear) = true := by decide +kernel

theorem sweep24 : (big 24).all (Run.clear) = true :=
  of_parts 17 4 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep24_0
  | 1, _ => sweep24_1
  | 2, _ => sweep24_2
  | 3, _ => sweep24_3

theorem sweep23_0 : (part (big 23) 17 0).all (Run.clear) = true := by decide +kernel
theorem sweep23_1 : (part (big 23) 17 1).all (Run.clear) = true := by decide +kernel
theorem sweep23_2 : (part (big 23) 17 2).all (Run.clear) = true := by decide +kernel
theorem sweep23_3 : (part (big 23) 17 3).all (Run.clear) = true := by decide +kernel

theorem sweep23 : (big 23).all (Run.clear) = true :=
  of_parts 17 4 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep23_0
  | 1, _ => sweep23_1
  | 2, _ => sweep23_2
  | 3, _ => sweep23_3

theorem sweep22_0 : (part (big 22) 17 0).all (Run.clear) = true := by decide +kernel
theorem sweep22_1 : (part (big 22) 17 1).all (Run.clear) = true := by decide +kernel
theorem sweep22_2 : (part (big 22) 17 2).all (Run.clear) = true := by decide +kernel
theorem sweep22_3 : (part (big 22) 17 3).all (Run.clear) = true := by decide +kernel

theorem sweep22 : (big 22).all (Run.clear) = true :=
  of_parts 17 4 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => sweep22_0
  | 1, _ => sweep22_1
  | 2, _ => sweep22_2
  | 3, _ => sweep22_3

end AsIf.Log2
