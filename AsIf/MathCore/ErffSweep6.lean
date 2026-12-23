import AsIf.MathCore.ErffRuns

namespace AsIf.Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part3_0 : segPart 3 0 = true := by decide +kernel
theorem seg_part3_1 : segPart 3 1 = true := by decide +kernel
theorem seg_part3_2 : segPart 3 2 = true := by decide +kernel
theorem seg_part3_3 : segPart 3 3 = true := by decide +kernel
theorem seg_part3_4 : segPart 3 4 = true := by decide +kernel
theorem seg_part3_5 : segPart 3 5 = true := by decide +kernel
theorem seg_part3_6 : segPart 3 6 = true := by decide +kernel
theorem seg_part3_7 : segPart 3 7 = true := by decide +kernel
theorem seg_clear3 : segClear 3 = true := segClear_of (by decide +kernel) fun
  | 0, _ => seg_part3_0
  | 1, _ => seg_part3_1
  | 2, _ => seg_part3_2
  | 3, _ => seg_part3_3
  | 4, _ => seg_part3_4
  | 5, _ => seg_part3_5
  | 6, _ => seg_part3_6
  | 7, _ => seg_part3_7
  | k+8, h => absurd h (by omega)

theorem seg_part4_0 : segPart 4 0 = true := by decide +kernel
theorem seg_part4_1 : segPart 4 1 = true := by decide +kernel
theorem seg_part4_2 : segPart 4 2 = true := by decide +kernel
theorem seg_part4_3 : segPart 4 3 = true := by decide +kernel
theorem seg_part4_4 : segPart 4 4 = true := by decide +kernel
theorem seg_part4_5 : segPart 4 5 = true := by decide +kernel
theorem seg_part4_6 : segPart 4 6 = true := by decide +kernel
theorem seg_part4_7 : segPart 4 7 = true := by decide +kernel
theorem seg_clear4 : segClear 4 = true := segClear_of (by decide +kernel) fun
  | 0, _ => seg_part4_0
  | 1, _ => seg_part4_1
  | 2, _ => seg_part4_2
  | 3, _ => seg_part4_3
  | 4, _ => seg_part4_4
  | 5, _ => seg_part4_5
  | 6, _ => seg_part4_6
  | 7, _ => seg_part4_7
  | k+8, h => absurd h (by omega)

theorem seg_part5_0 : segPart 5 0 = true := by decide +kernel
theorem seg_part5_1 : segPart 5 1 = true := by decide +kernel
theorem seg_part5_2 : segPart 5 2 = true := by decide +kernel
theorem seg_part5_3 : segPart 5 3 = true := by decide +kernel
theorem seg_part5_4 : segPart 5 4 = true := by decide +kernel
theorem seg_part5_5 : segPart 5 5 = true := by decide +kernel
theorem seg_part5_6 : segPart 5 6 = true := by decide +kernel
theorem seg_part5_7 : segPart 5 7 = true := by decide +kernel
theorem seg_clear5 : segClear 5 = true := segClear_of (by decide +kernel) fun
  | 0, _ => seg_part5_0
  | 1, _ => seg_part5_1
  | 2, _ => seg_part5_2
  | 3, _ => seg_part5_3
  | 4, _ => seg_part5_4
  | 5, _ => seg_part5_5
  | 6, _ => seg_part5_6
  | 7, _ => seg_part5_7
  | k+8, h => absurd h (by omega)

theorem seg_part6_0 : segPart 6 0 = true := by decide +kernel
theorem seg_part6_1 : segPart 6 1 = true := by decide +kernel
theorem seg_part6_2 : segPart 6 2 = true := by decide +kernel
theorem seg_part6_3 : segPart 6 3 = true := by decide +kernel
theorem seg_part6_4 : segPart 6 4 = true := by decide +kernel
theorem seg_part6_5 : segPart 6 5 = true := by decide +kernel
theorem seg_part6_6 : segPart 6 6 = true := by decide +kernel
theorem seg_part6_7 : segPart 6 7 = true := by decide +kernel
theorem seg_clear6 : segClear 6 = true := segClear_of (by decide +kernel) fun
  | 0, _ => seg_part6_0
  | 1, _ => seg_part6_1
  | 2, _ => seg_part6_2
  | 3, _ => seg_part6_3
  | 4, _ => seg_part6_4
  | 5, _ => seg_part6_5
  | 6, _ => seg_part6_6
  | 7, _ => seg_part6_7
  | k+8, h => absurd h (by omega)

end AsIf.Erf
