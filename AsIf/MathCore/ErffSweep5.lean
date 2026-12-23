import AsIf.MathCore.ErffRuns

namespace AsIf.Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part0_0 : segPart 0 0 = true := by decide +kernel
theorem seg_part0_1 : segPart 0 1 = true := by decide +kernel
theorem seg_part0_2 : segPart 0 2 = true := by decide +kernel
theorem seg_part0_3 : segPart 0 3 = true := by decide +kernel
theorem seg_part0_4 : segPart 0 4 = true := by decide +kernel
theorem seg_part0_5 : segPart 0 5 = true := by decide +kernel
theorem seg_part0_6 : segPart 0 6 = true := by decide +kernel
theorem seg_part0_7 : segPart 0 7 = true := by decide +kernel
theorem seg_clear0 : segClear 0 = true := segClear_of (by decide +kernel) fun
  | 0, _ => seg_part0_0
  | 1, _ => seg_part0_1
  | 2, _ => seg_part0_2
  | 3, _ => seg_part0_3
  | 4, _ => seg_part0_4
  | 5, _ => seg_part0_5
  | 6, _ => seg_part0_6
  | 7, _ => seg_part0_7
  | k+8, h => absurd h (by omega)

theorem seg_part1_0 : segPart 1 0 = true := by decide +kernel
theorem seg_part1_1 : segPart 1 1 = true := by decide +kernel
theorem seg_part1_2 : segPart 1 2 = true := by decide +kernel
theorem seg_part1_3 : segPart 1 3 = true := by decide +kernel
theorem seg_part1_4 : segPart 1 4 = true := by decide +kernel
theorem seg_part1_5 : segPart 1 5 = true := by decide +kernel
theorem seg_part1_6 : segPart 1 6 = true := by decide +kernel
theorem seg_part1_7 : segPart 1 7 = true := by decide +kernel
theorem seg_clear1 : segClear 1 = true := segClear_of (by decide +kernel) fun
  | 0, _ => seg_part1_0
  | 1, _ => seg_part1_1
  | 2, _ => seg_part1_2
  | 3, _ => seg_part1_3
  | 4, _ => seg_part1_4
  | 5, _ => seg_part1_5
  | 6, _ => seg_part1_6
  | 7, _ => seg_part1_7
  | k+8, h => absurd h (by omega)

theorem seg_part2_0 : segPart 2 0 = true := by decide +kernel
theorem seg_part2_1 : segPart 2 1 = true := by decide +kernel
theorem seg_part2_2 : segPart 2 2 = true := by decide +kernel
theorem seg_part2_3 : segPart 2 3 = true := by decide +kernel
theorem seg_part2_4 : segPart 2 4 = true := by decide +kernel
theorem seg_part2_5 : segPart 2 5 = true := by decide +kernel
theorem seg_part2_6 : segPart 2 6 = true := by decide +kernel
theorem seg_part2_7 : segPart 2 7 = true := by decide +kernel
theorem seg_clear2 : segClear 2 = true := segClear_of (by decide +kernel) fun
  | 0, _ => seg_part2_0
  | 1, _ => seg_part2_1
  | 2, _ => seg_part2_2
  | 3, _ => seg_part2_3
  | 4, _ => seg_part2_4
  | 5, _ => seg_part2_5
  | 6, _ => seg_part2_6
  | 7, _ => seg_part2_7
  | k+8, h => absurd h (by omega)

end AsIf.Erf
