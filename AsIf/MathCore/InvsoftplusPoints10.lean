import AsIf.MathCore.InvsoftplusRuns
import AsIf.MathCore.InvsoftplusPoint

/-! The inputs that the sweeps of `invsoftplusf` skip, part 10: each is computed on its own. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem close_above_0 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 0 37 = true := by decide +kernel
theorem close_above_1 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 37 37 = true := by decide +kernel
theorem close_above_2 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 74 37 = true := by decide +kernel
theorem close_above_3 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 111 37 = true := by decide +kernel
theorem close_above_4 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 148 37 = true := by decide +kernel
theorem close_above_5 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 185 37 = true := by decide +kernel
theorem close_above_6 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 222 34 = true := by decide +kernel
theorem close_above_01 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 0 74 = true :=
  pointRange_join close_above_0 close_above_1 rfl rfl
theorem close_above_02 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 0 111 = true :=
  pointRange_join close_above_01 close_above_2 rfl rfl
theorem close_above_03 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 0 148 = true :=
  pointRange_join close_above_02 close_above_3 rfl rfl
theorem close_above_04 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 0 185 = true :=
  pointRange_join close_above_03 close_above_4 rfl rfl
theorem close_above_05 : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 0 222 = true :=
  pointRange_join close_above_04 close_above_5 rfl rfl
theorem close_above : pointRange (sizeOne true 1) hardWords (magF true) 24 11629080 (closeHigh : Int) (List.range (closeHigh - 11629080)) 0 (List.range (closeHigh - 11629080)).length = true :=
  pointRange_join close_above_05 close_above_6 rfl rfl

end AsIf.Invsoftplus
