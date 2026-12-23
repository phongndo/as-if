import AsIf.MathCore.CloglogRuns

/-! The inputs that the sweeps skip, part 11: each is computed on its own. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem close1_points_0 : (closes.getD 1 default).part 0 36 = true := by decide +kernel
theorem close1_points_1 : (closes.getD 1 default).part 36 36 = true := by decide +kernel
theorem close1_points_2 : (closes.getD 1 default).part 72 36 = true := by decide +kernel
theorem close1_points_3 : (closes.getD 1 default).part 108 36 = true := by decide +kernel
theorem close1_points_4 : (closes.getD 1 default).part 144 36 = true := by decide +kernel
theorem close1_points_5 : (closes.getD 1 default).part 180 32 = true := by decide +kernel
theorem close1_points_01 : (closes.getD 1 default).part 0 72 = true :=
  pointRange_join close1_points_0 close1_points_1 rfl rfl
theorem close1_points_02 : (closes.getD 1 default).part 0 108 = true :=
  pointRange_join close1_points_01 close1_points_2 rfl rfl
theorem close1_points_03 : (closes.getD 1 default).part 0 144 = true :=
  pointRange_join close1_points_02 close1_points_3 rfl rfl
theorem close1_points_04 : (closes.getD 1 default).part 0 180 = true :=
  pointRange_join close1_points_03 close1_points_4 rfl rfl
theorem close1_points : (closes.getD 1 default).part 0 212 = true :=
  pointRange_join close1_points_04 close1_points_5 rfl rfl
theorem close2_points : (closes.getD 2 default).part 0 8 = true := by decide +kernel
theorem close3_points : (closes.getD 3 default).part 0 32 = true := by decide +kernel
theorem close4_points : (closes.getD 4 default).part 0 16 = true := by decide +kernel
theorem close5_points : (closes.getD 5 default).part 0 8 = true := by decide +kernel
theorem close6_points : (closes.getD 6 default).part 0 4 = true := by decide +kernel
theorem close7_points : (closes.getD 7 default).part 0 2 = true := by decide +kernel
theorem close8_points : (closes.getD 8 default).part 0 1 = true := by decide +kernel
theorem close9_points : (closes.getD 9 default).part 0 1 = true := by decide +kernel

end AsIf.Cloglog
