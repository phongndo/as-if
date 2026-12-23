import AsIf.MathCore.InvsoftplusRuns
import AsIf.MathCore.InvsoftplusPoint

/-! The inputs that the sweeps of `invsoftplusf` skip, part 5: each is computed on its own. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk180_points_0 : settled walk180 0 34 = true := by decide +kernel
theorem walk180_points_1 : settled walk180 34 34 = true := by decide +kernel
theorem walk180_points_2 : settled walk180 68 33 = true := by decide +kernel
theorem walk180_points_01 : settled walk180 0 68 = true :=
  settled_join walk180_points_0 walk180_points_1 rfl rfl
theorem walk180_points : settled walk180 0 walk180.r.skip.length = true :=
  settled_join walk180_points_01 walk180_points_2 rfl rfl
theorem walk181_points_0 : settled walk181 0 32 = true := by decide +kernel
theorem walk181_points_1 : settled walk181 32 32 = true := by decide +kernel
theorem walk181_points_2 : settled walk181 64 31 = true := by decide +kernel
theorem walk181_points_01 : settled walk181 0 64 = true :=
  settled_join walk181_points_0 walk181_points_1 rfl rfl
theorem walk181_points : settled walk181 0 walk181.r.skip.length = true :=
  settled_join walk181_points_01 walk181_points_2 rfl rfl
theorem walk182_points : settled walk182 0 walk182.r.skip.length = true := by decide +kernel
theorem direct0_points : direct0.r.points (sizeOne direct0.up direct0.c) hardWords (magF direct0.up) 0 direct0.r.skip.length = true := by decide +kernel

end AsIf.Invsoftplus
