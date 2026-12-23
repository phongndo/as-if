import AsIf.MathCore.InvsoftplusRuns
import AsIf.MathCore.InvsoftplusPoint

/-! The inputs that the sweeps of `invsoftplusf` skip, part 4: each is computed on its own. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk146_points : settled walk146 0 walk146.r.skip.length = true := by decide +kernel
theorem walk147_points : settled walk147 0 walk147.r.skip.length = true := by decide +kernel
theorem walk148_points : settled walk148 0 walk148.r.skip.length = true := by decide +kernel
theorem walk149_points : settled walk149 0 walk149.r.skip.length = true := by decide +kernel
theorem walk150_points : settled walk150 0 walk150.r.skip.length = true := by decide +kernel
theorem walk151_points : settled walk151 0 walk151.r.skip.length = true := by decide +kernel
theorem walk152_points : settled walk152 0 walk152.r.skip.length = true := by decide +kernel
theorem walk153_points : settled walk153 0 walk153.r.skip.length = true := by decide +kernel
theorem walk154_points : settled walk154 0 walk154.r.skip.length = true := by decide +kernel
theorem walk155_points : settled walk155 0 walk155.r.skip.length = true := by decide +kernel
theorem walk156_points : settled walk156 0 walk156.r.skip.length = true := by decide +kernel
theorem walk157_points : settled walk157 0 walk157.r.skip.length = true := by decide +kernel
theorem walk158_points : settled walk158 0 walk158.r.skip.length = true := by decide +kernel
theorem walk159_points : settled walk159 0 walk159.r.skip.length = true := by decide +kernel
theorem walk160_points : settled walk160 0 walk160.r.skip.length = true := by decide +kernel
theorem walk161_points : settled walk161 0 walk161.r.skip.length = true := by decide +kernel
theorem walk162_points : settled walk162 0 walk162.r.skip.length = true := by decide +kernel
theorem walk163_points : settled walk163 0 walk163.r.skip.length = true := by decide +kernel
theorem walk164_points : settled walk164 0 walk164.r.skip.length = true := by decide +kernel
theorem walk165_points : settled walk165 0 walk165.r.skip.length = true := by decide +kernel
theorem walk166_points : settled walk166 0 walk166.r.skip.length = true := by decide +kernel
theorem walk167_points : settled walk167 0 walk167.r.skip.length = true := by decide +kernel
theorem walk168_points : settled walk168 0 walk168.r.skip.length = true := by decide +kernel
theorem walk169_points : settled walk169 0 walk169.r.skip.length = true := by decide +kernel
theorem walk170_points : settled walk170 0 walk170.r.skip.length = true := by decide +kernel
theorem walk171_points : settled walk171 0 walk171.r.skip.length = true := by decide +kernel
theorem walk172_points : settled walk172 0 walk172.r.skip.length = true := by decide +kernel
theorem walk173_points : settled walk173 0 walk173.r.skip.length = true := by decide +kernel
theorem walk174_points : settled walk174 0 walk174.r.skip.length = true := by decide +kernel
theorem walk175_points : settled walk175 0 walk175.r.skip.length = true := by decide +kernel
theorem walk176_points : settled walk176 0 walk176.r.skip.length = true := by decide +kernel
theorem walk177_points : settled walk177 0 walk177.r.skip.length = true := by decide +kernel
theorem walk178_points : settled walk178 0 walk178.r.skip.length = true := by decide +kernel
theorem walk179_points_0 : settled walk179 0 36 = true := by decide +kernel
theorem walk179_points_1 : settled walk179 36 36 = true := by decide +kernel
theorem walk179_points_2 : settled walk179 72 36 = true := by decide +kernel
theorem walk179_points_3 : settled walk179 108 36 = true := by decide +kernel
theorem walk179_points_01 : settled walk179 0 72 = true :=
  settled_join walk179_points_0 walk179_points_1 rfl rfl
theorem walk179_points_02 : settled walk179 0 108 = true :=
  settled_join walk179_points_01 walk179_points_2 rfl rfl
theorem walk179_points : settled walk179 0 walk179.r.skip.length = true :=
  settled_join walk179_points_02 walk179_points_3 rfl rfl

end AsIf.Invsoftplus
