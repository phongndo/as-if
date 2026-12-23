import AsIf.MathCore.E1eRuns
import AsIf.MathCore.E1eFast

/-! Listed inputs of `e1ef`, part 10. -/

namespace AsIf.E1e

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem low103_points : low103.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low104_points : low104.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low105_points : low105.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low106_points : low106.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low107_points : low107.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low108_points : low108.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low109_points : low109.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low110_points : low110.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)

end AsIf.E1e
