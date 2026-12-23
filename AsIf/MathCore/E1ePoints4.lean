import AsIf.MathCore.E1eRuns
import AsIf.MathCore.E1eFast

/-! Listed inputs of `e1ef`, part 4. -/

namespace AsIf.E1e

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem low48_points : low48.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low49_points : low49.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low50_points : low50.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low51_points : low51.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low52_points : low52.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low53_points : low53.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low54_points : low54.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low55_points : low55.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low56_points : low56.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)

end AsIf.E1e
