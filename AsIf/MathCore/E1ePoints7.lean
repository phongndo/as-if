import AsIf.MathCore.E1eRuns
import AsIf.MathCore.E1eFast

/-! Listed inputs of `e1ef`, part 7. -/

namespace AsIf.E1e

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem low75_points : low75.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low76_points : low76.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low77_points : low77.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low78_points : low78.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low79_points : low79.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low80_points : low80.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low81_points : low81.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low82_points : low82.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low83_points : low83.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)

end AsIf.E1e
