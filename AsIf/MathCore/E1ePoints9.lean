import AsIf.MathCore.E1eRuns
import AsIf.MathCore.E1eFast

/-! Listed inputs of `e1ef`, part 9. -/

namespace AsIf.E1e

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem low94_points : low94.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low95_points : low95.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low96_points : low96.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low97_points : low97.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low98_points : low98.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low99_points : low99.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low100_points : low100.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low101_points : low101.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low102_points : low102.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)

end AsIf.E1e
