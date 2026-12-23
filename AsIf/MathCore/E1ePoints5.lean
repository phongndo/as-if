import AsIf.MathCore.E1eRuns
import AsIf.MathCore.E1eFast

/-! Listed inputs of `e1ef`, part 5. -/

namespace AsIf.E1e

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem low57_points : low57.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low58_points : low58.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low59_points : low59.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low60_points : low60.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low61_points : low61.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low62_points : low62.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low63_points : low63.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low64_points : low64.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)
theorem low65_points : low65.points MathCore.as_if_e1ef_cr = true := E1.Back.points_of fastOk_sound (by decide +kernel)

end AsIf.E1e
