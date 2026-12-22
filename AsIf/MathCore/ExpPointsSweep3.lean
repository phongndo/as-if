import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain
import AsIf.MathCore.ExpPointsSweep2

/-! The skipped inputs of `expf`, part 3. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p5_at2 : p5.points 108 55 = true := by decide +kernel
theorem p5_at3 : p5.points 163 54 = true := by decide +kernel
theorem p5_at4 : p5.points 217 55 = true := by decide +kernel
theorem p5_to1 : p5.points 0 108 = true :=
  pointRange_join p5_at0 p5_at1 rfl (by decide +kernel)
theorem p5_to2 : p5.points 0 163 = true :=
  pointRange_join p5_to1 p5_at2 rfl (by decide +kernel)
theorem p5_to3 : p5.points 0 217 = true :=
  pointRange_join p5_to2 p5_at3 rfl (by decide +kernel)
theorem p5_points : p5.points 0 p5.skip.length = true :=
  pointRange_join p5_to3 p5_at4 rfl (by decide +kernel)
theorem n5_at0 : n5.points 0 56 = true := by decide +kernel
theorem n5_at1 : n5.points 56 56 = true := by decide +kernel

end AsIf.Exp
