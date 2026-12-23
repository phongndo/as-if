import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 4. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span8_clear_0 : span8.part (mishAt true span8.n span8.n) 0 242 = true := by decide +kernel
theorem span8_clear_1 : span8.part (mishAt true span8.n span8.n) 242 242 = true := by decide +kernel
theorem span8_clear_2 : span8.part (mishAt true span8.n span8.n) 484 242 = true := by decide +kernel

end AsIf.Mish
