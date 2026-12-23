import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 8. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span140_clear_0 : span140.part (geluAt false span140.n span140.n) 0 256 = true := by decide +kernel
theorem span140_clear_1 : span140.part (geluAt false span140.n span140.n) 256 256 = true := by decide +kernel
theorem span140_clear_2 : span140.part (geluAt false span140.n span140.n) 512 256 = true := by decide +kernel

end AsIf.GeluTanh
