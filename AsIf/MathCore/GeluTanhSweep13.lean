import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 13. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span141_clear_0 : span141.part (geluAt false span141.n span141.n) 0 128 = true := by decide +kernel
theorem span141_clear_1 : span141.part (geluAt false span141.n span141.n) 128 128 = true := by decide +kernel
theorem span141_clear_2 : span141.part (geluAt false span141.n span141.n) 256 128 = true := by decide +kernel
theorem span141_clear_3 : span141.part (geluAt false span141.n span141.n) 384 128 = true := by decide +kernel

end AsIf.GeluTanh
