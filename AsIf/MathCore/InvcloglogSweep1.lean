import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 1. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part (cloglogAt span0.n span0.n 8) 0 205 = true := by decide +kernel
theorem span0_clear_1 : span0.part (cloglogAt span0.n span0.n 8) 205 205 = true := by decide +kernel
theorem span0_clear_2 : span0.part (cloglogAt span0.n span0.n 8) 410 205 = true := by decide +kernel
theorem span0_clear_3 : span0.part (cloglogAt span0.n span0.n 8) 615 205 = true := by decide +kernel
theorem span0_clear_4 : span0.part (cloglogAt span0.n span0.n 8) 820 205 = true := by decide +kernel
theorem span0_clear_01 : span0.part (cloglogAt span0.n span0.n 8) 0 410 = true :=
  Span.join span0_clear_0 span0_clear_1 rfl rfl
theorem span0_clear_02 : span0.part (cloglogAt span0.n span0.n 8) 0 615 = true :=
  Span.join span0_clear_01 span0_clear_2 rfl rfl
theorem span0_clear_03 : span0.part (cloglogAt span0.n span0.n 8) 0 820 = true :=
  Span.join span0_clear_02 span0_clear_3 rfl rfl
theorem span0_clear : span0.part (cloglogAt span0.n span0.n 8) 0 span0.count = true :=
  Span.join span0_clear_03 span0_clear_4 rfl rfl

end AsIf.Invcloglog
