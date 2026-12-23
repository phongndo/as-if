import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 5. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span23_clear_0 : span23.part (makeAt span23.g span23.n 6 8) 0 9 = true := by decide +kernel
theorem span23_clear_1 : span23.part (makeAt span23.g span23.n 6 8) 9 9 = true := by decide +kernel
theorem span23_clear : span23.part (makeAt span23.g span23.n 6 8) 0 span23.count = true :=
  Span.join span23_clear_0 span23_clear_1 rfl rfl
theorem span24_clear : span24.part (makeAt span24.g span24.n 6 8) 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part (makeAt span25.g span25.n 6 8) 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part (makeAt span26.g span26.n 6 8) 0 span26.count = true := by decide +kernel
theorem span27_clear_0 : span27.part (makeAt span27.g span27.n 6 8) 0 16 = true := by decide +kernel
theorem span27_clear_1 : span27.part (makeAt span27.g span27.n 6 8) 16 15 = true := by decide +kernel
theorem span27_clear : span27.part (makeAt span27.g span27.n 6 8) 0 span27.count = true :=
  Span.join span27_clear_0 span27_clear_1 rfl rfl
theorem span28_clear : span28.part (makeAt span28.g span28.n 6 8) 0 span28.count = true := by decide +kernel
theorem span29_clear : span29.part (makeAt span29.g span29.n 6 8) 0 span29.count = true := by decide +kernel
theorem span30_clear : span30.part (makeAt span30.g span30.n 6 8) 0 span30.count = true := by decide +kernel
theorem span31_clear : span31.part (makeAt span31.g span31.n 6 8) 0 span31.count = true := by decide +kernel
theorem span32_clear_0 : span32.part (makeAt span32.g span32.n 6 8) 0 9 = true := by decide +kernel
theorem span32_clear_1 : span32.part (makeAt span32.g span32.n 6 8) 9 9 = true := by decide +kernel
theorem span32_clear : span32.part (makeAt span32.g span32.n 6 8) 0 span32.count = true :=
  Span.join span32_clear_0 span32_clear_1 rfl rfl
theorem span33_clear : span33.part (makeAt span33.g span33.n 6 8) 0 span33.count = true := by decide +kernel
theorem span34_clear_0 : span34.part (makeAt span34.g span34.n 6 8) 0 16 = true := by decide +kernel
theorem span34_clear_1 : span34.part (makeAt span34.g span34.n 6 8) 16 15 = true := by decide +kernel
theorem span34_clear : span34.part (makeAt span34.g span34.n 6 8) 0 span34.count = true :=
  Span.join span34_clear_0 span34_clear_1 rfl rfl

end AsIf.Logcosh
