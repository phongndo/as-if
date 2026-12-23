import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 5. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span11_clear_0 : span11.part (cloglogAt span11.n span11.n 8) 0 205 = true := by decide +kernel
theorem span11_clear_1 : span11.part (cloglogAt span11.n span11.n 8) 205 205 = true := by decide +kernel
theorem span11_clear_2 : span11.part (cloglogAt span11.n span11.n 8) 410 205 = true := by decide +kernel
theorem span11_clear_3 : span11.part (cloglogAt span11.n span11.n 8) 615 205 = true := by decide +kernel
theorem span11_clear_4 : span11.part (cloglogAt span11.n span11.n 8) 820 205 = true := by decide +kernel
theorem span11_clear_01 : span11.part (cloglogAt span11.n span11.n 8) 0 410 = true :=
  Span.join span11_clear_0 span11_clear_1 rfl rfl
theorem span11_clear_02 : span11.part (cloglogAt span11.n span11.n 8) 0 615 = true :=
  Span.join span11_clear_01 span11_clear_2 rfl rfl
theorem span11_clear_03 : span11.part (cloglogAt span11.n span11.n 8) 0 820 = true :=
  Span.join span11_clear_02 span11_clear_3 rfl rfl
theorem span11_clear : span11.part (cloglogAt span11.n span11.n 8) 0 span11.count = true :=
  Span.join span11_clear_03 span11_clear_4 rfl rfl
theorem span12_clear_0 : span12.part (cloglogAt span12.n span12.n 8) 0 171 = true := by decide +kernel
theorem span12_clear_1 : span12.part (cloglogAt span12.n span12.n 8) 171 171 = true := by decide +kernel
theorem span12_clear_2 : span12.part (cloglogAt span12.n span12.n 8) 342 171 = true := by decide +kernel
theorem span12_clear_01 : span12.part (cloglogAt span12.n span12.n 8) 0 342 = true :=
  Span.join span12_clear_0 span12_clear_1 rfl rfl
theorem span12_clear : span12.part (cloglogAt span12.n span12.n 8) 0 span12.count = true :=
  Span.join span12_clear_01 span12_clear_2 rfl rfl
theorem span13_clear_0 : span13.part (cloglogAt span13.n span13.n 8) 0 171 = true := by decide +kernel
theorem span13_clear_1 : span13.part (cloglogAt span13.n span13.n 8) 171 171 = true := by decide +kernel
theorem span13_clear_2 : span13.part (cloglogAt span13.n span13.n 8) 342 171 = true := by decide +kernel
theorem span13_clear_01 : span13.part (cloglogAt span13.n span13.n 8) 0 342 = true :=
  Span.join span13_clear_0 span13_clear_1 rfl rfl
theorem span13_clear : span13.part (cloglogAt span13.n span13.n 8) 0 span13.count = true :=
  Span.join span13_clear_01 span13_clear_2 rfl rfl
theorem span14_clear_0 : span14.part (cloglogAt span14.n span14.n 8) 0 171 = true := by decide +kernel
theorem span14_clear_1 : span14.part (cloglogAt span14.n span14.n 8) 171 171 = true := by decide +kernel
theorem span14_clear_2 : span14.part (cloglogAt span14.n span14.n 8) 342 171 = true := by decide +kernel
theorem span14_clear_01 : span14.part (cloglogAt span14.n span14.n 8) 0 342 = true :=
  Span.join span14_clear_0 span14_clear_1 rfl rfl
theorem span14_clear : span14.part (cloglogAt span14.n span14.n 8) 0 span14.count = true :=
  Span.join span14_clear_01 span14_clear_2 rfl rfl

end AsIf.Invcloglog
