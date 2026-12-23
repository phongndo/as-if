import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 12. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span75_clear_0 : span75.part (cloglogAt span75.n span75.n 8) 0 8 = true := by decide +kernel
theorem span75_clear_1 : span75.part (cloglogAt span75.n span75.n 8) 8 8 = true := by decide +kernel
theorem span75_clear : span75.part (cloglogAt span75.n span75.n 8) 0 span75.count = true :=
  Span.join span75_clear_0 span75_clear_1 rfl rfl
theorem span76_clear_0 : span76.part (cloglogAt span76.n span76.n 8) 0 8 = true := by decide +kernel
theorem span76_clear_1 : span76.part (cloglogAt span76.n span76.n 8) 8 8 = true := by decide +kernel
theorem span76_clear : span76.part (cloglogAt span76.n span76.n 8) 0 span76.count = true :=
  Span.join span76_clear_0 span76_clear_1 rfl rfl
theorem span77_clear_0 : span77.part (cloglogAt span77.n span77.n 8) 0 8 = true := by decide +kernel
theorem span77_clear_1 : span77.part (cloglogAt span77.n span77.n 8) 8 8 = true := by decide +kernel
theorem span77_clear : span77.part (cloglogAt span77.n span77.n 8) 0 span77.count = true :=
  Span.join span77_clear_0 span77_clear_1 rfl rfl
theorem span78_clear_0 : span78.part (cloglogAt span78.n span78.n 8) 0 8 = true := by decide +kernel
theorem span78_clear_1 : span78.part (cloglogAt span78.n span78.n 8) 8 8 = true := by decide +kernel
theorem span78_clear : span78.part (cloglogAt span78.n span78.n 8) 0 span78.count = true :=
  Span.join span78_clear_0 span78_clear_1 rfl rfl
theorem span79_clear_0 : span79.part (cloglogAt span79.n span79.n 8) 0 8 = true := by decide +kernel
theorem span79_clear_1 : span79.part (cloglogAt span79.n span79.n 8) 8 8 = true := by decide +kernel
theorem span79_clear : span79.part (cloglogAt span79.n span79.n 8) 0 span79.count = true :=
  Span.join span79_clear_0 span79_clear_1 rfl rfl
theorem span80_clear_0 : span80.part (cloglogAt span80.n span80.n 8) 0 8 = true := by decide +kernel
theorem span80_clear_1 : span80.part (cloglogAt span80.n span80.n 8) 8 8 = true := by decide +kernel
theorem span80_clear : span80.part (cloglogAt span80.n span80.n 8) 0 span80.count = true :=
  Span.join span80_clear_0 span80_clear_1 rfl rfl
theorem span81_clear_0 : span81.part (cloglogAt span81.n span81.n 8) 0 8 = true := by decide +kernel
theorem span81_clear_1 : span81.part (cloglogAt span81.n span81.n 8) 8 8 = true := by decide +kernel
theorem span81_clear : span81.part (cloglogAt span81.n span81.n 8) 0 span81.count = true :=
  Span.join span81_clear_0 span81_clear_1 rfl rfl
theorem span82_clear_0 : span82.part (cloglogAt span82.n span82.n 8) 0 8 = true := by decide +kernel
theorem span82_clear_1 : span82.part (cloglogAt span82.n span82.n 8) 8 8 = true := by decide +kernel
theorem span82_clear : span82.part (cloglogAt span82.n span82.n 8) 0 span82.count = true :=
  Span.join span82_clear_0 span82_clear_1 rfl rfl
theorem span83_clear_0 : span83.part (cloglogAt span83.n span83.n 8) 0 8 = true := by decide +kernel
theorem span83_clear_1 : span83.part (cloglogAt span83.n span83.n 8) 8 8 = true := by decide +kernel
theorem span83_clear : span83.part (cloglogAt span83.n span83.n 8) 0 span83.count = true :=
  Span.join span83_clear_0 span83_clear_1 rfl rfl
theorem span84_clear_0 : span84.part (cloglogAt span84.n span84.n 8) 0 8 = true := by decide +kernel
theorem span84_clear_1 : span84.part (cloglogAt span84.n span84.n 8) 8 8 = true := by decide +kernel
theorem span84_clear : span84.part (cloglogAt span84.n span84.n 8) 0 span84.count = true :=
  Span.join span84_clear_0 span84_clear_1 rfl rfl
theorem span85_clear_0 : span85.part (cloglogAt span85.n span85.n 8) 0 7 = true := by decide +kernel
theorem span85_clear_1 : span85.part (cloglogAt span85.n span85.n 8) 7 7 = true := by decide +kernel
theorem span85_clear : span85.part (cloglogAt span85.n span85.n 8) 0 span85.count = true :=
  Span.join span85_clear_0 span85_clear_1 rfl rfl
theorem span86_clear : span86.part (cloglogAt span86.n span86.n 8) 0 span86.count = true := by decide +kernel

end AsIf.Invcloglog
