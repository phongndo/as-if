import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 5. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span76_clear_0 : span76.part (geluAt true span76.n span76.n) 0 7 = true := by decide +kernel
theorem span76_clear_1 : span76.part (geluAt true span76.n span76.n) 7 7 = true := by decide +kernel
theorem span76_clear_2 : span76.part (geluAt true span76.n span76.n) 14 6 = true := by decide +kernel
theorem span76_clear_01 : span76.part (geluAt true span76.n span76.n) 0 14 = true :=
  Span.join span76_clear_0 span76_clear_1 rfl rfl
theorem span76_clear : span76.part (geluAt true span76.n span76.n) 0 span76.count = true :=
  Span.join span76_clear_01 span76_clear_2 rfl rfl
theorem span77_clear : span77.part (geluAt true span77.n span77.n) 0 span77.count = true := by decide +kernel
theorem span78_clear_0 : span78.part (geluAt true span78.n span78.n) 0 6 = true := by decide +kernel
theorem span78_clear_1 : span78.part (geluAt true span78.n span78.n) 6 6 = true := by decide +kernel
theorem span78_clear : span78.part (geluAt true span78.n span78.n) 0 span78.count = true :=
  Span.join span78_clear_0 span78_clear_1 rfl rfl
theorem span79_clear_0 : span79.part (geluAt true span79.n span79.n) 0 7 = true := by decide +kernel
theorem span79_clear_1 : span79.part (geluAt true span79.n span79.n) 7 6 = true := by decide +kernel
theorem span79_clear : span79.part (geluAt true span79.n span79.n) 0 span79.count = true :=
  Span.join span79_clear_0 span79_clear_1 rfl rfl
theorem span80_clear : span80.part (geluAt true span80.n span80.n) 0 span80.count = true := by decide +kernel
theorem span81_clear : span81.part (geluAt true span81.n span81.n) 0 span81.count = true := by decide +kernel
theorem span82_clear : span82.part (geluAt true span82.n span82.n) 0 span82.count = true := by decide +kernel
theorem span83_clear_0 : span83.part (geluAt true span83.n span83.n) 0 8 = true := by decide +kernel
theorem span83_clear_1 : span83.part (geluAt true span83.n span83.n) 8 7 = true := by decide +kernel
theorem span83_clear : span83.part (geluAt true span83.n span83.n) 0 span83.count = true :=
  Span.join span83_clear_0 span83_clear_1 rfl rfl
theorem span84_clear : span84.part (geluAt true span84.n span84.n) 0 span84.count = true := by decide +kernel
theorem span85_clear : span85.part (geluAt true span85.n span85.n) 0 span85.count = true := by decide +kernel
theorem span86_clear : span86.part (geluAt true span86.n span86.n) 0 span86.count = true := by decide +kernel
theorem span87_clear_0 : span87.part (geluAt true span87.n span87.n) 0 8 = true := by decide +kernel
theorem span87_clear_1 : span87.part (geluAt true span87.n span87.n) 8 7 = true := by decide +kernel
theorem span87_clear : span87.part (geluAt true span87.n span87.n) 0 span87.count = true :=
  Span.join span87_clear_0 span87_clear_1 rfl rfl
theorem span88_clear : span88.part (geluAt true span88.n span88.n) 0 span88.count = true := by decide +kernel
theorem span89_clear : span89.part (geluAt true span89.n span89.n) 0 span89.count = true := by decide +kernel
theorem span90_clear : span90.part (geluAt true span90.n span90.n) 0 span90.count = true := by decide +kernel
theorem span91_clear : span91.part (geluAt true span91.n span91.n) 0 span91.count = true := by decide +kernel
theorem span92_clear : span92.part (geluAt true span92.n span92.n) 0 span92.count = true := by decide +kernel
theorem span93_clear : span93.part (geluAt true span93.n span93.n) 0 span93.count = true := by decide +kernel
theorem span94_clear : span94.part (geluAt true span94.n span94.n) 0 span94.count = true := by decide +kernel
theorem span95_clear : span95.part (geluAt true span95.n span95.n) 0 span95.count = true := by decide +kernel
theorem span96_clear : span96.part (geluAt true span96.n span96.n) 0 span96.count = true := by decide +kernel
theorem span97_clear_0 : span97.part (geluAt true span97.n span97.n) 0 9 = true := by decide +kernel
theorem span97_clear_1 : span97.part (geluAt true span97.n span97.n) 9 8 = true := by decide +kernel
theorem span97_clear : span97.part (geluAt true span97.n span97.n) 0 span97.count = true :=
  Span.join span97_clear_0 span97_clear_1 rfl rfl
theorem span98_clear_0 : span98.part (geluAt true span98.n span98.n) 0 8 = true := by decide +kernel
theorem span98_clear_1 : span98.part (geluAt true span98.n span98.n) 8 7 = true := by decide +kernel
theorem span98_clear : span98.part (geluAt true span98.n span98.n) 0 span98.count = true :=
  Span.join span98_clear_0 span98_clear_1 rfl rfl
theorem span99_clear : span99.part (geluAt true span99.n span99.n) 0 span99.count = true := by decide +kernel

end AsIf.GeluTanh
