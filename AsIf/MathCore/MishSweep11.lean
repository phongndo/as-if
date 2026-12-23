import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 11. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span86_clear : span86.part (mishAt true span86.n span86.n) 0 span86.count = true := by decide +kernel
theorem span87_clear : span87.part (mishAt true span87.n span87.n) 0 span87.count = true := by decide +kernel
theorem span88_clear : span88.part (mishAt true span88.n span88.n) 0 span88.count = true := by decide +kernel
theorem span89_clear : span89.part (mishAt true span89.n span89.n) 0 span89.count = true := by decide +kernel
theorem span90_clear : span90.part (mishAt true span90.n span90.n) 0 span90.count = true := by decide +kernel
theorem span91_clear : span91.part (mishAt true span91.n span91.n) 0 span91.count = true := by decide +kernel
theorem span92_clear_0 : span92.part (mishAt true span92.n span92.n) 0 6 = true := by decide +kernel
theorem span92_clear_1 : span92.part (mishAt true span92.n span92.n) 6 5 = true := by decide +kernel
theorem span92_clear : span92.part (mishAt true span92.n span92.n) 0 span92.count = true :=
  Span.join span92_clear_0 span92_clear_1 rfl rfl
theorem span93_clear : span93.part (mishAt true span93.n span93.n) 0 span93.count = true := by decide +kernel
theorem span94_clear : span94.part (mishAt true span94.n span94.n) 0 span94.count = true := by decide +kernel
theorem span95_clear_0 : span95.part (mishAt true span95.n span95.n) 0 6 = true := by decide +kernel
theorem span95_clear_1 : span95.part (mishAt true span95.n span95.n) 6 5 = true := by decide +kernel
theorem span95_clear : span95.part (mishAt true span95.n span95.n) 0 span95.count = true :=
  Span.join span95_clear_0 span95_clear_1 rfl rfl
theorem span96_clear : span96.part (mishAt true span96.n span96.n) 0 span96.count = true := by decide +kernel
theorem span97_clear : span97.part (mishAt true span97.n span97.n) 0 span97.count = true := by decide +kernel
theorem span98_clear_0 : span98.part (mishAt true span98.n span98.n) 0 6 = true := by decide +kernel
theorem span98_clear_1 : span98.part (mishAt true span98.n span98.n) 6 5 = true := by decide +kernel
theorem span98_clear : span98.part (mishAt true span98.n span98.n) 0 span98.count = true :=
  Span.join span98_clear_0 span98_clear_1 rfl rfl
theorem span99_clear : span99.part (mishAt true span99.n span99.n) 0 span99.count = true := by decide +kernel
theorem span100_clear : span100.part (mishAt true span100.n span100.n) 0 span100.count = true := by decide +kernel
theorem span101_clear : span101.part (mishAt true span101.n span101.n) 0 span101.count = true := by decide +kernel

end AsIf.Mish
