import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 12. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span83_clear : span83.part (exprelAt span83.n span83.n) 0 span83.count = true := by decide +kernel
theorem span84_clear : span84.part (exprelAt span84.n span84.n) 0 span84.count = true := by decide +kernel
theorem span85_clear : span85.part (exprelAt span85.n span85.n) 0 span85.count = true := by decide +kernel
theorem span86_clear : span86.part (exprelAt span86.n span86.n) 0 span86.count = true := by decide +kernel
theorem span87_clear : span87.part (exprelAt span87.n span87.n) 0 span87.count = true := by decide +kernel
theorem span88_clear : span88.part (exprelAt span88.n span88.n) 0 span88.count = true := by decide +kernel
theorem span89_clear : span89.part (exprelAt span89.n span89.n) 0 span89.count = true := by decide +kernel
theorem span90_clear : span90.part (exprelAt span90.n span90.n) 0 span90.count = true := by decide +kernel
theorem span91_clear : span91.part (exprelAt span91.n span91.n) 0 span91.count = true := by decide +kernel
theorem span92_clear : span92.part (exprelAt span92.n span92.n) 0 span92.count = true := by decide +kernel
theorem span93_clear : span93.part (exprelAt span93.n span93.n) 0 span93.count = true := by decide +kernel
theorem span94_clear : span94.part (exprelAt span94.n span94.n) 0 span94.count = true := by decide +kernel
theorem span95_clear : span95.part (exprelAt span95.n span95.n) 0 span95.count = true := by decide +kernel
theorem span96_clear : span96.part (exprelAt span96.n span96.n) 0 span96.count = true := by decide +kernel
theorem span97_clear : span97.part (exprelAt span97.n span97.n) 0 span97.count = true := by decide +kernel
theorem span98_clear : span98.part (exprelAt span98.n span98.n) 0 span98.count = true := by decide +kernel
theorem span99_clear : span99.part (exprelAt span99.n span99.n) 0 span99.count = true := by decide +kernel
theorem span100_clear : span100.part (exprelAt span100.n span100.n) 0 span100.count = true := by decide +kernel
theorem span101_clear : span101.part (exprelAt span101.n span101.n) 0 span101.count = true := by decide +kernel
theorem span102_clear : span102.part (exprelAt span102.n span102.n) 0 span102.count = true := by decide +kernel
theorem span103_clear : span103.part (exprelAt span103.n span103.n) 0 span103.count = true := by decide +kernel
theorem span104_clear : span104.part (exprelAt span104.n span104.n) 0 span104.count = true := by decide +kernel
theorem span105_clear_0 : span105.part (exprelAt span105.n span105.n) 0 8 = true := by decide +kernel
theorem span105_clear_1 : span105.part (exprelAt span105.n span105.n) 8 8 = true := by decide +kernel
theorem span105_clear : span105.part (exprelAt span105.n span105.n) 0 span105.count = true :=
  Span.join span105_clear_0 span105_clear_1 rfl rfl
theorem span106_clear_0 : span106.part (exprelAt span106.n span106.n) 0 8 = true := by decide +kernel
theorem span106_clear_1 : span106.part (exprelAt span106.n span106.n) 8 8 = true := by decide +kernel
theorem span106_clear : span106.part (exprelAt span106.n span106.n) 0 span106.count = true :=
  Span.join span106_clear_0 span106_clear_1 rfl rfl

end AsIf.Exprel
