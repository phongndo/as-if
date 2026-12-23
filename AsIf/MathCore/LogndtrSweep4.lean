import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 4. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span69_clear : span69.part (lossAt rootInv span69.n 12) 0 span69.count = true := by decide +kernel
theorem span70_clear : span70.part (lossAt rootInv span70.n 12) 0 span70.count = true := by decide +kernel
theorem span71_clear : span71.part (lossAt rootInv span71.n 12) 0 span71.count = true := by decide +kernel
theorem span72_clear : span72.part (lossAt rootInv span72.n 12) 0 span72.count = true := by decide +kernel
theorem span73_clear : span73.part (lossAt rootInv span73.n 12) 0 span73.count = true := by decide +kernel
theorem span74_clear : span74.part (lossAt rootInv span74.n 12) 0 span74.count = true := by decide +kernel
theorem span75_clear : span75.part (lossAt rootInv span75.n 12) 0 span75.count = true := by decide +kernel
theorem span76_clear : span76.part (lossAt rootInv span76.n 12) 0 span76.count = true := by decide +kernel
theorem span77_clear : span77.part (lossAt rootInv span77.n 12) 0 span77.count = true := by decide +kernel
theorem span78_clear : span78.part (lossAt rootInv span78.n 12) 0 span78.count = true := by decide +kernel
theorem span79_clear : span79.part (lossAt rootInv span79.n 12) 0 span79.count = true := by decide +kernel
theorem span80_clear : span80.part (lossAt rootInv span80.n 12) 0 span80.count = true := by decide +kernel
theorem span82_clear : span82.part (lossAt rootInv span82.n 12) 0 span82.count = true := by decide +kernel
theorem span83_clear : span83.part (lossAt rootInv span83.n 12) 0 span83.count = true := by decide +kernel
theorem span99_clear : span99.part (lossAt rootInv span99.n 12) 0 span99.count = true := by decide +kernel
theorem span100_clear : span100.part (lossAt rootInv span100.n 12) 0 span100.count = true := by decide +kernel
theorem span101_clear : span101.part (lossAt rootInv span101.n 12) 0 span101.count = true := by decide +kernel
theorem span104_clear : span104.part (lossAt rootInv span104.n 12) 0 span104.count = true := by decide +kernel
theorem span106_clear : span106.part (lossAt rootInv span106.n 12) 0 span106.count = true := by decide +kernel
theorem span107_clear : span107.part (lossAt rootInv span107.n 12) 0 span107.count = true := by decide +kernel
theorem span108_clear : span108.part (lossAt rootInv span108.n 12) 0 span108.count = true := by decide +kernel
theorem span81_clear_0 : span81.part (lossAt rootInv span81.n 12) 0 64 = true := by decide +kernel
theorem span81_clear_1 : span81.part (lossAt rootInv span81.n 12) 64 48 = true := by decide +kernel
theorem span81_clear : span81.part (lossAt rootInv span81.n 12) 0 span81.count = true :=
  Span.join span81_clear_0 span81_clear_1 rfl rfl
theorem span102_clear_0 : span102.part (lossAt rootInv span102.n 12) 0 32 = true := by decide +kernel
theorem span102_clear_1 : span102.part (lossAt rootInv span102.n 12) 32 32 = true := by decide +kernel
theorem span102_clear_2 : span102.part (lossAt rootInv span102.n 12) 64 3 = true := by decide +kernel
theorem span102_upto_1 : span102.part (lossAt rootInv span102.n 12) 0 64 = true :=
  Span.join span102_clear_0 span102_clear_1 rfl rfl
theorem span102_clear : span102.part (lossAt rootInv span102.n 12) 0 span102.count = true :=
  Span.join span102_upto_1 span102_clear_2 rfl rfl
theorem span103_clear_0 : span103.part (lossAt rootInv span103.n 12) 0 32 = true := by decide +kernel
theorem span103_clear_1 : span103.part (lossAt rootInv span103.n 12) 32 17 = true := by decide +kernel
theorem span103_clear : span103.part (lossAt rootInv span103.n 12) 0 span103.count = true :=
  Span.join span103_clear_0 span103_clear_1 rfl rfl
theorem span105_clear_0 : span105.part (lossAt rootInv span105.n 12) 0 32 = true := by decide +kernel
theorem span105_clear_1 : span105.part (lossAt rootInv span105.n 12) 32 32 = true := by decide +kernel
theorem span105_clear_2 : span105.part (lossAt rootInv span105.n 12) 64 6 = true := by decide +kernel
theorem span105_upto_1 : span105.part (lossAt rootInv span105.n 12) 0 64 = true :=
  Span.join span105_clear_0 span105_clear_1 rfl rfl
theorem span105_clear : span105.part (lossAt rootInv span105.n 12) 0 span105.count = true :=
  Span.join span105_upto_1 span105_clear_2 rfl rfl

end AsIf.Logndtr
