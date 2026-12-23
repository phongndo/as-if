import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 13. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span84_clear_0 : span84.part (lossAt rootInv span84.n 12) 0 64 = true := by decide +kernel
theorem span84_clear_1 : span84.part (lossAt rootInv span84.n 12) 64 64 = true := by decide +kernel
theorem span84_clear_2 : span84.part (lossAt rootInv span84.n 12) 128 32 = true := by decide +kernel
theorem span84_upto_1 : span84.part (lossAt rootInv span84.n 12) 0 128 = true :=
  Span.join span84_clear_0 span84_clear_1 rfl rfl
theorem span84_clear : span84.part (lossAt rootInv span84.n 12) 0 span84.count = true :=
  Span.join span84_upto_1 span84_clear_2 rfl rfl
theorem span85_clear_0 : span85.part (lossAt rootInv span85.n 12) 0 64 = true := by decide +kernel
theorem span85_clear_1 : span85.part (lossAt rootInv span85.n 12) 64 64 = true := by decide +kernel
theorem span85_clear_2 : span85.part (lossAt rootInv span85.n 12) 128 64 = true := by decide +kernel
theorem span85_clear_3 : span85.part (lossAt rootInv span85.n 12) 192 32 = true := by decide +kernel
theorem span85_upto_1 : span85.part (lossAt rootInv span85.n 12) 0 128 = true :=
  Span.join span85_clear_0 span85_clear_1 rfl rfl
theorem span85_upto_2 : span85.part (lossAt rootInv span85.n 12) 0 192 = true :=
  Span.join span85_upto_1 span85_clear_2 rfl rfl
theorem span85_clear : span85.part (lossAt rootInv span85.n 12) 0 span85.count = true :=
  Span.join span85_upto_2 span85_clear_3 rfl rfl
theorem span86_clear_0 : span86.part (lossAt rootInv span86.n 12) 0 64 = true := by decide +kernel
theorem span86_clear_1 : span86.part (lossAt rootInv span86.n 12) 64 64 = true := by decide +kernel
theorem span86_clear_2 : span86.part (lossAt rootInv span86.n 12) 128 64 = true := by decide +kernel
theorem span86_clear_3 : span86.part (lossAt rootInv span86.n 12) 192 64 = true := by decide +kernel
theorem span86_clear_4 : span86.part (lossAt rootInv span86.n 12) 256 64 = true := by decide +kernel
theorem span86_clear_5 : span86.part (lossAt rootInv span86.n 12) 320 64 = true := by decide +kernel
theorem span86_upto_1 : span86.part (lossAt rootInv span86.n 12) 0 128 = true :=
  Span.join span86_clear_0 span86_clear_1 rfl rfl
theorem span86_upto_2 : span86.part (lossAt rootInv span86.n 12) 0 192 = true :=
  Span.join span86_upto_1 span86_clear_2 rfl rfl
theorem span86_upto_3 : span86.part (lossAt rootInv span86.n 12) 0 256 = true :=
  Span.join span86_upto_2 span86_clear_3 rfl rfl
theorem span86_upto_4 : span86.part (lossAt rootInv span86.n 12) 0 320 = true :=
  Span.join span86_upto_3 span86_clear_4 rfl rfl
theorem span86_clear : span86.part (lossAt rootInv span86.n 12) 0 span86.count = true :=
  Span.join span86_upto_4 span86_clear_5 rfl rfl

end AsIf.Logndtr
