import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 9. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span241_clear : span241.part (fallAt 1 rootInv span241.n 8) 0 span241.count = true := by decide +kernel
theorem span243_clear_0 : span243.part (fallAt 1 rootInv span243.n 8) 0 16 = true := by decide +kernel
theorem span243_clear_1 : span243.part (fallAt 1 rootInv span243.n 8) 16 16 = true := by decide +kernel
theorem span243_clear : span243.part (fallAt 1 rootInv span243.n 8) 0 span243.count = true :=
  Span.join span243_clear_0 span243_clear_1 rfl rfl
theorem span244_clear_0 : span244.part (fallAt 1 rootInv span244.n 8) 0 43 = true := by decide +kernel
theorem span244_clear_1 : span244.part (fallAt 1 rootInv span244.n 8) 43 43 = true := by decide +kernel
theorem span244_clear_2 : span244.part (fallAt 1 rootInv span244.n 8) 86 42 = true := by decide +kernel
theorem span244_clear_01 : span244.part (fallAt 1 rootInv span244.n 8) 0 86 = true :=
  Span.join span244_clear_0 span244_clear_1 rfl rfl
theorem span244_clear : span244.part (fallAt 1 rootInv span244.n 8) 0 span244.count = true :=
  Span.join span244_clear_01 span244_clear_2 rfl rfl
theorem span242_clear_0 : span242.part (fallAt 1 rootInv span242.n 8) 0 64 = true := by decide +kernel
theorem span242_clear_1 : span242.part (fallAt 1 rootInv span242.n 8) 64 64 = true := by decide +kernel
theorem span242_clear_2 : span242.part (fallAt 1 rootInv span242.n 8) 128 26 = true := by decide +kernel
theorem span242_upto_1 : span242.part (fallAt 1 rootInv span242.n 8) 0 128 = true :=
  Span.join span242_clear_0 span242_clear_1 rfl rfl
theorem span242_clear : span242.part (fallAt 1 rootInv span242.n 8) 0 span242.count = true :=
  Span.join span242_upto_1 span242_clear_2 rfl rfl
theorem span245_clear_0 : span245.part (fallAt 1 rootInv span245.n 8) 0 64 = true := by decide +kernel
theorem span245_clear_1 : span245.part (fallAt 1 rootInv span245.n 8) 64 64 = true := by decide +kernel
theorem span245_clear_2 : span245.part (fallAt 1 rootInv span245.n 8) 128 64 = true := by decide +kernel
theorem span245_clear_3 : span245.part (fallAt 1 rootInv span245.n 8) 192 64 = true := by decide +kernel
theorem span245_upto_1 : span245.part (fallAt 1 rootInv span245.n 8) 0 128 = true :=
  Span.join span245_clear_0 span245_clear_1 rfl rfl
theorem span245_upto_2 : span245.part (fallAt 1 rootInv span245.n 8) 0 192 = true :=
  Span.join span245_upto_1 span245_clear_2 rfl rfl
theorem span245_clear : span245.part (fallAt 1 rootInv span245.n 8) 0 span245.count = true :=
  Span.join span245_upto_2 span245_clear_3 rfl rfl
theorem span246_clear_0 : span246.part (fallAt 1 rootInv span246.n 8) 0 64 = true := by decide +kernel
theorem span246_clear_1 : span246.part (fallAt 1 rootInv span246.n 8) 64 64 = true := by decide +kernel
theorem span246_clear_2 : span246.part (fallAt 1 rootInv span246.n 8) 128 64 = true := by decide +kernel
theorem span246_clear_3 : span246.part (fallAt 1 rootInv span246.n 8) 192 64 = true := by decide +kernel
theorem span246_upto_1 : span246.part (fallAt 1 rootInv span246.n 8) 0 128 = true :=
  Span.join span246_clear_0 span246_clear_1 rfl rfl
theorem span246_upto_2 : span246.part (fallAt 1 rootInv span246.n 8) 0 192 = true :=
  Span.join span246_upto_1 span246_clear_2 rfl rfl
theorem span246_clear : span246.part (fallAt 1 rootInv span246.n 8) 0 span246.count = true :=
  Span.join span246_upto_2 span246_clear_3 rfl rfl

end AsIf.Logndtr
