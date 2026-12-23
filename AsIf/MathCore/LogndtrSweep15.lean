import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 15. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span247_clear_0 : span247.part (fallAt 1 rootInv span247.n 8) 0 64 = true := by decide +kernel
theorem span247_clear_1 : span247.part (fallAt 1 rootInv span247.n 8) 64 64 = true := by decide +kernel
theorem span247_clear_2 : span247.part (fallAt 1 rootInv span247.n 8) 128 64 = true := by decide +kernel
theorem span247_clear_3 : span247.part (fallAt 1 rootInv span247.n 8) 192 64 = true := by decide +kernel
theorem span247_clear_4 : span247.part (fallAt 1 rootInv span247.n 8) 256 64 = true := by decide +kernel
theorem span247_clear_5 : span247.part (fallAt 1 rootInv span247.n 8) 320 64 = true := by decide +kernel
theorem span247_clear_6 : span247.part (fallAt 1 rootInv span247.n 8) 384 64 = true := by decide +kernel
theorem span247_clear_7 : span247.part (fallAt 1 rootInv span247.n 8) 448 64 = true := by decide +kernel
theorem span247_upto_1 : span247.part (fallAt 1 rootInv span247.n 8) 0 128 = true :=
  Span.join span247_clear_0 span247_clear_1 rfl rfl
theorem span247_upto_2 : span247.part (fallAt 1 rootInv span247.n 8) 0 192 = true :=
  Span.join span247_upto_1 span247_clear_2 rfl rfl
theorem span247_upto_3 : span247.part (fallAt 1 rootInv span247.n 8) 0 256 = true :=
  Span.join span247_upto_2 span247_clear_3 rfl rfl
theorem span247_upto_4 : span247.part (fallAt 1 rootInv span247.n 8) 0 320 = true :=
  Span.join span247_upto_3 span247_clear_4 rfl rfl
theorem span247_upto_5 : span247.part (fallAt 1 rootInv span247.n 8) 0 384 = true :=
  Span.join span247_upto_4 span247_clear_5 rfl rfl
theorem span247_upto_6 : span247.part (fallAt 1 rootInv span247.n 8) 0 448 = true :=
  Span.join span247_upto_5 span247_clear_6 rfl rfl
theorem span247_clear : span247.part (fallAt 1 rootInv span247.n 8) 0 span247.count = true :=
  Span.join span247_upto_6 span247_clear_7 rfl rfl
theorem span248_clear_0 : span248.part (fallAt 1 rootInv span248.n 8) 0 64 = true := by decide +kernel
theorem span248_clear_1 : span248.part (fallAt 1 rootInv span248.n 8) 64 64 = true := by decide +kernel
theorem span248_clear_2 : span248.part (fallAt 1 rootInv span248.n 8) 128 64 = true := by decide +kernel
theorem span248_clear_3 : span248.part (fallAt 1 rootInv span248.n 8) 192 64 = true := by decide +kernel
theorem span248_clear_4 : span248.part (fallAt 1 rootInv span248.n 8) 256 64 = true := by decide +kernel
theorem span248_clear_5 : span248.part (fallAt 1 rootInv span248.n 8) 320 64 = true := by decide +kernel
theorem span248_clear_6 : span248.part (fallAt 1 rootInv span248.n 8) 384 64 = true := by decide +kernel
theorem span248_clear_7 : span248.part (fallAt 1 rootInv span248.n 8) 448 64 = true := by decide +kernel
theorem span248_upto_1 : span248.part (fallAt 1 rootInv span248.n 8) 0 128 = true :=
  Span.join span248_clear_0 span248_clear_1 rfl rfl
theorem span248_upto_2 : span248.part (fallAt 1 rootInv span248.n 8) 0 192 = true :=
  Span.join span248_upto_1 span248_clear_2 rfl rfl
theorem span248_upto_3 : span248.part (fallAt 1 rootInv span248.n 8) 0 256 = true :=
  Span.join span248_upto_2 span248_clear_3 rfl rfl
theorem span248_upto_4 : span248.part (fallAt 1 rootInv span248.n 8) 0 320 = true :=
  Span.join span248_upto_3 span248_clear_4 rfl rfl
theorem span248_upto_5 : span248.part (fallAt 1 rootInv span248.n 8) 0 384 = true :=
  Span.join span248_upto_4 span248_clear_5 rfl rfl
theorem span248_upto_6 : span248.part (fallAt 1 rootInv span248.n 8) 0 448 = true :=
  Span.join span248_upto_5 span248_clear_6 rfl rfl
theorem span248_clear : span248.part (fallAt 1 rootInv span248.n 8) 0 span248.count = true :=
  Span.join span248_upto_6 span248_clear_7 rfl rfl

end AsIf.Logndtr
