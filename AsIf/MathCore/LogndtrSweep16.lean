import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 16. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span249_clear_0 : span249.part (fallAt 1 rootInv span249.n 8) 0 64 = true := by decide +kernel
theorem span249_clear_1 : span249.part (fallAt 1 rootInv span249.n 8) 64 64 = true := by decide +kernel
theorem span249_clear_2 : span249.part (fallAt 1 rootInv span249.n 8) 128 64 = true := by decide +kernel
theorem span249_clear_3 : span249.part (fallAt 1 rootInv span249.n 8) 192 64 = true := by decide +kernel
theorem span249_clear_4 : span249.part (fallAt 1 rootInv span249.n 8) 256 64 = true := by decide +kernel
theorem span249_clear_5 : span249.part (fallAt 1 rootInv span249.n 8) 320 64 = true := by decide +kernel
theorem span249_clear_6 : span249.part (fallAt 1 rootInv span249.n 8) 384 64 = true := by decide +kernel
theorem span249_clear_7 : span249.part (fallAt 1 rootInv span249.n 8) 448 64 = true := by decide +kernel
theorem span249_upto_1 : span249.part (fallAt 1 rootInv span249.n 8) 0 128 = true :=
  Span.join span249_clear_0 span249_clear_1 rfl rfl
theorem span249_upto_2 : span249.part (fallAt 1 rootInv span249.n 8) 0 192 = true :=
  Span.join span249_upto_1 span249_clear_2 rfl rfl
theorem span249_upto_3 : span249.part (fallAt 1 rootInv span249.n 8) 0 256 = true :=
  Span.join span249_upto_2 span249_clear_3 rfl rfl
theorem span249_upto_4 : span249.part (fallAt 1 rootInv span249.n 8) 0 320 = true :=
  Span.join span249_upto_3 span249_clear_4 rfl rfl
theorem span249_upto_5 : span249.part (fallAt 1 rootInv span249.n 8) 0 384 = true :=
  Span.join span249_upto_4 span249_clear_5 rfl rfl
theorem span249_upto_6 : span249.part (fallAt 1 rootInv span249.n 8) 0 448 = true :=
  Span.join span249_upto_5 span249_clear_6 rfl rfl
theorem span249_clear : span249.part (fallAt 1 rootInv span249.n 8) 0 span249.count = true :=
  Span.join span249_upto_6 span249_clear_7 rfl rfl
theorem span250_clear_0 : span250.part (fallAt 1 rootInv span250.n 8) 0 64 = true := by decide +kernel
theorem span250_clear_1 : span250.part (fallAt 1 rootInv span250.n 8) 64 64 = true := by decide +kernel
theorem span250_clear_2 : span250.part (fallAt 1 rootInv span250.n 8) 128 64 = true := by decide +kernel
theorem span250_clear_3 : span250.part (fallAt 1 rootInv span250.n 8) 192 64 = true := by decide +kernel
theorem span250_clear_4 : span250.part (fallAt 1 rootInv span250.n 8) 256 64 = true := by decide +kernel
theorem span250_clear_5 : span250.part (fallAt 1 rootInv span250.n 8) 320 64 = true := by decide +kernel
theorem span250_clear_6 : span250.part (fallAt 1 rootInv span250.n 8) 384 64 = true := by decide +kernel
theorem span250_clear_7 : span250.part (fallAt 1 rootInv span250.n 8) 448 64 = true := by decide +kernel
theorem span250_upto_1 : span250.part (fallAt 1 rootInv span250.n 8) 0 128 = true :=
  Span.join span250_clear_0 span250_clear_1 rfl rfl
theorem span250_upto_2 : span250.part (fallAt 1 rootInv span250.n 8) 0 192 = true :=
  Span.join span250_upto_1 span250_clear_2 rfl rfl
theorem span250_upto_3 : span250.part (fallAt 1 rootInv span250.n 8) 0 256 = true :=
  Span.join span250_upto_2 span250_clear_3 rfl rfl
theorem span250_upto_4 : span250.part (fallAt 1 rootInv span250.n 8) 0 320 = true :=
  Span.join span250_upto_3 span250_clear_4 rfl rfl
theorem span250_upto_5 : span250.part (fallAt 1 rootInv span250.n 8) 0 384 = true :=
  Span.join span250_upto_4 span250_clear_5 rfl rfl
theorem span250_upto_6 : span250.part (fallAt 1 rootInv span250.n 8) 0 448 = true :=
  Span.join span250_upto_5 span250_clear_6 rfl rfl
theorem span250_clear : span250.part (fallAt 1 rootInv span250.n 8) 0 span250.count = true :=
  Span.join span250_upto_6 span250_clear_7 rfl rfl

end AsIf.Logndtr
