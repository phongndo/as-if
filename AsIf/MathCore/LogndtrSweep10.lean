import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 10. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span251_clear : span251.part (farAt 1 invRoot (2^48) 3 span251.n 8) 0 span251.count = true := by decide +kernel
theorem span252_clear_0 : span252.part (farAt 1 invRoot (2^48) 4 span252.n 8) 0 16 = true := by decide +kernel
theorem span252_clear_1 : span252.part (farAt 1 invRoot (2^48) 4 span252.n 8) 16 16 = true := by decide +kernel
theorem span252_clear_2 : span252.part (farAt 1 invRoot (2^48) 4 span252.n 8) 32 16 = true := by decide +kernel
theorem span252_clear_3 : span252.part (farAt 1 invRoot (2^48) 4 span252.n 8) 48 16 = true := by decide +kernel
theorem span252_clear_01 : span252.part (farAt 1 invRoot (2^48) 4 span252.n 8) 0 32 = true :=
  Span.join span252_clear_0 span252_clear_1 rfl rfl
theorem span252_clear_02 : span252.part (farAt 1 invRoot (2^48) 4 span252.n 8) 0 48 = true :=
  Span.join span252_clear_01 span252_clear_2 rfl rfl
theorem span252_clear : span252.part (farAt 1 invRoot (2^48) 4 span252.n 8) 0 span252.count = true :=
  Span.join span252_clear_02 span252_clear_3 rfl rfl
theorem span253_clear_0 : span253.part (farAt 1 invRoot (2^48) 5 span253.n 8) 0 16 = true := by decide +kernel
theorem span253_clear_1 : span253.part (farAt 1 invRoot (2^48) 5 span253.n 8) 16 16 = true := by decide +kernel
theorem span253_clear_2 : span253.part (farAt 1 invRoot (2^48) 5 span253.n 8) 32 16 = true := by decide +kernel
theorem span253_clear_3 : span253.part (farAt 1 invRoot (2^48) 5 span253.n 8) 48 16 = true := by decide +kernel
theorem span253_clear_01 : span253.part (farAt 1 invRoot (2^48) 5 span253.n 8) 0 32 = true :=
  Span.join span253_clear_0 span253_clear_1 rfl rfl
theorem span253_clear_02 : span253.part (farAt 1 invRoot (2^48) 5 span253.n 8) 0 48 = true :=
  Span.join span253_clear_01 span253_clear_2 rfl rfl
theorem span253_clear : span253.part (farAt 1 invRoot (2^48) 5 span253.n 8) 0 span253.count = true :=
  Span.join span253_clear_02 span253_clear_3 rfl rfl
theorem span254_clear : span254.part (farAt 1 invRoot (2^48) 6 span254.n 8) 0 span254.count = true := by decide +kernel
theorem span255_clear : span255.part (farAt 1 invRoot (2^48) 6 span255.n 8) 0 span255.count = true := by decide +kernel
theorem span256_clear_0 : span256.part (farAt 1 invRoot (2^48) 6 span256.n 8) 0 19 = true := by decide +kernel
theorem span256_clear_1 : span256.part (farAt 1 invRoot (2^48) 6 span256.n 8) 19 18 = true := by decide +kernel
theorem span256_clear : span256.part (farAt 1 invRoot (2^48) 6 span256.n 8) 0 span256.count = true :=
  Span.join span256_clear_0 span256_clear_1 rfl rfl
theorem span257_clear_0 : span257.part (farAt 1 invRoot (2^48) 7 span257.n 8) 0 22 = true := by decide +kernel
theorem span257_clear_1 : span257.part (farAt 1 invRoot (2^48) 7 span257.n 8) 22 22 = true := by decide +kernel
theorem span257_clear_2 : span257.part (farAt 1 invRoot (2^48) 7 span257.n 8) 44 20 = true := by decide +kernel
theorem span257_clear_01 : span257.part (farAt 1 invRoot (2^48) 7 span257.n 8) 0 44 = true :=
  Span.join span257_clear_0 span257_clear_1 rfl rfl
theorem span257_clear : span257.part (farAt 1 invRoot (2^48) 7 span257.n 8) 0 span257.count = true :=
  Span.join span257_clear_01 span257_clear_2 rfl rfl
theorem span258_clear_0 : span258.part (farAt 1 invRoot (2^48) 8 span258.n 8) 0 22 = true := by decide +kernel
theorem span258_clear_1 : span258.part (farAt 1 invRoot (2^48) 8 span258.n 8) 22 22 = true := by decide +kernel
theorem span258_clear_2 : span258.part (farAt 1 invRoot (2^48) 8 span258.n 8) 44 20 = true := by decide +kernel
theorem span258_clear_01 : span258.part (farAt 1 invRoot (2^48) 8 span258.n 8) 0 44 = true :=
  Span.join span258_clear_0 span258_clear_1 rfl rfl
theorem span258_clear : span258.part (farAt 1 invRoot (2^48) 8 span258.n 8) 0 span258.count = true :=
  Span.join span258_clear_01 span258_clear_2 rfl rfl

end AsIf.Logndtr
