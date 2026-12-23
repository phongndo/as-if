import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 12. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span276_clear_0 : span276.part (farAt 1 invRoot (2^48) 18 span276.n 8) 0 22 = true := by decide +kernel
theorem span276_clear_1 : span276.part (farAt 1 invRoot (2^48) 18 span276.n 8) 22 22 = true := by decide +kernel
theorem span276_clear_2 : span276.part (farAt 1 invRoot (2^48) 18 span276.n 8) 44 20 = true := by decide +kernel
theorem span276_clear_01 : span276.part (farAt 1 invRoot (2^48) 18 span276.n 8) 0 44 = true :=
  Span.join span276_clear_0 span276_clear_1 rfl rfl
theorem span276_clear : span276.part (farAt 1 invRoot (2^48) 18 span276.n 8) 0 span276.count = true :=
  Span.join span276_clear_01 span276_clear_2 rfl rfl
theorem span277_clear_0 : span277.part (farAt 1 invRoot (2^48) 19 span277.n 8) 0 22 = true := by decide +kernel
theorem span277_clear_1 : span277.part (farAt 1 invRoot (2^48) 19 span277.n 8) 22 22 = true := by decide +kernel
theorem span277_clear_2 : span277.part (farAt 1 invRoot (2^48) 19 span277.n 8) 44 20 = true := by decide +kernel
theorem span277_clear_01 : span277.part (farAt 1 invRoot (2^48) 19 span277.n 8) 0 44 = true :=
  Span.join span277_clear_0 span277_clear_1 rfl rfl
theorem span277_clear : span277.part (farAt 1 invRoot (2^48) 19 span277.n 8) 0 span277.count = true :=
  Span.join span277_clear_01 span277_clear_2 rfl rfl
theorem span278_clear : span278.part (farAt 1 invRoot (2^48) 20 span278.n 8) 0 span278.count = true := by decide +kernel
theorem span279_clear : span279.part (farAt 1 invRoot (2^48) 20 span279.n 8) 0 span279.count = true := by decide +kernel
theorem span280_clear : span280.part (farAt 1 invRoot (2^48) 20 span280.n 8) 0 span280.count = true := by decide +kernel
theorem span281_clear_0 : span281.part (farAt 1 invRoot (2^48) 20 span281.n 8) 0 21 = true := by decide +kernel
theorem span281_clear_1 : span281.part (farAt 1 invRoot (2^48) 20 span281.n 8) 21 21 = true := by decide +kernel
theorem span281_clear_2 : span281.part (farAt 1 invRoot (2^48) 20 span281.n 8) 42 21 = true := by decide +kernel
theorem span281_clear_01 : span281.part (farAt 1 invRoot (2^48) 20 span281.n 8) 0 42 = true :=
  Span.join span281_clear_0 span281_clear_1 rfl rfl
theorem span281_clear : span281.part (farAt 1 invRoot (2^48) 20 span281.n 8) 0 span281.count = true :=
  Span.join span281_clear_01 span281_clear_2 rfl rfl
theorem span282_clear_0 : span282.part (farAt 1 invRoot (2^48) 21 span282.n 8) 0 22 = true := by decide +kernel
theorem span282_clear_1 : span282.part (farAt 1 invRoot (2^48) 21 span282.n 8) 22 22 = true := by decide +kernel
theorem span282_clear_2 : span282.part (farAt 1 invRoot (2^48) 21 span282.n 8) 44 20 = true := by decide +kernel
theorem span282_clear_01 : span282.part (farAt 1 invRoot (2^48) 21 span282.n 8) 0 44 = true :=
  Span.join span282_clear_0 span282_clear_1 rfl rfl
theorem span282_clear : span282.part (farAt 1 invRoot (2^48) 21 span282.n 8) 0 span282.count = true :=
  Span.join span282_clear_01 span282_clear_2 rfl rfl
theorem span283_clear_0 : span283.part (farAt 1 invRoot (2^48) 22 span283.n 8) 0 22 = true := by decide +kernel
theorem span283_clear_1 : span283.part (farAt 1 invRoot (2^48) 22 span283.n 8) 22 22 = true := by decide +kernel
theorem span283_clear_2 : span283.part (farAt 1 invRoot (2^48) 22 span283.n 8) 44 20 = true := by decide +kernel
theorem span283_clear_01 : span283.part (farAt 1 invRoot (2^48) 22 span283.n 8) 0 44 = true :=
  Span.join span283_clear_0 span283_clear_1 rfl rfl
theorem span283_clear : span283.part (farAt 1 invRoot (2^48) 22 span283.n 8) 0 span283.count = true :=
  Span.join span283_clear_01 span283_clear_2 rfl rfl

end AsIf.Logndtr
