import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 11. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span259_clear_0 : span259.part (farAt 1 invRoot (2^48) 9 span259.n 8) 0 21 = true := by decide +kernel
theorem span259_clear_1 : span259.part (farAt 1 invRoot (2^48) 9 span259.n 8) 21 21 = true := by decide +kernel
theorem span259_clear_2 : span259.part (farAt 1 invRoot (2^48) 9 span259.n 8) 42 21 = true := by decide +kernel
theorem span259_clear_01 : span259.part (farAt 1 invRoot (2^48) 9 span259.n 8) 0 42 = true :=
  Span.join span259_clear_0 span259_clear_1 rfl rfl
theorem span259_clear : span259.part (farAt 1 invRoot (2^48) 9 span259.n 8) 0 span259.count = true :=
  Span.join span259_clear_01 span259_clear_2 rfl rfl
theorem span260_clear : span260.part (farAt 1 invRoot (2^48) 9 span260.n 8) 0 span260.count = true := by decide +kernel
theorem span261_clear : span261.part (farAt 1 invRoot (2^48) 10 span261.n 8) 0 span261.count = true := by decide +kernel
theorem span262_clear : span262.part (farAt 1 invRoot (2^48) 10 span262.n 8) 0 span262.count = true := by decide +kernel
theorem span263_clear_0 : span263.part (farAt 1 invRoot (2^48) 10 span263.n 8) 0 21 = true := by decide +kernel
theorem span263_clear_1 : span263.part (farAt 1 invRoot (2^48) 10 span263.n 8) 21 21 = true := by decide +kernel
theorem span263_clear_2 : span263.part (farAt 1 invRoot (2^48) 10 span263.n 8) 42 20 = true := by decide +kernel
theorem span263_clear_01 : span263.part (farAt 1 invRoot (2^48) 10 span263.n 8) 0 42 = true :=
  Span.join span263_clear_0 span263_clear_1 rfl rfl
theorem span263_clear : span263.part (farAt 1 invRoot (2^48) 10 span263.n 8) 0 span263.count = true :=
  Span.join span263_clear_01 span263_clear_2 rfl rfl
theorem span264_clear : span264.part (farAt 1 invRoot (2^48) 10 span264.n 8) 0 span264.count = true := by decide +kernel
theorem span265_clear : span265.part (farAt 1 invRoot (2^48) 10 span265.n 8) 0 span265.count = true := by decide +kernel
theorem span266_clear : span266.part (farAt 1 invRoot (2^48) 11 span266.n 8) 0 span266.count = true := by decide +kernel
theorem span267_clear : span267.part (farAt 1 invRoot (2^48) 11 span267.n 8) 0 span267.count = true := by decide +kernel
theorem span268_clear : span268.part (farAt 1 invRoot (2^48) 11 span268.n 8) 0 span268.count = true := by decide +kernel
theorem span269_clear_0 : span269.part (farAt 1 invRoot (2^48) 11 span269.n 8) 0 19 = true := by decide +kernel
theorem span269_clear_1 : span269.part (farAt 1 invRoot (2^48) 11 span269.n 8) 19 18 = true := by decide +kernel
theorem span269_clear : span269.part (farAt 1 invRoot (2^48) 11 span269.n 8) 0 span269.count = true :=
  Span.join span269_clear_0 span269_clear_1 rfl rfl
theorem span270_clear_0 : span270.part (farAt 1 invRoot (2^48) 12 span270.n 8) 0 22 = true := by decide +kernel
theorem span270_clear_1 : span270.part (farAt 1 invRoot (2^48) 12 span270.n 8) 22 22 = true := by decide +kernel
theorem span270_clear_2 : span270.part (farAt 1 invRoot (2^48) 12 span270.n 8) 44 20 = true := by decide +kernel
theorem span270_clear_01 : span270.part (farAt 1 invRoot (2^48) 12 span270.n 8) 0 44 = true :=
  Span.join span270_clear_0 span270_clear_1 rfl rfl
theorem span270_clear : span270.part (farAt 1 invRoot (2^48) 12 span270.n 8) 0 span270.count = true :=
  Span.join span270_clear_01 span270_clear_2 rfl rfl
theorem span271_clear_0 : span271.part (farAt 1 invRoot (2^48) 13 span271.n 8) 0 22 = true := by decide +kernel
theorem span271_clear_1 : span271.part (farAt 1 invRoot (2^48) 13 span271.n 8) 22 22 = true := by decide +kernel
theorem span271_clear_2 : span271.part (farAt 1 invRoot (2^48) 13 span271.n 8) 44 20 = true := by decide +kernel
theorem span271_clear_01 : span271.part (farAt 1 invRoot (2^48) 13 span271.n 8) 0 44 = true :=
  Span.join span271_clear_0 span271_clear_1 rfl rfl
theorem span271_clear : span271.part (farAt 1 invRoot (2^48) 13 span271.n 8) 0 span271.count = true :=
  Span.join span271_clear_01 span271_clear_2 rfl rfl
theorem span272_clear_0 : span272.part (farAt 1 invRoot (2^48) 14 span272.n 8) 0 22 = true := by decide +kernel
theorem span272_clear_1 : span272.part (farAt 1 invRoot (2^48) 14 span272.n 8) 22 22 = true := by decide +kernel
theorem span272_clear_2 : span272.part (farAt 1 invRoot (2^48) 14 span272.n 8) 44 20 = true := by decide +kernel
theorem span272_clear_01 : span272.part (farAt 1 invRoot (2^48) 14 span272.n 8) 0 44 = true :=
  Span.join span272_clear_0 span272_clear_1 rfl rfl
theorem span272_clear : span272.part (farAt 1 invRoot (2^48) 14 span272.n 8) 0 span272.count = true :=
  Span.join span272_clear_01 span272_clear_2 rfl rfl
theorem span273_clear_0 : span273.part (farAt 1 invRoot (2^48) 15 span273.n 8) 0 22 = true := by decide +kernel
theorem span273_clear_1 : span273.part (farAt 1 invRoot (2^48) 15 span273.n 8) 22 22 = true := by decide +kernel
theorem span273_clear_2 : span273.part (farAt 1 invRoot (2^48) 15 span273.n 8) 44 20 = true := by decide +kernel
theorem span273_clear_01 : span273.part (farAt 1 invRoot (2^48) 15 span273.n 8) 0 44 = true :=
  Span.join span273_clear_0 span273_clear_1 rfl rfl
theorem span273_clear : span273.part (farAt 1 invRoot (2^48) 15 span273.n 8) 0 span273.count = true :=
  Span.join span273_clear_01 span273_clear_2 rfl rfl
theorem span274_clear_0 : span274.part (farAt 1 invRoot (2^48) 16 span274.n 8) 0 22 = true := by decide +kernel
theorem span274_clear_1 : span274.part (farAt 1 invRoot (2^48) 16 span274.n 8) 22 22 = true := by decide +kernel
theorem span274_clear_2 : span274.part (farAt 1 invRoot (2^48) 16 span274.n 8) 44 20 = true := by decide +kernel
theorem span274_clear_01 : span274.part (farAt 1 invRoot (2^48) 16 span274.n 8) 0 44 = true :=
  Span.join span274_clear_0 span274_clear_1 rfl rfl
theorem span274_clear : span274.part (farAt 1 invRoot (2^48) 16 span274.n 8) 0 span274.count = true :=
  Span.join span274_clear_01 span274_clear_2 rfl rfl
theorem span275_clear_0 : span275.part (farAt 1 invRoot (2^48) 17 span275.n 8) 0 22 = true := by decide +kernel
theorem span275_clear_1 : span275.part (farAt 1 invRoot (2^48) 17 span275.n 8) 22 22 = true := by decide +kernel
theorem span275_clear_2 : span275.part (farAt 1 invRoot (2^48) 17 span275.n 8) 44 20 = true := by decide +kernel
theorem span275_clear_01 : span275.part (farAt 1 invRoot (2^48) 17 span275.n 8) 0 44 = true :=
  Span.join span275_clear_0 span275_clear_1 rfl rfl
theorem span275_clear : span275.part (farAt 1 invRoot (2^48) 17 span275.n 8) 0 span275.count = true :=
  Span.join span275_clear_01 span275_clear_2 rfl rfl

end AsIf.Logndtr
