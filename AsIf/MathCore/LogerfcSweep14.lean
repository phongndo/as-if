import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 14. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span264_clear_0 : span264.part (tinyAt true kappa 45 span264.n) 0 2 = true := by decide +kernel
theorem span264_clear_1 : span264.part (tinyAt true kappa 45 span264.n) 2 2 = true := by decide +kernel
theorem span264_clear : span264.part (tinyAt true kappa 45 span264.n) 0 span264.count = true :=
  Span.join span264_clear_0 span264_clear_1 rfl rfl
theorem span265_clear_0 : span265.part (tinyAt true kappa 44 span265.n) 0 2 = true := by decide +kernel
theorem span265_clear_1 : span265.part (tinyAt true kappa 44 span265.n) 2 2 = true := by decide +kernel
theorem span265_clear : span265.part (tinyAt true kappa 44 span265.n) 0 span265.count = true :=
  Span.join span265_clear_0 span265_clear_1 rfl rfl
theorem span266_clear_0 : span266.part (tinyAt true kappa 43 span266.n) 0 2 = true := by decide +kernel
theorem span266_clear_1 : span266.part (tinyAt true kappa 43 span266.n) 2 1 = true := by decide +kernel
theorem span266_clear : span266.part (tinyAt true kappa 43 span266.n) 0 span266.count = true :=
  Span.join span266_clear_0 span266_clear_1 rfl rfl
theorem span267_clear : span267.part (tinyAt true kappa 43 span267.n) 0 span267.count = true := by decide +kernel
theorem span268_clear : span268.part (tinyAt true kappa 43 span268.n) 0 span268.count = true := by decide +kernel
theorem span269_clear_0 : span269.part (tinyAt true kappa 42 span269.n) 0 2 = true := by decide +kernel
theorem span269_clear_1 : span269.part (tinyAt true kappa 42 span269.n) 2 1 = true := by decide +kernel
theorem span269_clear : span269.part (tinyAt true kappa 42 span269.n) 0 span269.count = true :=
  Span.join span269_clear_0 span269_clear_1 rfl rfl
theorem span270_clear : span270.part (tinyAt true kappa 42 span270.n) 0 span270.count = true := by decide +kernel
theorem span271_clear_0 : span271.part (tinyAt true kappa 41 span271.n) 0 2 = true := by decide +kernel
theorem span271_clear_1 : span271.part (tinyAt true kappa 41 span271.n) 2 1 = true := by decide +kernel
theorem span271_clear : span271.part (tinyAt true kappa 41 span271.n) 0 span271.count = true :=
  Span.join span271_clear_0 span271_clear_1 rfl rfl
theorem span272_clear : span272.part (tinyAt true kappa 41 span272.n) 0 span272.count = true := by decide +kernel
theorem span273_clear_0 : span273.part (tinyAt true kappa 40 span273.n) 0 2 = true := by decide +kernel
theorem span273_clear_1 : span273.part (tinyAt true kappa 40 span273.n) 2 1 = true := by decide +kernel
theorem span273_clear : span273.part (tinyAt true kappa 40 span273.n) 0 span273.count = true :=
  Span.join span273_clear_0 span273_clear_1 rfl rfl
theorem span274_clear : span274.part (tinyAt true kappa 40 span274.n) 0 span274.count = true := by decide +kernel
theorem span275_clear : span275.part (tinyAt true kappa 40 span275.n) 0 span275.count = true := by decide +kernel
theorem span276_clear : span276.part (tinyAt true kappa 40 span276.n) 0 span276.count = true := by decide +kernel
theorem span277_clear_0 : span277.part (tinyAt true kappa 39 span277.n) 0 2 = true := by decide +kernel
theorem span277_clear_1 : span277.part (tinyAt true kappa 39 span277.n) 2 2 = true := by decide +kernel
theorem span277_clear : span277.part (tinyAt true kappa 39 span277.n) 0 span277.count = true :=
  Span.join span277_clear_0 span277_clear_1 rfl rfl
theorem span278_clear_0 : span278.part (tinyAt true kappa 38 span278.n) 0 2 = true := by decide +kernel
theorem span278_clear_1 : span278.part (tinyAt true kappa 38 span278.n) 2 1 = true := by decide +kernel
theorem span278_clear : span278.part (tinyAt true kappa 38 span278.n) 0 span278.count = true :=
  Span.join span278_clear_0 span278_clear_1 rfl rfl
theorem span279_clear : span279.part (tinyAt true kappa 38 span279.n) 0 span279.count = true := by decide +kernel
theorem span280_clear : span280.part (tinyAt true kappa 38 span280.n) 0 span280.count = true := by decide +kernel
theorem span281_clear_0 : span281.part (tinyAt true kappa 37 span281.n) 0 2 = true := by decide +kernel
theorem span281_clear_1 : span281.part (tinyAt true kappa 37 span281.n) 2 1 = true := by decide +kernel
theorem span281_clear : span281.part (tinyAt true kappa 37 span281.n) 0 span281.count = true :=
  Span.join span281_clear_0 span281_clear_1 rfl rfl
theorem span282_clear : span282.part (tinyAt true kappa 37 span282.n) 0 span282.count = true := by decide +kernel
theorem span283_clear_0 : span283.part (tinyAt true kappa 36 span283.n) 0 2 = true := by decide +kernel
theorem span283_clear_1 : span283.part (tinyAt true kappa 36 span283.n) 2 1 = true := by decide +kernel
theorem span283_clear : span283.part (tinyAt true kappa 36 span283.n) 0 span283.count = true :=
  Span.join span283_clear_0 span283_clear_1 rfl rfl
theorem span284_clear : span284.part (tinyAt true kappa 36 span284.n) 0 span284.count = true := by decide +kernel
theorem span285_clear_0 : span285.part (tinyAt true kappa 35 span285.n) 0 2 = true := by decide +kernel
theorem span285_clear_1 : span285.part (tinyAt true kappa 35 span285.n) 2 2 = true := by decide +kernel
theorem span285_clear : span285.part (tinyAt true kappa 35 span285.n) 0 span285.count = true :=
  Span.join span285_clear_0 span285_clear_1 rfl rfl

end AsIf.Logerfc
