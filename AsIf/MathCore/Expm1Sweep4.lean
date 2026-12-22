import AsIf.MathCore.Expm1Runs

/-! Sweeps of `expm1f`, part 4. A theorem covers one binade at most, so that its numbers stay below 2 GiB. -/

namespace AsIf.Expm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span38_0 : span38.part 0 74 = true := by decide +kernel
theorem span38_1 : span38.part 74 74 = true := by decide +kernel
theorem span38_2 : span38.part 148 74 = true := by decide +kernel
theorem span38_3 : span38.part 222 74 = true := by decide +kernel
theorem span38_4 : span38.part 296 74 = true := by decide +kernel
theorem span38_01 : span38.part 0 148 = true := Span.join span38_0 span38_1 rfl rfl
theorem span38_02 : span38.part 0 222 = true := Span.join span38_01 span38_2 rfl rfl
theorem span38_03 : span38.part 0 296 = true := Span.join span38_02 span38_3 rfl rfl
theorem span38_clear : span38.part 0 span38.count = true := Span.join span38_03 span38_4 rfl rfl
theorem span39_clear : span39.part 0 span39.count = true := by decide +kernel
theorem span40_clear : span40.part 0 span40.count = true := by decide +kernel
theorem span41_clear : span41.part 0 span41.count = true := by decide +kernel
theorem span42_clear : span42.part 0 span42.count = true := by decide +kernel
theorem span43_clear : span43.part 0 span43.count = true := by decide +kernel
theorem span44_clear : span44.part 0 span44.count = true := by decide +kernel
theorem span45_clear : span45.part 0 span45.count = true := by decide +kernel
theorem span46_clear : span46.part 0 span46.count = true := by decide +kernel
theorem span47_clear : span47.part 0 span47.count = true := by decide +kernel
theorem span48_clear : span48.part 0 span48.count = true := by decide +kernel
theorem span49_clear : span49.part 0 span49.count = true := by decide +kernel
theorem span50_clear : span50.part 0 span50.count = true := by decide +kernel
theorem span51_clear : span51.part 0 span51.count = true := by decide +kernel
theorem span52_clear : span52.part 0 span52.count = true := by decide +kernel
theorem span53_clear : span53.part 0 span53.count = true := by decide +kernel
theorem span54_clear : span54.part 0 span54.count = true := by decide +kernel
theorem span55_clear : span55.part 0 span55.count = true := by decide +kernel
theorem span56_clear : span56.part 0 span56.count = true := by decide +kernel
theorem span57_clear : span57.part 0 span57.count = true := by decide +kernel
theorem span58_clear : span58.part 0 span58.count = true := by decide +kernel
theorem span59_clear : span59.part 0 span59.count = true := by decide +kernel
theorem span60_clear : span60.part 0 span60.count = true := by decide +kernel
theorem span61_clear : span61.part 0 span61.count = true := by decide +kernel
theorem span62_clear : span62.part 0 span62.count = true := by decide +kernel
theorem span63_clear : span63.part 0 span63.count = true := by decide +kernel

end AsIf.Expm1
