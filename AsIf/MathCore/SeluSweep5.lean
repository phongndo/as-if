import AsIf.MathCore.SeluRuns

/-! Sweeps of `seluf`, part 5. A theorem covers one binade at most. -/

namespace AsIf.Selu
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span11_0 : span11.part 0 23 = true := by decide +kernel
theorem span11_1 : span11.part 23 23 = true := by decide +kernel
theorem span11_2 : span11.part 46 23 = true := by decide +kernel
theorem span11_3 : span11.part 69 24 = true := by decide +kernel
theorem span11_01 : span11.part 0 46 = true := Span.join span11_0 span11_1 rfl rfl
theorem span11_02 : span11.part 0 69 = true := Span.join span11_01 span11_2 rfl rfl
theorem span11_clear : span11.part 0 span11.count = true := Span.join span11_02 span11_3 rfl rfl
theorem span12_0 : span12.part 0 37 = true := by decide +kernel
theorem span12_1 : span12.part 37 37 = true := by decide +kernel
theorem span12_2 : span12.part 74 37 = true := by decide +kernel
theorem span12_3 : span12.part 111 37 = true := by decide +kernel
theorem span12_4 : span12.part 148 38 = true := by decide +kernel
theorem span12_01 : span12.part 0 74 = true := Span.join span12_0 span12_1 rfl rfl
theorem span12_02 : span12.part 0 111 = true := Span.join span12_01 span12_2 rfl rfl
theorem span12_03 : span12.part 0 148 = true := Span.join span12_02 span12_3 rfl rfl
theorem span12_clear : span12.part 0 span12.count = true := Span.join span12_03 span12_4 rfl rfl
theorem span13_0 : span13.part 0 74 = true := by decide +kernel
theorem span13_1 : span13.part 74 74 = true := by decide +kernel
theorem span13_2 : span13.part 148 74 = true := by decide +kernel
theorem span13_3 : span13.part 222 74 = true := by decide +kernel
theorem span13_4 : span13.part 296 74 = true := by decide +kernel
theorem span13_01 : span13.part 0 148 = true := Span.join span13_0 span13_1 rfl rfl
theorem span13_02 : span13.part 0 222 = true := Span.join span13_01 span13_2 rfl rfl
theorem span13_03 : span13.part 0 296 = true := Span.join span13_02 span13_3 rfl rfl
theorem span13_clear : span13.part 0 span13.count = true := Span.join span13_03 span13_4 rfl rfl
theorem span14_clear : span14.part 0 span14.count = true := by decide +kernel

end AsIf.Selu
