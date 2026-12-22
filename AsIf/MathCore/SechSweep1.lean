import AsIf.MathCore.SechRuns

/-! Sweeps of `sechf`, part 1. The parts keep the numbers of a theorem small. -/

namespace AsIf.Sech

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear : span0.part 0 span0.count = true := by decide +kernel
theorem span1_clear : span1.part 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part 0 span3.count = true := by decide +kernel
theorem span4_clear : span4.part 0 span4.count = true := by decide +kernel
theorem span5_clear : span5.part 0 span5.count = true := by decide +kernel
theorem span6_clear : span6.part 0 span6.count = true := by decide +kernel
theorem span7_clear : span7.part 0 span7.count = true := by decide +kernel
theorem span8_clear : span8.part 0 span8.count = true := by decide +kernel
theorem span9_clear : span9.part 0 span9.count = true := by decide +kernel
theorem span10_clear : span10.part 0 span10.count = true := by decide +kernel
theorem span11_clear_0 : span11.part 0 6 = true := by decide +kernel
theorem span11_clear_1 : span11.part 6 7 = true := by decide +kernel
theorem span11_clear : span11.part 0 span11.count = true :=
  Span.join span11_clear_0 span11_clear_1 rfl rfl

end AsIf.Sech
