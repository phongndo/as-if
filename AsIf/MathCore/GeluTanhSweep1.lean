import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 1. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part (geluAt true span0.n span0.n) 0 205 = true := by decide +kernel
theorem span0_clear_1 : span0.part (geluAt true span0.n span0.n) 205 205 = true := by decide +kernel
theorem span0_clear_2 : span0.part (geluAt true span0.n span0.n) 410 205 = true := by decide +kernel
theorem span0_clear_3 : span0.part (geluAt true span0.n span0.n) 615 205 = true := by decide +kernel
theorem span0_clear_4 : span0.part (geluAt true span0.n span0.n) 820 205 = true := by decide +kernel
theorem span0_clear_01 : span0.part (geluAt true span0.n span0.n) 0 410 = true :=
  Span.join span0_clear_0 span0_clear_1 rfl rfl
theorem span0_clear_02 : span0.part (geluAt true span0.n span0.n) 0 615 = true :=
  Span.join span0_clear_01 span0_clear_2 rfl rfl
theorem span0_clear_03 : span0.part (geluAt true span0.n span0.n) 0 820 = true :=
  Span.join span0_clear_02 span0_clear_3 rfl rfl
theorem span0_clear : span0.part (geluAt true span0.n span0.n) 0 span0.count = true :=
  Span.join span0_clear_03 span0_clear_4 rfl rfl
theorem span1_clear_0 : span1.part (geluAt true span1.n span1.n) 0 253 = true := by decide +kernel
theorem span1_clear_1 : span1.part (geluAt true span1.n span1.n) 253 253 = true := by decide +kernel
theorem span1_clear_2 : span1.part (geluAt true span1.n span1.n) 506 253 = true := by decide +kernel
theorem span1_clear_3 : span1.part (geluAt true span1.n span1.n) 759 253 = true := by decide +kernel
theorem span1_clear_01 : span1.part (geluAt true span1.n span1.n) 0 506 = true :=
  Span.join span1_clear_0 span1_clear_1 rfl rfl
theorem span1_clear_02 : span1.part (geluAt true span1.n span1.n) 0 759 = true :=
  Span.join span1_clear_01 span1_clear_2 rfl rfl
theorem span1_clear : span1.part (geluAt true span1.n span1.n) 0 span1.count = true :=
  Span.join span1_clear_02 span1_clear_3 rfl rfl
theorem span2_clear : span2.part (geluAt true span2.n span2.n) 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part (geluAt true span3.n span3.n) 0 span3.count = true := by decide +kernel
theorem span4_clear : span4.part (geluAt true span4.n span4.n) 0 span4.count = true := by decide +kernel
theorem span5_clear : span5.part (geluAt true span5.n span5.n) 0 span5.count = true := by decide +kernel
theorem span6_clear : span6.part (geluAt true span6.n span6.n) 0 span6.count = true := by decide +kernel
theorem span7_clear : span7.part (geluAt true span7.n span7.n) 0 span7.count = true := by decide +kernel
theorem span8_clear : span8.part (geluAt true span8.n span8.n) 0 span8.count = true := by decide +kernel
theorem span9_clear : span9.part (geluAt true span9.n span9.n) 0 span9.count = true := by decide +kernel
theorem span10_clear : span10.part (geluAt true span10.n span10.n) 0 span10.count = true := by decide +kernel
theorem span11_clear : span11.part (geluAt true span11.n span11.n) 0 span11.count = true := by decide +kernel
theorem span12_clear : span12.part (geluAt true span12.n span12.n) 0 span12.count = true := by decide +kernel
theorem span13_clear : span13.part (geluAt true span13.n span13.n) 0 span13.count = true := by decide +kernel
theorem span14_clear_0 : span14.part (geluAt true span14.n span14.n) 0 133 = true := by decide +kernel
theorem span14_clear_1 : span14.part (geluAt true span14.n span14.n) 133 132 = true := by decide +kernel
theorem span14_clear : span14.part (geluAt true span14.n span14.n) 0 span14.count = true :=
  Span.join span14_clear_0 span14_clear_1 rfl rfl
theorem span15_clear : span15.part (geluAt true span15.n span15.n) 0 span15.count = true := by decide +kernel
theorem span16_clear : span16.part (geluAt true span16.n span16.n) 0 span16.count = true := by decide +kernel
theorem span17_clear : span17.part (geluAt true span17.n span17.n) 0 span17.count = true := by decide +kernel

end AsIf.GeluTanh
