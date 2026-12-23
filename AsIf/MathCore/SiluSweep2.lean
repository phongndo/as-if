import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 2. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span1_clear_0 : span1.part (siluAt true span1.n span1.n) 0 229 = true := by decide +kernel
theorem span1_clear_1 : span1.part (siluAt true span1.n span1.n) 229 229 = true := by decide +kernel
theorem span1_clear_2 : span1.part (siluAt true span1.n span1.n) 458 229 = true := by decide +kernel
theorem span1_clear_3 : span1.part (siluAt true span1.n span1.n) 687 229 = true := by decide +kernel
theorem span1_clear_4 : span1.part (siluAt true span1.n span1.n) 916 229 = true := by decide +kernel
theorem span1_clear_5 : span1.part (siluAt true span1.n span1.n) 1145 226 = true := by decide +kernel
theorem span1_clear_01 : span1.part (siluAt true span1.n span1.n) 0 458 = true :=
  Span.join span1_clear_0 span1_clear_1 rfl rfl
theorem span1_clear_02 : span1.part (siluAt true span1.n span1.n) 0 687 = true :=
  Span.join span1_clear_01 span1_clear_2 rfl rfl
theorem span1_clear_03 : span1.part (siluAt true span1.n span1.n) 0 916 = true :=
  Span.join span1_clear_02 span1_clear_3 rfl rfl
theorem span1_clear_04 : span1.part (siluAt true span1.n span1.n) 0 1145 = true :=
  Span.join span1_clear_03 span1_clear_4 rfl rfl
theorem span1_clear : span1.part (siluAt true span1.n span1.n) 0 span1.count = true :=
  Span.join span1_clear_04 span1_clear_5 rfl rfl
theorem span2_clear : span2.part (siluAt true span2.n span2.n) 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part (siluAt true span3.n span3.n) 0 span3.count = true := by decide +kernel
theorem span4_clear : span4.part (siluAt true span4.n span4.n) 0 span4.count = true := by decide +kernel
theorem span5_clear_0 : span5.part (siluAt true span5.n span5.n) 0 226 = true := by decide +kernel
theorem span5_clear_1 : span5.part (siluAt true span5.n span5.n) 226 226 = true := by decide +kernel
theorem span5_clear_2 : span5.part (siluAt true span5.n span5.n) 452 225 = true := by decide +kernel
theorem span5_clear_01 : span5.part (siluAt true span5.n span5.n) 0 452 = true :=
  Span.join span5_clear_0 span5_clear_1 rfl rfl
theorem span5_clear : span5.part (siluAt true span5.n span5.n) 0 span5.count = true :=
  Span.join span5_clear_01 span5_clear_2 rfl rfl
theorem span6_clear : span6.part (siluAt true span6.n span6.n) 0 span6.count = true := by decide +kernel
theorem span7_clear : span7.part (siluAt true span7.n span7.n) 0 span7.count = true := by decide +kernel
theorem span8_clear : span8.part (siluAt true span8.n span8.n) 0 span8.count = true := by decide +kernel
theorem span9_clear : span9.part (siluAt true span9.n span9.n) 0 span9.count = true := by decide +kernel

end AsIf.Silu
