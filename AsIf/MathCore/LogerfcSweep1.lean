import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 1. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part (tinyAt false kappa 63 span0.n) 0 2 = true := by decide +kernel
theorem span0_clear_1 : span0.part (tinyAt false kappa 63 span0.n) 2 2 = true := by decide +kernel
theorem span0_clear : span0.part (tinyAt false kappa 63 span0.n) 0 span0.count = true :=
  Span.join span0_clear_0 span0_clear_1 rfl rfl
theorem span1_clear_0 : span1.part (tinyAt false kappa 62 span1.n) 0 2 = true := by decide +kernel
theorem span1_clear_1 : span1.part (tinyAt false kappa 62 span1.n) 2 2 = true := by decide +kernel
theorem span1_clear : span1.part (tinyAt false kappa 62 span1.n) 0 span1.count = true :=
  Span.join span1_clear_0 span1_clear_1 rfl rfl
theorem span2_clear_0 : span2.part (tinyAt false kappa 61 span2.n) 0 2 = true := by decide +kernel
theorem span2_clear_1 : span2.part (tinyAt false kappa 61 span2.n) 2 2 = true := by decide +kernel
theorem span2_clear : span2.part (tinyAt false kappa 61 span2.n) 0 span2.count = true :=
  Span.join span2_clear_0 span2_clear_1 rfl rfl
theorem span3_clear_0 : span3.part (tinyAt false kappa 60 span3.n) 0 2 = true := by decide +kernel
theorem span3_clear_1 : span3.part (tinyAt false kappa 60 span3.n) 2 2 = true := by decide +kernel
theorem span3_clear : span3.part (tinyAt false kappa 60 span3.n) 0 span3.count = true :=
  Span.join span3_clear_0 span3_clear_1 rfl rfl
theorem span4_clear_0 : span4.part (tinyAt false kappa 59 span4.n) 0 2 = true := by decide +kernel
theorem span4_clear_1 : span4.part (tinyAt false kappa 59 span4.n) 2 2 = true := by decide +kernel
theorem span4_clear : span4.part (tinyAt false kappa 59 span4.n) 0 span4.count = true :=
  Span.join span4_clear_0 span4_clear_1 rfl rfl
theorem span5_clear_0 : span5.part (tinyAt false kappa 58 span5.n) 0 2 = true := by decide +kernel
theorem span5_clear_1 : span5.part (tinyAt false kappa 58 span5.n) 2 2 = true := by decide +kernel
theorem span5_clear : span5.part (tinyAt false kappa 58 span5.n) 0 span5.count = true :=
  Span.join span5_clear_0 span5_clear_1 rfl rfl
theorem span6_clear_0 : span6.part (tinyAt false kappa 57 span6.n) 0 2 = true := by decide +kernel
theorem span6_clear_1 : span6.part (tinyAt false kappa 57 span6.n) 2 2 = true := by decide +kernel
theorem span6_clear : span6.part (tinyAt false kappa 57 span6.n) 0 span6.count = true :=
  Span.join span6_clear_0 span6_clear_1 rfl rfl
theorem span7_clear_0 : span7.part (tinyAt false kappa 56 span7.n) 0 2 = true := by decide +kernel
theorem span7_clear_1 : span7.part (tinyAt false kappa 56 span7.n) 2 2 = true := by decide +kernel
theorem span7_clear : span7.part (tinyAt false kappa 56 span7.n) 0 span7.count = true :=
  Span.join span7_clear_0 span7_clear_1 rfl rfl
theorem span8_clear_0 : span8.part (tinyAt false kappa 55 span8.n) 0 2 = true := by decide +kernel
theorem span8_clear_1 : span8.part (tinyAt false kappa 55 span8.n) 2 2 = true := by decide +kernel
theorem span8_clear : span8.part (tinyAt false kappa 55 span8.n) 0 span8.count = true :=
  Span.join span8_clear_0 span8_clear_1 rfl rfl
theorem span9_clear_0 : span9.part (tinyAt false kappa 54 span9.n) 0 2 = true := by decide +kernel
theorem span9_clear_1 : span9.part (tinyAt false kappa 54 span9.n) 2 2 = true := by decide +kernel
theorem span9_clear : span9.part (tinyAt false kappa 54 span9.n) 0 span9.count = true :=
  Span.join span9_clear_0 span9_clear_1 rfl rfl
theorem span10_clear_0 : span10.part (tinyAt false kappa 53 span10.n) 0 2 = true := by decide +kernel
theorem span10_clear_1 : span10.part (tinyAt false kappa 53 span10.n) 2 2 = true := by decide +kernel
theorem span10_clear : span10.part (tinyAt false kappa 53 span10.n) 0 span10.count = true :=
  Span.join span10_clear_0 span10_clear_1 rfl rfl

end AsIf.Logerfc
