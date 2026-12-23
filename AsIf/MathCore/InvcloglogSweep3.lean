import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 3. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span2_clear_0 : span2.part (cloglogAt span2.n span2.n 8) 0 228 = true := by decide +kernel
theorem span2_clear_1 : span2.part (cloglogAt span2.n span2.n 8) 228 228 = true := by decide +kernel
theorem span2_clear_2 : span2.part (cloglogAt span2.n span2.n 8) 456 228 = true := by decide +kernel
theorem span2_clear_3 : span2.part (cloglogAt span2.n span2.n 8) 684 228 = true := by decide +kernel
theorem span2_clear_4 : span2.part (cloglogAt span2.n span2.n 8) 912 228 = true := by decide +kernel
theorem span2_clear_5 : span2.part (cloglogAt span2.n span2.n 8) 1140 228 = true := by decide +kernel
theorem span2_clear_6 : span2.part (cloglogAt span2.n span2.n 8) 1368 228 = true := by decide +kernel
theorem span2_clear_7 : span2.part (cloglogAt span2.n span2.n 8) 1596 228 = true := by decide +kernel
theorem span2_clear_8 : span2.part (cloglogAt span2.n span2.n 8) 1824 225 = true := by decide +kernel
theorem span2_clear_01 : span2.part (cloglogAt span2.n span2.n 8) 0 456 = true :=
  Span.join span2_clear_0 span2_clear_1 rfl rfl
theorem span2_clear_02 : span2.part (cloglogAt span2.n span2.n 8) 0 684 = true :=
  Span.join span2_clear_01 span2_clear_2 rfl rfl
theorem span2_clear_03 : span2.part (cloglogAt span2.n span2.n 8) 0 912 = true :=
  Span.join span2_clear_02 span2_clear_3 rfl rfl
theorem span2_clear_04 : span2.part (cloglogAt span2.n span2.n 8) 0 1140 = true :=
  Span.join span2_clear_03 span2_clear_4 rfl rfl
theorem span2_clear_05 : span2.part (cloglogAt span2.n span2.n 8) 0 1368 = true :=
  Span.join span2_clear_04 span2_clear_5 rfl rfl
theorem span2_clear_06 : span2.part (cloglogAt span2.n span2.n 8) 0 1596 = true :=
  Span.join span2_clear_05 span2_clear_6 rfl rfl
theorem span2_clear_07 : span2.part (cloglogAt span2.n span2.n 8) 0 1824 = true :=
  Span.join span2_clear_06 span2_clear_7 rfl rfl
theorem span2_clear : span2.part (cloglogAt span2.n span2.n 8) 0 span2.count = true :=
  Span.join span2_clear_07 span2_clear_8 rfl rfl
theorem span3_clear : span3.part (cloglogAt span3.n span3.n 8) 0 span3.count = true := by decide +kernel
theorem span4_clear : span4.part (cloglogAt span4.n span4.n 8) 0 span4.count = true := by decide +kernel

end AsIf.Invcloglog
