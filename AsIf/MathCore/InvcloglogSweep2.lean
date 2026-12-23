import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 2. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span1_clear_0 : span1.part (cloglogAt span1.n span1.n 8) 0 228 = true := by decide +kernel
theorem span1_clear_1 : span1.part (cloglogAt span1.n span1.n 8) 228 228 = true := by decide +kernel
theorem span1_clear_2 : span1.part (cloglogAt span1.n span1.n 8) 456 228 = true := by decide +kernel
theorem span1_clear_3 : span1.part (cloglogAt span1.n span1.n 8) 684 228 = true := by decide +kernel
theorem span1_clear_4 : span1.part (cloglogAt span1.n span1.n 8) 912 228 = true := by decide +kernel
theorem span1_clear_5 : span1.part (cloglogAt span1.n span1.n 8) 1140 228 = true := by decide +kernel
theorem span1_clear_6 : span1.part (cloglogAt span1.n span1.n 8) 1368 228 = true := by decide +kernel
theorem span1_clear_7 : span1.part (cloglogAt span1.n span1.n 8) 1596 228 = true := by decide +kernel
theorem span1_clear_8 : span1.part (cloglogAt span1.n span1.n 8) 1824 225 = true := by decide +kernel
theorem span1_clear_01 : span1.part (cloglogAt span1.n span1.n 8) 0 456 = true :=
  Span.join span1_clear_0 span1_clear_1 rfl rfl
theorem span1_clear_02 : span1.part (cloglogAt span1.n span1.n 8) 0 684 = true :=
  Span.join span1_clear_01 span1_clear_2 rfl rfl
theorem span1_clear_03 : span1.part (cloglogAt span1.n span1.n 8) 0 912 = true :=
  Span.join span1_clear_02 span1_clear_3 rfl rfl
theorem span1_clear_04 : span1.part (cloglogAt span1.n span1.n 8) 0 1140 = true :=
  Span.join span1_clear_03 span1_clear_4 rfl rfl
theorem span1_clear_05 : span1.part (cloglogAt span1.n span1.n 8) 0 1368 = true :=
  Span.join span1_clear_04 span1_clear_5 rfl rfl
theorem span1_clear_06 : span1.part (cloglogAt span1.n span1.n 8) 0 1596 = true :=
  Span.join span1_clear_05 span1_clear_6 rfl rfl
theorem span1_clear_07 : span1.part (cloglogAt span1.n span1.n 8) 0 1824 = true :=
  Span.join span1_clear_06 span1_clear_7 rfl rfl
theorem span1_clear : span1.part (cloglogAt span1.n span1.n 8) 0 span1.count = true :=
  Span.join span1_clear_07 span1_clear_8 rfl rfl

end AsIf.Invcloglog
