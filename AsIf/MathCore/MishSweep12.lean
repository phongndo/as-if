import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 12. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span102_clear_0 : span102.part (mishAt true span102.n span102.n) 0 6 = true := by decide +kernel
theorem span102_clear_1 : span102.part (mishAt true span102.n span102.n) 6 5 = true := by decide +kernel
theorem span102_clear : span102.part (mishAt true span102.n span102.n) 0 span102.count = true :=
  Span.join span102_clear_0 span102_clear_1 rfl rfl
theorem span103_clear_0 : span103.part (mishAt true span103.n span103.n) 0 9 = true := by decide +kernel
theorem span103_clear_1 : span103.part (mishAt true span103.n span103.n) 9 8 = true := by decide +kernel
theorem span103_clear : span103.part (mishAt true span103.n span103.n) 0 span103.count = true :=
  Span.join span103_clear_0 span103_clear_1 rfl rfl
theorem span104_clear_0 : span104.part (mishAt true span104.n span104.n) 0 9 = true := by decide +kernel
theorem span104_clear_1 : span104.part (mishAt true span104.n span104.n) 9 8 = true := by decide +kernel
theorem span104_clear : span104.part (mishAt true span104.n span104.n) 0 span104.count = true :=
  Span.join span104_clear_0 span104_clear_1 rfl rfl
theorem span105_clear_0 : span105.part (mishAt true span105.n span105.n) 0 9 = true := by decide +kernel
theorem span105_clear_1 : span105.part (mishAt true span105.n span105.n) 9 8 = true := by decide +kernel
theorem span105_clear : span105.part (mishAt true span105.n span105.n) 0 span105.count = true :=
  Span.join span105_clear_0 span105_clear_1 rfl rfl
theorem span106_clear_0 : span106.part (mishAt true span106.n span106.n) 0 9 = true := by decide +kernel
theorem span106_clear_1 : span106.part (mishAt true span106.n span106.n) 9 8 = true := by decide +kernel
theorem span106_clear : span106.part (mishAt true span106.n span106.n) 0 span106.count = true :=
  Span.join span106_clear_0 span106_clear_1 rfl rfl
theorem span107_clear_0 : span107.part (mishAt true span107.n span107.n) 0 9 = true := by decide +kernel
theorem span107_clear_1 : span107.part (mishAt true span107.n span107.n) 9 8 = true := by decide +kernel
theorem span107_clear : span107.part (mishAt true span107.n span107.n) 0 span107.count = true :=
  Span.join span107_clear_0 span107_clear_1 rfl rfl
theorem span108_clear_0 : span108.part (mishAt true span108.n span108.n) 0 9 = true := by decide +kernel
theorem span108_clear_1 : span108.part (mishAt true span108.n span108.n) 9 8 = true := by decide +kernel
theorem span108_clear : span108.part (mishAt true span108.n span108.n) 0 span108.count = true :=
  Span.join span108_clear_0 span108_clear_1 rfl rfl
theorem span109_clear_0 : span109.part (mishAt true span109.n span109.n) 0 9 = true := by decide +kernel
theorem span109_clear_1 : span109.part (mishAt true span109.n span109.n) 9 8 = true := by decide +kernel
theorem span109_clear : span109.part (mishAt true span109.n span109.n) 0 span109.count = true :=
  Span.join span109_clear_0 span109_clear_1 rfl rfl
theorem span110_clear_0 : span110.part (mishAt true span110.n span110.n) 0 9 = true := by decide +kernel
theorem span110_clear_1 : span110.part (mishAt true span110.n span110.n) 9 8 = true := by decide +kernel
theorem span110_clear : span110.part (mishAt true span110.n span110.n) 0 span110.count = true :=
  Span.join span110_clear_0 span110_clear_1 rfl rfl
theorem span111_clear_0 : span111.part (mishAt false span111.n span111.n) 0 160 = true := by decide +kernel
theorem span111_clear_1 : span111.part (mishAt false span111.n span111.n) 160 160 = true := by decide +kernel
theorem span111_clear : span111.part (mishAt false span111.n span111.n) 0 span111.count = true :=
  Span.join span111_clear_0 span111_clear_1 rfl rfl

end AsIf.Mish
