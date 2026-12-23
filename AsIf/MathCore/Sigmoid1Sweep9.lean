import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! Sweeps of `sigmoidf`, part 9. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span36_clear_0 : span36.part (sigmoidAt span36.n span36.n) 0 8 = true := by decide +kernel
theorem span36_clear_1 : span36.part (sigmoidAt span36.n span36.n) 8 8 = true := by decide +kernel
theorem span36_clear : span36.part (sigmoidAt span36.n span36.n) 0 span36.count = true :=
  Span.join span36_clear_0 span36_clear_1 rfl rfl
theorem span37_clear_0 : span37.part (sigmoidAt span37.n span37.n) 0 8 = true := by decide +kernel
theorem span37_clear_1 : span37.part (sigmoidAt span37.n span37.n) 8 8 = true := by decide +kernel
theorem span37_clear : span37.part (sigmoidAt span37.n span37.n) 0 span37.count = true :=
  Span.join span37_clear_0 span37_clear_1 rfl rfl
theorem span38_clear_0 : span38.part (sigmoidAt span38.n span38.n) 0 8 = true := by decide +kernel
theorem span38_clear_1 : span38.part (sigmoidAt span38.n span38.n) 8 8 = true := by decide +kernel
theorem span38_clear : span38.part (sigmoidAt span38.n span38.n) 0 span38.count = true :=
  Span.join span38_clear_0 span38_clear_1 rfl rfl
theorem span39_clear_0 : span39.part (sigmoidAt span39.n span39.n) 0 8 = true := by decide +kernel
theorem span39_clear_1 : span39.part (sigmoidAt span39.n span39.n) 8 8 = true := by decide +kernel
theorem span39_clear : span39.part (sigmoidAt span39.n span39.n) 0 span39.count = true :=
  Span.join span39_clear_0 span39_clear_1 rfl rfl
theorem span40_clear_0 : span40.part (sigmoidAt span40.n span40.n) 0 8 = true := by decide +kernel
theorem span40_clear_1 : span40.part (sigmoidAt span40.n span40.n) 8 8 = true := by decide +kernel
theorem span40_clear : span40.part (sigmoidAt span40.n span40.n) 0 span40.count = true :=
  Span.join span40_clear_0 span40_clear_1 rfl rfl

end AsIf.Sigmoid1
