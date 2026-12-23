import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 6. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span34_clear_0 : span34.part (siluAt true span34.n span34.n) 0 9 = true := by decide +kernel
theorem span34_clear_1 : span34.part (siluAt true span34.n span34.n) 9 8 = true := by decide +kernel
theorem span34_clear : span34.part (siluAt true span34.n span34.n) 0 span34.count = true :=
  Span.join span34_clear_0 span34_clear_1 rfl rfl
theorem span35_clear_0 : span35.part (siluAt true span35.n span35.n) 0 9 = true := by decide +kernel
theorem span35_clear_1 : span35.part (siluAt true span35.n span35.n) 9 8 = true := by decide +kernel
theorem span35_clear : span35.part (siluAt true span35.n span35.n) 0 span35.count = true :=
  Span.join span35_clear_0 span35_clear_1 rfl rfl
theorem span36_clear_0 : span36.part (siluAt true span36.n span36.n) 0 9 = true := by decide +kernel
theorem span36_clear_1 : span36.part (siluAt true span36.n span36.n) 9 8 = true := by decide +kernel
theorem span36_clear : span36.part (siluAt true span36.n span36.n) 0 span36.count = true :=
  Span.join span36_clear_0 span36_clear_1 rfl rfl
theorem span37_clear_0 : span37.part (siluAt true span37.n span37.n) 0 9 = true := by decide +kernel
theorem span37_clear_1 : span37.part (siluAt true span37.n span37.n) 9 8 = true := by decide +kernel
theorem span37_clear : span37.part (siluAt true span37.n span37.n) 0 span37.count = true :=
  Span.join span37_clear_0 span37_clear_1 rfl rfl
theorem span38_clear_0 : span38.part (siluAt true span38.n span38.n) 0 9 = true := by decide +kernel
theorem span38_clear_1 : span38.part (siluAt true span38.n span38.n) 9 8 = true := by decide +kernel
theorem span38_clear : span38.part (siluAt true span38.n span38.n) 0 span38.count = true :=
  Span.join span38_clear_0 span38_clear_1 rfl rfl
theorem span39_clear_0 : span39.part (siluAt true span39.n span39.n) 0 9 = true := by decide +kernel
theorem span39_clear_1 : span39.part (siluAt true span39.n span39.n) 9 8 = true := by decide +kernel
theorem span39_clear : span39.part (siluAt true span39.n span39.n) 0 span39.count = true :=
  Span.join span39_clear_0 span39_clear_1 rfl rfl
theorem span40_clear_0 : span40.part (siluAt true span40.n span40.n) 0 9 = true := by decide +kernel
theorem span40_clear_1 : span40.part (siluAt true span40.n span40.n) 9 8 = true := by decide +kernel
theorem span40_clear : span40.part (siluAt true span40.n span40.n) 0 span40.count = true :=
  Span.join span40_clear_0 span40_clear_1 rfl rfl
theorem span41_clear_0 : span41.part (siluAt true span41.n span41.n) 0 9 = true := by decide +kernel
theorem span41_clear_1 : span41.part (siluAt true span41.n span41.n) 9 8 = true := by decide +kernel
theorem span41_clear : span41.part (siluAt true span41.n span41.n) 0 span41.count = true :=
  Span.join span41_clear_0 span41_clear_1 rfl rfl
theorem span42_clear_0 : span42.part (siluAt true span42.n span42.n) 0 9 = true := by decide +kernel
theorem span42_clear_1 : span42.part (siluAt true span42.n span42.n) 9 8 = true := by decide +kernel
theorem span42_clear : span42.part (siluAt true span42.n span42.n) 0 span42.count = true :=
  Span.join span42_clear_0 span42_clear_1 rfl rfl
theorem span43_clear_0 : span43.part (siluAt true span43.n span43.n) 0 9 = true := by decide +kernel
theorem span43_clear_1 : span43.part (siluAt true span43.n span43.n) 9 8 = true := by decide +kernel
theorem span43_clear : span43.part (siluAt true span43.n span43.n) 0 span43.count = true :=
  Span.join span43_clear_0 span43_clear_1 rfl rfl

end AsIf.Silu
