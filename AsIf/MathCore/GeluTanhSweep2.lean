import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 2. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span18_clear_0 : span18.part (geluAt true span18.n span18.n) 0 241 = true := by decide +kernel
theorem span18_clear_1 : span18.part (geluAt true span18.n span18.n) 241 241 = true := by decide +kernel
theorem span18_clear : span18.part (geluAt true span18.n span18.n) 0 span18.count = true :=
  Span.join span18_clear_0 span18_clear_1 rfl rfl
theorem span19_clear : span19.part (geluAt true span19.n span19.n) 0 span19.count = true := by decide +kernel
theorem span20_clear : span20.part (geluAt true span20.n span20.n) 0 span20.count = true := by decide +kernel
theorem span21_clear : span21.part (geluAt true span21.n span21.n) 0 span21.count = true := by decide +kernel
theorem span22_clear : span22.part (geluAt true span22.n span22.n) 0 span22.count = true := by decide +kernel
theorem span23_clear : span23.part (geluAt true span23.n span23.n) 0 span23.count = true := by decide +kernel
theorem span24_clear : span24.part (geluAt true span24.n span24.n) 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part (geluAt true span25.n span25.n) 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part (geluAt true span26.n span26.n) 0 span26.count = true := by decide +kernel
theorem span27_clear : span27.part (geluAt true span27.n span27.n) 0 span27.count = true := by decide +kernel
theorem span28_clear : span28.part (geluAt true span28.n span28.n) 0 span28.count = true := by decide +kernel
theorem span29_clear : span29.part (geluAt true span29.n span29.n) 0 span29.count = true := by decide +kernel
theorem span30_clear : span30.part (geluAt true span30.n span30.n) 0 span30.count = true := by decide +kernel
theorem span31_clear : span31.part (geluAt true span31.n span31.n) 0 span31.count = true := by decide +kernel
theorem span32_clear : span32.part (geluAt true span32.n span32.n) 0 span32.count = true := by decide +kernel
theorem span33_clear : span33.part (geluAt true span33.n span33.n) 0 span33.count = true := by decide +kernel
theorem span34_clear : span34.part (geluAt true span34.n span34.n) 0 span34.count = true := by decide +kernel
theorem span35_clear : span35.part (geluAt true span35.n span35.n) 0 span35.count = true := by decide +kernel
theorem span36_clear_0 : span36.part (geluAt true span36.n span36.n) 0 243 = true := by decide +kernel
theorem span36_clear_1 : span36.part (geluAt true span36.n span36.n) 243 243 = true := by decide +kernel
theorem span36_clear_2 : span36.part (geluAt true span36.n span36.n) 486 243 = true := by decide +kernel
theorem span36_clear_01 : span36.part (geluAt true span36.n span36.n) 0 486 = true :=
  Span.join span36_clear_0 span36_clear_1 rfl rfl
theorem span36_clear : span36.part (geluAt true span36.n span36.n) 0 span36.count = true :=
  Span.join span36_clear_01 span36_clear_2 rfl rfl
theorem span37_clear : span37.part (geluAt true span37.n span37.n) 0 span37.count = true := by decide +kernel
theorem span38_clear : span38.part (geluAt true span38.n span38.n) 0 span38.count = true := by decide +kernel
theorem span39_clear : span39.part (geluAt true span39.n span39.n) 0 span39.count = true := by decide +kernel
theorem span40_clear : span40.part (geluAt true span40.n span40.n) 0 span40.count = true := by decide +kernel
theorem span41_clear : span41.part (geluAt true span41.n span41.n) 0 span41.count = true := by decide +kernel

end AsIf.GeluTanh
