import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 4. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span19_clear : span19.part (exprelAt span19.n span19.n) 0 span19.count = true := by decide +kernel
theorem span20_clear : span20.part (exprelAt span20.n span20.n) 0 span20.count = true := by decide +kernel
theorem span21_clear : span21.part (exprelAt span21.n span21.n) 0 span21.count = true := by decide +kernel
theorem span22_clear : span22.part (exprelAt span22.n span22.n) 0 span22.count = true := by decide +kernel
theorem span23_clear : span23.part (exprelAt span23.n span23.n) 0 span23.count = true := by decide +kernel
theorem span24_clear : span24.part (exprelAt span24.n span24.n) 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part (exprelAt span25.n span25.n) 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part (exprelAt span26.n span26.n) 0 span26.count = true := by decide +kernel
theorem span27_clear : span27.part (exprelAt span27.n span27.n) 0 span27.count = true := by decide +kernel
theorem span28_clear : span28.part (exprelAt span28.n span28.n) 0 span28.count = true := by decide +kernel
theorem span29_clear : span29.part (exprelAt span29.n span29.n) 0 span29.count = true := by decide +kernel
theorem span30_clear : span30.part (exprelAt span30.n span30.n) 0 span30.count = true := by decide +kernel
theorem span31_clear : span31.part (exprelAt span31.n span31.n) 0 span31.count = true := by decide +kernel
theorem span32_clear : span32.part (exprelAt span32.n span32.n) 0 span32.count = true := by decide +kernel
theorem span33_clear : span33.part (exprelAt span33.n span33.n) 0 span33.count = true := by decide +kernel
theorem span34_clear : span34.part (exprelAt span34.n span34.n) 0 span34.count = true := by decide +kernel
theorem span35_clear : span35.part (exprelAt span35.n span35.n) 0 span35.count = true := by decide +kernel
theorem span36_clear : span36.part (exprelAt span36.n span36.n) 0 span36.count = true := by decide +kernel
theorem span37_clear : span37.part (exprelAt span37.n span37.n) 0 span37.count = true := by decide +kernel
theorem span38_clear : span38.part (exprelAt span38.n span38.n) 0 span38.count = true := by decide +kernel
theorem span39_clear : span39.part (exprelAt span39.n span39.n) 0 span39.count = true := by decide +kernel
theorem span40_clear : span40.part (exprelAt span40.n span40.n) 0 span40.count = true := by decide +kernel
theorem span41_clear_0 : span41.part (exprelAt span41.n span41.n) 0 9 = true := by decide +kernel
theorem span41_clear_1 : span41.part (exprelAt span41.n span41.n) 9 8 = true := by decide +kernel
theorem span41_clear : span41.part (exprelAt span41.n span41.n) 0 span41.count = true :=
  Span.join span41_clear_0 span41_clear_1 rfl rfl
theorem span42_clear_0 : span42.part (exprelAt span42.n span42.n) 0 9 = true := by decide +kernel
theorem span42_clear_1 : span42.part (exprelAt span42.n span42.n) 9 8 = true := by decide +kernel
theorem span42_clear : span42.part (exprelAt span42.n span42.n) 0 span42.count = true :=
  Span.join span42_clear_0 span42_clear_1 rfl rfl

end AsIf.Exprel
