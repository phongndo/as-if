import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 8. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span38_clear : span38.part (mishAt true span38.n span38.n) 0 span38.count = true := by decide +kernel
theorem span39_clear : span39.part (mishAt true span39.n span39.n) 0 span39.count = true := by decide +kernel
theorem span40_clear : span40.part (mishAt true span40.n span40.n) 0 span40.count = true := by decide +kernel
theorem span41_clear_0 : span41.part (mishAt true span41.n span41.n) 0 6 = true := by decide +kernel
theorem span41_clear_1 : span41.part (mishAt true span41.n span41.n) 6 5 = true := by decide +kernel
theorem span41_clear : span41.part (mishAt true span41.n span41.n) 0 span41.count = true :=
  Span.join span41_clear_0 span41_clear_1 rfl rfl
theorem span42_clear : span42.part (mishAt true span42.n span42.n) 0 span42.count = true := by decide +kernel
theorem span43_clear : span43.part (mishAt true span43.n span43.n) 0 span43.count = true := by decide +kernel
theorem span44_clear : span44.part (mishAt true span44.n span44.n) 0 span44.count = true := by decide +kernel
theorem span45_clear_0 : span45.part (mishAt true span45.n span45.n) 0 6 = true := by decide +kernel
theorem span45_clear_1 : span45.part (mishAt true span45.n span45.n) 6 5 = true := by decide +kernel
theorem span45_clear : span45.part (mishAt true span45.n span45.n) 0 span45.count = true :=
  Span.join span45_clear_0 span45_clear_1 rfl rfl
theorem span46_clear : span46.part (mishAt true span46.n span46.n) 0 span46.count = true := by decide +kernel
theorem span47_clear : span47.part (mishAt true span47.n span47.n) 0 span47.count = true := by decide +kernel
theorem span48_clear : span48.part (mishAt true span48.n span48.n) 0 span48.count = true := by decide +kernel
theorem span49_clear : span49.part (mishAt true span49.n span49.n) 0 span49.count = true := by decide +kernel
theorem span50_clear : span50.part (mishAt true span50.n span50.n) 0 span50.count = true := by decide +kernel
theorem span51_clear : span51.part (mishAt true span51.n span51.n) 0 span51.count = true := by decide +kernel
theorem span52_clear : span52.part (mishAt true span52.n span52.n) 0 span52.count = true := by decide +kernel
theorem span53_clear : span53.part (mishAt true span53.n span53.n) 0 span53.count = true := by decide +kernel

end AsIf.Mish
