import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 3. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span26_clear_0 : span26.part (tinyAt false kappa 41 span26.n) 0 2 = true := by decide +kernel
theorem span26_clear_1 : span26.part (tinyAt false kappa 41 span26.n) 2 1 = true := by decide +kernel
theorem span26_clear : span26.part (tinyAt false kappa 41 span26.n) 0 span26.count = true :=
  Span.join span26_clear_0 span26_clear_1 rfl rfl
theorem span27_clear : span27.part (tinyAt false kappa 41 span27.n) 0 span27.count = true := by decide +kernel
theorem span28_clear : span28.part (tinyAt false kappa 41 span28.n) 0 span28.count = true := by decide +kernel
theorem span29_clear_0 : span29.part (tinyAt false kappa 40 span29.n) 0 2 = true := by decide +kernel
theorem span29_clear_1 : span29.part (tinyAt false kappa 40 span29.n) 2 1 = true := by decide +kernel
theorem span29_clear : span29.part (tinyAt false kappa 40 span29.n) 0 span29.count = true :=
  Span.join span29_clear_0 span29_clear_1 rfl rfl
theorem span30_clear : span30.part (tinyAt false kappa 40 span30.n) 0 span30.count = true := by decide +kernel
theorem span31_clear : span31.part (tinyAt false kappa 40 span31.n) 0 span31.count = true := by decide +kernel
theorem span32_clear : span32.part (tinyAt false kappa 40 span32.n) 0 span32.count = true := by decide +kernel
theorem span33_clear : span33.part (tinyAt false kappa 40 span33.n) 0 span33.count = true := by decide +kernel
theorem span34_clear_0 : span34.part (tinyAt false kappa 39 span34.n) 0 2 = true := by decide +kernel
theorem span34_clear_1 : span34.part (tinyAt false kappa 39 span34.n) 2 1 = true := by decide +kernel
theorem span34_clear : span34.part (tinyAt false kappa 39 span34.n) 0 span34.count = true :=
  Span.join span34_clear_0 span34_clear_1 rfl rfl
theorem span35_clear : span35.part (tinyAt false kappa 39 span35.n) 0 span35.count = true := by decide +kernel
theorem span36_clear : span36.part (tinyAt false kappa 39 span36.n) 0 span36.count = true := by decide +kernel
theorem span37_clear_0 : span37.part (tinyAt false kappa 38 span37.n) 0 2 = true := by decide +kernel
theorem span37_clear_1 : span37.part (tinyAt false kappa 38 span37.n) 2 2 = true := by decide +kernel
theorem span37_clear : span37.part (tinyAt false kappa 38 span37.n) 0 span37.count = true :=
  Span.join span37_clear_0 span37_clear_1 rfl rfl
theorem span38_clear_0 : span38.part (tinyAt false kappa 37 span38.n) 0 2 = true := by decide +kernel
theorem span38_clear_1 : span38.part (tinyAt false kappa 37 span38.n) 2 1 = true := by decide +kernel
theorem span38_clear : span38.part (tinyAt false kappa 37 span38.n) 0 span38.count = true :=
  Span.join span38_clear_0 span38_clear_1 rfl rfl
theorem span39_clear : span39.part (tinyAt false kappa 37 span39.n) 0 span39.count = true := by decide +kernel
theorem span40_clear : span40.part (tinyAt false kappa 37 span40.n) 0 span40.count = true := by decide +kernel
theorem span41_clear_0 : span41.part (tinyAt false kappa 36 span41.n) 0 2 = true := by decide +kernel
theorem span41_clear_1 : span41.part (tinyAt false kappa 36 span41.n) 2 1 = true := by decide +kernel
theorem span41_clear : span41.part (tinyAt false kappa 36 span41.n) 0 span41.count = true :=
  Span.join span41_clear_0 span41_clear_1 rfl rfl
theorem span42_clear : span42.part (tinyAt false kappa 36 span42.n) 0 span42.count = true := by decide +kernel
theorem span43_clear : span43.part (tinyAt false kappa 36 span43.n) 0 span43.count = true := by decide +kernel
theorem span44_clear : span44.part (tinyAt false kappa 36 span44.n) 0 span44.count = true := by decide +kernel
theorem span45_clear_0 : span45.part (tinyAt false kappa 35 span45.n) 0 2 = true := by decide +kernel
theorem span45_clear_1 : span45.part (tinyAt false kappa 35 span45.n) 2 1 = true := by decide +kernel
theorem span45_clear : span45.part (tinyAt false kappa 35 span45.n) 0 span45.count = true :=
  Span.join span45_clear_0 span45_clear_1 rfl rfl
theorem span46_clear : span46.part (tinyAt false kappa 35 span46.n) 0 span46.count = true := by decide +kernel
theorem span47_clear : span47.part (tinyAt false kappa 35 span47.n) 0 span47.count = true := by decide +kernel
theorem span48_clear : span48.part (tinyAt false kappa 35 span48.n) 0 span48.count = true := by decide +kernel
theorem span49_clear_0 : span49.part (tinyAt false kappa 34 span49.n) 0 2 = true := by decide +kernel
theorem span49_clear_1 : span49.part (tinyAt false kappa 34 span49.n) 2 2 = true := by decide +kernel
theorem span49_clear : span49.part (tinyAt false kappa 34 span49.n) 0 span49.count = true :=
  Span.join span49_clear_0 span49_clear_1 rfl rfl
theorem span50_clear_0 : span50.part (tinyAt false kappa 33 span50.n) 0 2 = true := by decide +kernel
theorem span50_clear_1 : span50.part (tinyAt false kappa 33 span50.n) 2 2 = true := by decide +kernel
theorem span50_clear : span50.part (tinyAt false kappa 33 span50.n) 0 span50.count = true :=
  Span.join span50_clear_0 span50_clear_1 rfl rfl
theorem span51_clear_0 : span51.part (tinyAt false kappa 32 span51.n) 0 2 = true := by decide +kernel
theorem span51_clear_1 : span51.part (tinyAt false kappa 32 span51.n) 2 2 = true := by decide +kernel
theorem span51_clear : span51.part (tinyAt false kappa 32 span51.n) 0 span51.count = true :=
  Span.join span51_clear_0 span51_clear_1 rfl rfl
theorem span52_clear_0 : span52.part (tinyAt false kappa 31 span52.n) 0 2 = true := by decide +kernel
theorem span52_clear_1 : span52.part (tinyAt false kappa 31 span52.n) 2 2 = true := by decide +kernel
theorem span52_clear : span52.part (tinyAt false kappa 31 span52.n) 0 span52.count = true :=
  Span.join span52_clear_0 span52_clear_1 rfl rfl

end AsIf.Logerfc
