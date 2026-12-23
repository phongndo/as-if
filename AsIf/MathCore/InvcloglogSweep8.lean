import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 8. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span38_clear_0 : span38.part (cloglogAt span38.n span38.n 8) 0 9 = true := by decide +kernel
theorem span38_clear_1 : span38.part (cloglogAt span38.n span38.n 8) 9 8 = true := by decide +kernel
theorem span38_clear : span38.part (cloglogAt span38.n span38.n 8) 0 span38.count = true :=
  Span.join span38_clear_0 span38_clear_1 rfl rfl
theorem span39_clear_0 : span39.part (cloglogAt span39.n span39.n 8) 0 9 = true := by decide +kernel
theorem span39_clear_1 : span39.part (cloglogAt span39.n span39.n 8) 9 8 = true := by decide +kernel
theorem span39_clear : span39.part (cloglogAt span39.n span39.n 8) 0 span39.count = true :=
  Span.join span39_clear_0 span39_clear_1 rfl rfl
theorem span40_clear_0 : span40.part (cloglogAt span40.n span40.n 8) 0 9 = true := by decide +kernel
theorem span40_clear_1 : span40.part (cloglogAt span40.n span40.n 8) 9 8 = true := by decide +kernel
theorem span40_clear : span40.part (cloglogAt span40.n span40.n 8) 0 span40.count = true :=
  Span.join span40_clear_0 span40_clear_1 rfl rfl
theorem span41_clear_0 : span41.part (cloglogAt span41.n span41.n 8) 0 9 = true := by decide +kernel
theorem span41_clear_1 : span41.part (cloglogAt span41.n span41.n 8) 9 8 = true := by decide +kernel
theorem span41_clear : span41.part (cloglogAt span41.n span41.n 8) 0 span41.count = true :=
  Span.join span41_clear_0 span41_clear_1 rfl rfl
theorem span42_clear_0 : span42.part (cloglogAt span42.n span42.n 8) 0 9 = true := by decide +kernel
theorem span42_clear_1 : span42.part (cloglogAt span42.n span42.n 8) 9 8 = true := by decide +kernel
theorem span42_clear : span42.part (cloglogAt span42.n span42.n 8) 0 span42.count = true :=
  Span.join span42_clear_0 span42_clear_1 rfl rfl
theorem span43_clear_0 : span43.part (cloglogAt span43.n span43.n 8) 0 9 = true := by decide +kernel
theorem span43_clear_1 : span43.part (cloglogAt span43.n span43.n 8) 9 8 = true := by decide +kernel
theorem span43_clear : span43.part (cloglogAt span43.n span43.n 8) 0 span43.count = true :=
  Span.join span43_clear_0 span43_clear_1 rfl rfl
theorem span44_clear_0 : span44.part (cloglogAt span44.n span44.n 8) 0 9 = true := by decide +kernel
theorem span44_clear_1 : span44.part (cloglogAt span44.n span44.n 8) 9 8 = true := by decide +kernel
theorem span44_clear : span44.part (cloglogAt span44.n span44.n 8) 0 span44.count = true :=
  Span.join span44_clear_0 span44_clear_1 rfl rfl
theorem span45_clear_0 : span45.part (cloglogAt span45.n span45.n 8) 0 9 = true := by decide +kernel
theorem span45_clear_1 : span45.part (cloglogAt span45.n span45.n 8) 9 8 = true := by decide +kernel
theorem span45_clear : span45.part (cloglogAt span45.n span45.n 8) 0 span45.count = true :=
  Span.join span45_clear_0 span45_clear_1 rfl rfl
theorem span46_clear_0 : span46.part (cloglogAt span46.n span46.n 8) 0 9 = true := by decide +kernel
theorem span46_clear_1 : span46.part (cloglogAt span46.n span46.n 8) 9 8 = true := by decide +kernel
theorem span46_clear : span46.part (cloglogAt span46.n span46.n 8) 0 span46.count = true :=
  Span.join span46_clear_0 span46_clear_1 rfl rfl
theorem span47_clear_0 : span47.part (cloglogAt span47.n span47.n 8) 0 9 = true := by decide +kernel
theorem span47_clear_1 : span47.part (cloglogAt span47.n span47.n 8) 9 8 = true := by decide +kernel
theorem span47_clear : span47.part (cloglogAt span47.n span47.n 8) 0 span47.count = true :=
  Span.join span47_clear_0 span47_clear_1 rfl rfl

end AsIf.Invcloglog
