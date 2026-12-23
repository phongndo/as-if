import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 6. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span35_clear_0 : span35.part (makeAt span35.g span35.n 6 8) 0 16 = true := by decide +kernel
theorem span35_clear_1 : span35.part (makeAt span35.g span35.n 6 8) 16 16 = true := by decide +kernel
theorem span35_clear : span35.part (makeAt span35.g span35.n 6 8) 0 span35.count = true :=
  Span.join span35_clear_0 span35_clear_1 rfl rfl
theorem span36_clear_0 : span36.part (makeAt span36.g span36.n 6 8) 0 16 = true := by decide +kernel
theorem span36_clear_1 : span36.part (makeAt span36.g span36.n 6 8) 16 16 = true := by decide +kernel
theorem span36_clear : span36.part (makeAt span36.g span36.n 6 8) 0 span36.count = true :=
  Span.join span36_clear_0 span36_clear_1 rfl rfl
theorem span37_clear : span37.part (makeAt span37.g span37.n 6 8) 0 span37.count = true := by decide +kernel
theorem span38_clear : span38.part (makeAt span38.g span38.n 6 8) 0 span38.count = true := by decide +kernel
theorem span39_clear : span39.part (makeAt span39.g span39.n 6 8) 0 span39.count = true := by decide +kernel
theorem span40_clear : span40.part (makeAt span40.g span40.n 6 8) 0 span40.count = true := by decide +kernel
theorem span41_clear_0 : span41.part (makeAt span41.g span41.n 6 8) 0 16 = true := by decide +kernel
theorem span41_clear_1 : span41.part (makeAt span41.g span41.n 6 8) 16 15 = true := by decide +kernel
theorem span41_clear : span41.part (makeAt span41.g span41.n 6 8) 0 span41.count = true :=
  Span.join span41_clear_0 span41_clear_1 rfl rfl
theorem span42_clear_0 : span42.part (makeAt span42.g span42.n 6 8) 0 7 = true := by decide +kernel
theorem span42_clear_1 : span42.part (makeAt span42.g span42.n 6 8) 7 6 = true := by decide +kernel
theorem span42_clear : span42.part (makeAt span42.g span42.n 6 8) 0 span42.count = true :=
  Span.join span42_clear_0 span42_clear_1 rfl rfl
theorem span43_clear : span43.part (makeAt span43.g span43.n 6 8) 0 span43.count = true := by decide +kernel
theorem span44_clear : span44.part (makeAt span44.g span44.n 6 8) 0 span44.count = true := by decide +kernel

end AsIf.Logcosh
