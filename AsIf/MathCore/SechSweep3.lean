import AsIf.MathCore.SechRuns

/-! Sweeps of `sechf`, part 3. The parts keep the numbers of a theorem small. -/

namespace AsIf.Sech

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span40_clear_0 : span40.part 0 113 = true := by decide +kernel
theorem span40_clear_1 : span40.part 113 114 = true := by decide +kernel
theorem span40_clear_2 : span40.part 227 114 = true := by decide +kernel
theorem span40_clear_3 : span40.part 341 113 = true := by decide +kernel
theorem span40_clear_4 : span40.part 454 114 = true := by decide +kernel
theorem span40_clear_5 : span40.part 568 114 = true := by decide +kernel
theorem span40_clear_6 : span40.part 682 113 = true := by decide +kernel
theorem span40_clear_7 : span40.part 795 114 = true := by decide +kernel
theorem span40_clear_8 : span40.part 909 114 = true := by decide +kernel
theorem span40_clear_9 : span40.part 1023 113 = true := by decide +kernel
theorem span40_clear_10 : span40.part 1136 114 = true := by decide +kernel
theorem span40_clear_11 : span40.part 1250 114 = true := by decide +kernel
theorem span40_clear_12 : span40.part 1364 114 = true := by decide +kernel
theorem span40_clear_01 : span40.part 0 227 = true :=
  Span.join span40_clear_0 span40_clear_1 rfl rfl
theorem span40_clear_02 : span40.part 0 341 = true :=
  Span.join span40_clear_01 span40_clear_2 rfl rfl
theorem span40_clear_03 : span40.part 0 454 = true :=
  Span.join span40_clear_02 span40_clear_3 rfl rfl
theorem span40_clear_04 : span40.part 0 568 = true :=
  Span.join span40_clear_03 span40_clear_4 rfl rfl
theorem span40_clear_05 : span40.part 0 682 = true :=
  Span.join span40_clear_04 span40_clear_5 rfl rfl
theorem span40_clear_06 : span40.part 0 795 = true :=
  Span.join span40_clear_05 span40_clear_6 rfl rfl
theorem span40_clear_07 : span40.part 0 909 = true :=
  Span.join span40_clear_06 span40_clear_7 rfl rfl
theorem span40_clear_08 : span40.part 0 1023 = true :=
  Span.join span40_clear_07 span40_clear_8 rfl rfl
theorem span40_clear_09 : span40.part 0 1136 = true :=
  Span.join span40_clear_08 span40_clear_9 rfl rfl
theorem span40_clear_010 : span40.part 0 1250 = true :=
  Span.join span40_clear_09 span40_clear_10 rfl rfl
theorem span40_clear_011 : span40.part 0 1364 = true :=
  Span.join span40_clear_010 span40_clear_11 rfl rfl
theorem span40_clear : span40.part 0 span40.count = true :=
  Span.join span40_clear_011 span40_clear_12 rfl rfl
theorem span41_clear_0 : span41.part 0 242 = true := by decide +kernel
theorem span41_clear_1 : span41.part 242 243 = true := by decide +kernel
theorem span41_clear_2 : span41.part 485 242 = true := by decide +kernel
theorem span41_clear_3 : span41.part 727 243 = true := by decide +kernel
theorem span41_clear_4 : span41.part 970 242 = true := by decide +kernel
theorem span41_clear_5 : span41.part 1212 243 = true := by decide +kernel
theorem span41_clear_6 : span41.part 1455 242 = true := by decide +kernel
theorem span41_clear_7 : span41.part 1697 243 = true := by decide +kernel
theorem span41_clear_01 : span41.part 0 485 = true :=
  Span.join span41_clear_0 span41_clear_1 rfl rfl
theorem span41_clear_02 : span41.part 0 727 = true :=
  Span.join span41_clear_01 span41_clear_2 rfl rfl
theorem span41_clear_03 : span41.part 0 970 = true :=
  Span.join span41_clear_02 span41_clear_3 rfl rfl
theorem span41_clear_04 : span41.part 0 1212 = true :=
  Span.join span41_clear_03 span41_clear_4 rfl rfl
theorem span41_clear_05 : span41.part 0 1455 = true :=
  Span.join span41_clear_04 span41_clear_5 rfl rfl
theorem span41_clear_06 : span41.part 0 1697 = true :=
  Span.join span41_clear_05 span41_clear_6 rfl rfl
theorem span41_clear : span41.part 0 span41.count = true :=
  Span.join span41_clear_06 span41_clear_7 rfl rfl

end AsIf.Sech
