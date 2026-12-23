import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 27. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run205_clear_0 : run205.r.part run205.make 0 13 = true := by decide +kernel
theorem run205_clear_1 : run205.r.part run205.make 13 13 = true := by decide +kernel
theorem run205_clear_2 : run205.r.part run205.make 26 13 = true := by decide +kernel
theorem run205_clear_3 : run205.r.part run205.make 39 13 = true := by decide +kernel
theorem run205_clear_4 : run205.r.part run205.make 52 13 = true := by decide +kernel
theorem run205_clear_5 : run205.r.part run205.make 65 13 = true := by decide +kernel
theorem run205_clear_6 : run205.r.part run205.make 78 13 = true := by decide +kernel
theorem run205_clear_7 : run205.r.part run205.make 91 13 = true := by decide +kernel
theorem run205_clear_8 : run205.r.part run205.make 104 13 = true := by decide +kernel
theorem run205_clear_9 : run205.r.part run205.make 117 11 = true := by decide +kernel
theorem run205_clear_01 : run205.r.part run205.make 0 26 = true :=
  Span.join run205_clear_0 run205_clear_1 rfl rfl
theorem run205_clear_02 : run205.r.part run205.make 0 39 = true :=
  Span.join run205_clear_01 run205_clear_2 rfl rfl
theorem run205_clear_03 : run205.r.part run205.make 0 52 = true :=
  Span.join run205_clear_02 run205_clear_3 rfl rfl
theorem run205_clear_04 : run205.r.part run205.make 0 65 = true :=
  Span.join run205_clear_03 run205_clear_4 rfl rfl
theorem run205_clear_05 : run205.r.part run205.make 0 78 = true :=
  Span.join run205_clear_04 run205_clear_5 rfl rfl
theorem run205_clear_06 : run205.r.part run205.make 0 91 = true :=
  Span.join run205_clear_05 run205_clear_6 rfl rfl
theorem run205_clear_07 : run205.r.part run205.make 0 104 = true :=
  Span.join run205_clear_06 run205_clear_7 rfl rfl
theorem run205_clear_08 : run205.r.part run205.make 0 117 = true :=
  Span.join run205_clear_07 run205_clear_8 rfl rfl
theorem run205_clear : run205.r.part run205.make 0 run205.r.count = true :=
  Span.join run205_clear_08 run205_clear_9 rfl rfl
theorem run206_clear_0 : run206.r.part run206.make 0 13 = true := by decide +kernel
theorem run206_clear_1 : run206.r.part run206.make 13 13 = true := by decide +kernel
theorem run206_clear_2 : run206.r.part run206.make 26 13 = true := by decide +kernel
theorem run206_clear_3 : run206.r.part run206.make 39 13 = true := by decide +kernel
theorem run206_clear_4 : run206.r.part run206.make 52 13 = true := by decide +kernel
theorem run206_clear_5 : run206.r.part run206.make 65 13 = true := by decide +kernel
theorem run206_clear_6 : run206.r.part run206.make 78 13 = true := by decide +kernel
theorem run206_clear_7 : run206.r.part run206.make 91 13 = true := by decide +kernel
theorem run206_clear_8 : run206.r.part run206.make 104 13 = true := by decide +kernel
theorem run206_clear_9 : run206.r.part run206.make 117 11 = true := by decide +kernel
theorem run206_clear_01 : run206.r.part run206.make 0 26 = true :=
  Span.join run206_clear_0 run206_clear_1 rfl rfl
theorem run206_clear_02 : run206.r.part run206.make 0 39 = true :=
  Span.join run206_clear_01 run206_clear_2 rfl rfl
theorem run206_clear_03 : run206.r.part run206.make 0 52 = true :=
  Span.join run206_clear_02 run206_clear_3 rfl rfl
theorem run206_clear_04 : run206.r.part run206.make 0 65 = true :=
  Span.join run206_clear_03 run206_clear_4 rfl rfl
theorem run206_clear_05 : run206.r.part run206.make 0 78 = true :=
  Span.join run206_clear_04 run206_clear_5 rfl rfl
theorem run206_clear_06 : run206.r.part run206.make 0 91 = true :=
  Span.join run206_clear_05 run206_clear_6 rfl rfl
theorem run206_clear_07 : run206.r.part run206.make 0 104 = true :=
  Span.join run206_clear_06 run206_clear_7 rfl rfl
theorem run206_clear_08 : run206.r.part run206.make 0 117 = true :=
  Span.join run206_clear_07 run206_clear_8 rfl rfl
theorem run206_clear : run206.r.part run206.make 0 run206.r.count = true :=
  Span.join run206_clear_08 run206_clear_9 rfl rfl
theorem run207_clear_0 : run207.r.part run207.make 0 13 = true := by decide +kernel
theorem run207_clear_1 : run207.r.part run207.make 13 13 = true := by decide +kernel
theorem run207_clear_2 : run207.r.part run207.make 26 13 = true := by decide +kernel
theorem run207_clear_3 : run207.r.part run207.make 39 13 = true := by decide +kernel
theorem run207_clear_4 : run207.r.part run207.make 52 13 = true := by decide +kernel
theorem run207_clear_5 : run207.r.part run207.make 65 13 = true := by decide +kernel
theorem run207_clear_6 : run207.r.part run207.make 78 13 = true := by decide +kernel
theorem run207_clear_7 : run207.r.part run207.make 91 13 = true := by decide +kernel
theorem run207_clear_8 : run207.r.part run207.make 104 13 = true := by decide +kernel
theorem run207_clear_9 : run207.r.part run207.make 117 11 = true := by decide +kernel
theorem run207_clear_01 : run207.r.part run207.make 0 26 = true :=
  Span.join run207_clear_0 run207_clear_1 rfl rfl
theorem run207_clear_02 : run207.r.part run207.make 0 39 = true :=
  Span.join run207_clear_01 run207_clear_2 rfl rfl
theorem run207_clear_03 : run207.r.part run207.make 0 52 = true :=
  Span.join run207_clear_02 run207_clear_3 rfl rfl
theorem run207_clear_04 : run207.r.part run207.make 0 65 = true :=
  Span.join run207_clear_03 run207_clear_4 rfl rfl
theorem run207_clear_05 : run207.r.part run207.make 0 78 = true :=
  Span.join run207_clear_04 run207_clear_5 rfl rfl
theorem run207_clear_06 : run207.r.part run207.make 0 91 = true :=
  Span.join run207_clear_05 run207_clear_6 rfl rfl
theorem run207_clear_07 : run207.r.part run207.make 0 104 = true :=
  Span.join run207_clear_06 run207_clear_7 rfl rfl
theorem run207_clear_08 : run207.r.part run207.make 0 117 = true :=
  Span.join run207_clear_07 run207_clear_8 rfl rfl
theorem run207_clear : run207.r.part run207.make 0 run207.r.count = true :=
  Span.join run207_clear_08 run207_clear_9 rfl rfl
theorem run208_clear_0 : run208.r.part run208.make 0 13 = true := by decide +kernel
theorem run208_clear_1 : run208.r.part run208.make 13 13 = true := by decide +kernel
theorem run208_clear_2 : run208.r.part run208.make 26 13 = true := by decide +kernel
theorem run208_clear_3 : run208.r.part run208.make 39 13 = true := by decide +kernel
theorem run208_clear_4 : run208.r.part run208.make 52 13 = true := by decide +kernel
theorem run208_clear_5 : run208.r.part run208.make 65 13 = true := by decide +kernel
theorem run208_clear_6 : run208.r.part run208.make 78 13 = true := by decide +kernel
theorem run208_clear_7 : run208.r.part run208.make 91 13 = true := by decide +kernel
theorem run208_clear_8 : run208.r.part run208.make 104 13 = true := by decide +kernel
theorem run208_clear_9 : run208.r.part run208.make 117 11 = true := by decide +kernel
theorem run208_clear_01 : run208.r.part run208.make 0 26 = true :=
  Span.join run208_clear_0 run208_clear_1 rfl rfl
theorem run208_clear_02 : run208.r.part run208.make 0 39 = true :=
  Span.join run208_clear_01 run208_clear_2 rfl rfl
theorem run208_clear_03 : run208.r.part run208.make 0 52 = true :=
  Span.join run208_clear_02 run208_clear_3 rfl rfl
theorem run208_clear_04 : run208.r.part run208.make 0 65 = true :=
  Span.join run208_clear_03 run208_clear_4 rfl rfl
theorem run208_clear_05 : run208.r.part run208.make 0 78 = true :=
  Span.join run208_clear_04 run208_clear_5 rfl rfl
theorem run208_clear_06 : run208.r.part run208.make 0 91 = true :=
  Span.join run208_clear_05 run208_clear_6 rfl rfl
theorem run208_clear_07 : run208.r.part run208.make 0 104 = true :=
  Span.join run208_clear_06 run208_clear_7 rfl rfl
theorem run208_clear_08 : run208.r.part run208.make 0 117 = true :=
  Span.join run208_clear_07 run208_clear_8 rfl rfl
theorem run208_clear : run208.r.part run208.make 0 run208.r.count = true :=
  Span.join run208_clear_08 run208_clear_9 rfl rfl

end AsIf.Log1pDiv
