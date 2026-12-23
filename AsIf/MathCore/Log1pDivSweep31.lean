import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 31. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run224_clear_0 : run224.r.part run224.make 0 13 = true := by decide +kernel
theorem run224_clear_1 : run224.r.part run224.make 13 13 = true := by decide +kernel
theorem run224_clear_2 : run224.r.part run224.make 26 13 = true := by decide +kernel
theorem run224_clear_3 : run224.r.part run224.make 39 13 = true := by decide +kernel
theorem run224_clear_4 : run224.r.part run224.make 52 13 = true := by decide +kernel
theorem run224_clear_5 : run224.r.part run224.make 65 13 = true := by decide +kernel
theorem run224_clear_6 : run224.r.part run224.make 78 13 = true := by decide +kernel
theorem run224_clear_7 : run224.r.part run224.make 91 13 = true := by decide +kernel
theorem run224_clear_8 : run224.r.part run224.make 104 13 = true := by decide +kernel
theorem run224_clear_9 : run224.r.part run224.make 117 11 = true := by decide +kernel
theorem run224_clear_01 : run224.r.part run224.make 0 26 = true :=
  Span.join run224_clear_0 run224_clear_1 rfl rfl
theorem run224_clear_02 : run224.r.part run224.make 0 39 = true :=
  Span.join run224_clear_01 run224_clear_2 rfl rfl
theorem run224_clear_03 : run224.r.part run224.make 0 52 = true :=
  Span.join run224_clear_02 run224_clear_3 rfl rfl
theorem run224_clear_04 : run224.r.part run224.make 0 65 = true :=
  Span.join run224_clear_03 run224_clear_4 rfl rfl
theorem run224_clear_05 : run224.r.part run224.make 0 78 = true :=
  Span.join run224_clear_04 run224_clear_5 rfl rfl
theorem run224_clear_06 : run224.r.part run224.make 0 91 = true :=
  Span.join run224_clear_05 run224_clear_6 rfl rfl
theorem run224_clear_07 : run224.r.part run224.make 0 104 = true :=
  Span.join run224_clear_06 run224_clear_7 rfl rfl
theorem run224_clear_08 : run224.r.part run224.make 0 117 = true :=
  Span.join run224_clear_07 run224_clear_8 rfl rfl
theorem run224_clear : run224.r.part run224.make 0 run224.r.count = true :=
  Span.join run224_clear_08 run224_clear_9 rfl rfl
theorem run225_clear_0 : run225.r.part run225.make 0 13 = true := by decide +kernel
theorem run225_clear_1 : run225.r.part run225.make 13 13 = true := by decide +kernel
theorem run225_clear_2 : run225.r.part run225.make 26 13 = true := by decide +kernel
theorem run225_clear_3 : run225.r.part run225.make 39 13 = true := by decide +kernel
theorem run225_clear_4 : run225.r.part run225.make 52 13 = true := by decide +kernel
theorem run225_clear_5 : run225.r.part run225.make 65 13 = true := by decide +kernel
theorem run225_clear_6 : run225.r.part run225.make 78 13 = true := by decide +kernel
theorem run225_clear_7 : run225.r.part run225.make 91 13 = true := by decide +kernel
theorem run225_clear_8 : run225.r.part run225.make 104 13 = true := by decide +kernel
theorem run225_clear_9 : run225.r.part run225.make 117 11 = true := by decide +kernel
theorem run225_clear_01 : run225.r.part run225.make 0 26 = true :=
  Span.join run225_clear_0 run225_clear_1 rfl rfl
theorem run225_clear_02 : run225.r.part run225.make 0 39 = true :=
  Span.join run225_clear_01 run225_clear_2 rfl rfl
theorem run225_clear_03 : run225.r.part run225.make 0 52 = true :=
  Span.join run225_clear_02 run225_clear_3 rfl rfl
theorem run225_clear_04 : run225.r.part run225.make 0 65 = true :=
  Span.join run225_clear_03 run225_clear_4 rfl rfl
theorem run225_clear_05 : run225.r.part run225.make 0 78 = true :=
  Span.join run225_clear_04 run225_clear_5 rfl rfl
theorem run225_clear_06 : run225.r.part run225.make 0 91 = true :=
  Span.join run225_clear_05 run225_clear_6 rfl rfl
theorem run225_clear_07 : run225.r.part run225.make 0 104 = true :=
  Span.join run225_clear_06 run225_clear_7 rfl rfl
theorem run225_clear_08 : run225.r.part run225.make 0 117 = true :=
  Span.join run225_clear_07 run225_clear_8 rfl rfl
theorem run225_clear : run225.r.part run225.make 0 run225.r.count = true :=
  Span.join run225_clear_08 run225_clear_9 rfl rfl
theorem run226_clear_0 : run226.r.part run226.make 0 13 = true := by decide +kernel
theorem run226_clear_1 : run226.r.part run226.make 13 13 = true := by decide +kernel
theorem run226_clear_2 : run226.r.part run226.make 26 13 = true := by decide +kernel
theorem run226_clear_3 : run226.r.part run226.make 39 13 = true := by decide +kernel
theorem run226_clear_4 : run226.r.part run226.make 52 13 = true := by decide +kernel
theorem run226_clear_5 : run226.r.part run226.make 65 13 = true := by decide +kernel
theorem run226_clear_6 : run226.r.part run226.make 78 13 = true := by decide +kernel
theorem run226_clear_7 : run226.r.part run226.make 91 13 = true := by decide +kernel
theorem run226_clear_8 : run226.r.part run226.make 104 13 = true := by decide +kernel
theorem run226_clear_9 : run226.r.part run226.make 117 11 = true := by decide +kernel
theorem run226_clear_01 : run226.r.part run226.make 0 26 = true :=
  Span.join run226_clear_0 run226_clear_1 rfl rfl
theorem run226_clear_02 : run226.r.part run226.make 0 39 = true :=
  Span.join run226_clear_01 run226_clear_2 rfl rfl
theorem run226_clear_03 : run226.r.part run226.make 0 52 = true :=
  Span.join run226_clear_02 run226_clear_3 rfl rfl
theorem run226_clear_04 : run226.r.part run226.make 0 65 = true :=
  Span.join run226_clear_03 run226_clear_4 rfl rfl
theorem run226_clear_05 : run226.r.part run226.make 0 78 = true :=
  Span.join run226_clear_04 run226_clear_5 rfl rfl
theorem run226_clear_06 : run226.r.part run226.make 0 91 = true :=
  Span.join run226_clear_05 run226_clear_6 rfl rfl
theorem run226_clear_07 : run226.r.part run226.make 0 104 = true :=
  Span.join run226_clear_06 run226_clear_7 rfl rfl
theorem run226_clear_08 : run226.r.part run226.make 0 117 = true :=
  Span.join run226_clear_07 run226_clear_8 rfl rfl
theorem run226_clear : run226.r.part run226.make 0 run226.r.count = true :=
  Span.join run226_clear_08 run226_clear_9 rfl rfl
theorem run227_clear_0 : run227.r.part run227.make 0 10 = true := by decide +kernel
theorem run227_clear_1 : run227.r.part run227.make 10 10 = true := by decide +kernel
theorem run227_clear_2 : run227.r.part run227.make 20 10 = true := by decide +kernel
theorem run227_clear_01 : run227.r.part run227.make 0 20 = true :=
  Span.join run227_clear_0 run227_clear_1 rfl rfl
theorem run227_clear : run227.r.part run227.make 0 run227.r.count = true :=
  Span.join run227_clear_01 run227_clear_2 rfl rfl
theorem run228_clear : run228.r.part run228.make 0 run228.r.count = true := by decide +kernel
theorem run229_clear : run229.r.part run229.make 0 run229.r.count = true := by decide +kernel
theorem run230_clear_0 : run230.r.part run230.make 0 14 = true := by decide +kernel
theorem run230_clear_1 : run230.r.part run230.make 14 14 = true := by decide +kernel
theorem run230_clear_2 : run230.r.part run230.make 28 14 = true := by decide +kernel
theorem run230_clear_3 : run230.r.part run230.make 42 14 = true := by decide +kernel
theorem run230_clear_4 : run230.r.part run230.make 56 14 = true := by decide +kernel
theorem run230_clear_5 : run230.r.part run230.make 70 14 = true := by decide +kernel
theorem run230_clear_6 : run230.r.part run230.make 84 13 = true := by decide +kernel
theorem run230_clear_01 : run230.r.part run230.make 0 28 = true :=
  Span.join run230_clear_0 run230_clear_1 rfl rfl
theorem run230_clear_02 : run230.r.part run230.make 0 42 = true :=
  Span.join run230_clear_01 run230_clear_2 rfl rfl
theorem run230_clear_03 : run230.r.part run230.make 0 56 = true :=
  Span.join run230_clear_02 run230_clear_3 rfl rfl
theorem run230_clear_04 : run230.r.part run230.make 0 70 = true :=
  Span.join run230_clear_03 run230_clear_4 rfl rfl
theorem run230_clear_05 : run230.r.part run230.make 0 84 = true :=
  Span.join run230_clear_04 run230_clear_5 rfl rfl
theorem run230_clear : run230.r.part run230.make 0 run230.r.count = true :=
  Span.join run230_clear_05 run230_clear_6 rfl rfl
theorem run231_clear_0 : run231.r.part run231.make 0 11 = true := by decide +kernel
theorem run231_clear_1 : run231.r.part run231.make 11 11 = true := by decide +kernel
theorem run231_clear_2 : run231.r.part run231.make 22 9 = true := by decide +kernel
theorem run231_clear_01 : run231.r.part run231.make 0 22 = true :=
  Span.join run231_clear_0 run231_clear_1 rfl rfl
theorem run231_clear : run231.r.part run231.make 0 run231.r.count = true :=
  Span.join run231_clear_01 run231_clear_2 rfl rfl
theorem run232_clear : run232.r.part run232.make 0 run232.r.count = true := by decide +kernel
theorem run233_clear : run233.r.part run233.make 0 run233.r.count = true := by decide +kernel
theorem run234_clear : run234.r.part run234.make 0 run234.r.count = true := by decide +kernel

end AsIf.Log1pDiv
