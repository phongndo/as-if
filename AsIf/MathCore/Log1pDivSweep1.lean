import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 1. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run0_clear_0 : run0.r.part run0.make 0 1 = true := by decide +kernel
theorem run0_clear_1 : run0.r.part run0.make 1 1 = true := by decide +kernel
theorem run0_clear : run0.r.part run0.make 0 run0.r.count = true :=
  Span.join run0_clear_0 run0_clear_1 rfl rfl
theorem run1_clear_0 : run1.r.part run1.make 0 1 = true := by decide +kernel
theorem run1_clear_1 : run1.r.part run1.make 1 1 = true := by decide +kernel
theorem run1_clear : run1.r.part run1.make 0 run1.r.count = true :=
  Span.join run1_clear_0 run1_clear_1 rfl rfl
theorem run2_clear_0 : run2.r.part run2.make 0 1 = true := by decide +kernel
theorem run2_clear_1 : run2.r.part run2.make 1 1 = true := by decide +kernel
theorem run2_clear : run2.r.part run2.make 0 run2.r.count = true :=
  Span.join run2_clear_0 run2_clear_1 rfl rfl
theorem run3_clear_0 : run3.r.part run3.make 0 1 = true := by decide +kernel
theorem run3_clear_1 : run3.r.part run3.make 1 1 = true := by decide +kernel
theorem run3_clear : run3.r.part run3.make 0 run3.r.count = true :=
  Span.join run3_clear_0 run3_clear_1 rfl rfl
theorem run4_clear_0 : run4.r.part run4.make 0 1 = true := by decide +kernel
theorem run4_clear_1 : run4.r.part run4.make 1 1 = true := by decide +kernel
theorem run4_clear : run4.r.part run4.make 0 run4.r.count = true :=
  Span.join run4_clear_0 run4_clear_1 rfl rfl
theorem run5_clear_0 : run5.r.part run5.make 0 1 = true := by decide +kernel
theorem run5_clear_1 : run5.r.part run5.make 1 1 = true := by decide +kernel
theorem run5_clear : run5.r.part run5.make 0 run5.r.count = true :=
  Span.join run5_clear_0 run5_clear_1 rfl rfl
theorem run6_clear_0 : run6.r.part run6.make 0 1 = true := by decide +kernel
theorem run6_clear_1 : run6.r.part run6.make 1 1 = true := by decide +kernel
theorem run6_clear : run6.r.part run6.make 0 run6.r.count = true :=
  Span.join run6_clear_0 run6_clear_1 rfl rfl
theorem run7_clear_0 : run7.r.part run7.make 0 1 = true := by decide +kernel
theorem run7_clear_1 : run7.r.part run7.make 1 1 = true := by decide +kernel
theorem run7_clear : run7.r.part run7.make 0 run7.r.count = true :=
  Span.join run7_clear_0 run7_clear_1 rfl rfl
theorem run8_clear_0 : run8.r.part run8.make 0 1 = true := by decide +kernel
theorem run8_clear_1 : run8.r.part run8.make 1 1 = true := by decide +kernel
theorem run8_clear : run8.r.part run8.make 0 run8.r.count = true :=
  Span.join run8_clear_0 run8_clear_1 rfl rfl
theorem run9_clear_0 : run9.r.part run9.make 0 1 = true := by decide +kernel
theorem run9_clear_1 : run9.r.part run9.make 1 1 = true := by decide +kernel
theorem run9_clear : run9.r.part run9.make 0 run9.r.count = true :=
  Span.join run9_clear_0 run9_clear_1 rfl rfl
theorem run10_clear_0 : run10.r.part run10.make 0 1 = true := by decide +kernel
theorem run10_clear_1 : run10.r.part run10.make 1 1 = true := by decide +kernel
theorem run10_clear : run10.r.part run10.make 0 run10.r.count = true :=
  Span.join run10_clear_0 run10_clear_1 rfl rfl
theorem run11_clear_0 : run11.r.part run11.make 0 1 = true := by decide +kernel
theorem run11_clear_1 : run11.r.part run11.make 1 1 = true := by decide +kernel
theorem run11_clear : run11.r.part run11.make 0 run11.r.count = true :=
  Span.join run11_clear_0 run11_clear_1 rfl rfl
theorem run12_clear_0 : run12.r.part run12.make 0 1 = true := by decide +kernel
theorem run12_clear_1 : run12.r.part run12.make 1 1 = true := by decide +kernel
theorem run12_clear : run12.r.part run12.make 0 run12.r.count = true :=
  Span.join run12_clear_0 run12_clear_1 rfl rfl
theorem run13_clear_0 : run13.r.part run13.make 0 1 = true := by decide +kernel
theorem run13_clear_1 : run13.r.part run13.make 1 1 = true := by decide +kernel
theorem run13_clear : run13.r.part run13.make 0 run13.r.count = true :=
  Span.join run13_clear_0 run13_clear_1 rfl rfl
theorem run14_clear_0 : run14.r.part run14.make 0 1 = true := by decide +kernel
theorem run14_clear_1 : run14.r.part run14.make 1 1 = true := by decide +kernel
theorem run14_clear : run14.r.part run14.make 0 run14.r.count = true :=
  Span.join run14_clear_0 run14_clear_1 rfl rfl
theorem run15_clear_0 : run15.r.part run15.make 0 1 = true := by decide +kernel
theorem run15_clear_1 : run15.r.part run15.make 1 1 = true := by decide +kernel
theorem run15_clear : run15.r.part run15.make 0 run15.r.count = true :=
  Span.join run15_clear_0 run15_clear_1 rfl rfl
theorem run16_clear_0 : run16.r.part run16.make 0 1 = true := by decide +kernel
theorem run16_clear_1 : run16.r.part run16.make 1 1 = true := by decide +kernel
theorem run16_clear : run16.r.part run16.make 0 run16.r.count = true :=
  Span.join run16_clear_0 run16_clear_1 rfl rfl
theorem run17_clear_0 : run17.r.part run17.make 0 1 = true := by decide +kernel
theorem run17_clear_1 : run17.r.part run17.make 1 1 = true := by decide +kernel
theorem run17_clear : run17.r.part run17.make 0 run17.r.count = true :=
  Span.join run17_clear_0 run17_clear_1 rfl rfl
theorem run18_clear_0 : run18.r.part run18.make 0 1 = true := by decide +kernel
theorem run18_clear_1 : run18.r.part run18.make 1 1 = true := by decide +kernel
theorem run18_clear : run18.r.part run18.make 0 run18.r.count = true :=
  Span.join run18_clear_0 run18_clear_1 rfl rfl
theorem run19_clear_0 : run19.r.part run19.make 0 1 = true := by decide +kernel
theorem run19_clear_1 : run19.r.part run19.make 1 1 = true := by decide +kernel
theorem run19_clear : run19.r.part run19.make 0 run19.r.count = true :=
  Span.join run19_clear_0 run19_clear_1 rfl rfl
theorem run20_clear_0 : run20.r.part run20.make 0 1 = true := by decide +kernel
theorem run20_clear_1 : run20.r.part run20.make 1 1 = true := by decide +kernel
theorem run20_clear : run20.r.part run20.make 0 run20.r.count = true :=
  Span.join run20_clear_0 run20_clear_1 rfl rfl
theorem run21_clear_0 : run21.r.part run21.make 0 1 = true := by decide +kernel
theorem run21_clear_1 : run21.r.part run21.make 1 1 = true := by decide +kernel
theorem run21_clear : run21.r.part run21.make 0 run21.r.count = true :=
  Span.join run21_clear_0 run21_clear_1 rfl rfl
theorem run22_clear_0 : run22.r.part run22.make 0 1 = true := by decide +kernel
theorem run22_clear_1 : run22.r.part run22.make 1 1 = true := by decide +kernel
theorem run22_clear : run22.r.part run22.make 0 run22.r.count = true :=
  Span.join run22_clear_0 run22_clear_1 rfl rfl
theorem run23_clear_0 : run23.r.part run23.make 0 1 = true := by decide +kernel
theorem run23_clear_1 : run23.r.part run23.make 1 1 = true := by decide +kernel
theorem run23_clear : run23.r.part run23.make 0 run23.r.count = true :=
  Span.join run23_clear_0 run23_clear_1 rfl rfl
theorem run24_clear_0 : run24.r.part run24.make 0 1 = true := by decide +kernel
theorem run24_clear_1 : run24.r.part run24.make 1 1 = true := by decide +kernel
theorem run24_clear : run24.r.part run24.make 0 run24.r.count = true :=
  Span.join run24_clear_0 run24_clear_1 rfl rfl
theorem run25_clear_0 : run25.r.part run25.make 0 1 = true := by decide +kernel
theorem run25_clear_1 : run25.r.part run25.make 1 1 = true := by decide +kernel
theorem run25_clear : run25.r.part run25.make 0 run25.r.count = true :=
  Span.join run25_clear_0 run25_clear_1 rfl rfl
theorem run26_clear_0 : run26.r.part run26.make 0 1 = true := by decide +kernel
theorem run26_clear_1 : run26.r.part run26.make 1 1 = true := by decide +kernel
theorem run26_clear : run26.r.part run26.make 0 run26.r.count = true :=
  Span.join run26_clear_0 run26_clear_1 rfl rfl
theorem run27_clear_0 : run27.r.part run27.make 0 1 = true := by decide +kernel
theorem run27_clear_1 : run27.r.part run27.make 1 1 = true := by decide +kernel
theorem run27_clear : run27.r.part run27.make 0 run27.r.count = true :=
  Span.join run27_clear_0 run27_clear_1 rfl rfl
theorem run28_clear_0 : run28.r.part run28.make 0 1 = true := by decide +kernel
theorem run28_clear_1 : run28.r.part run28.make 1 1 = true := by decide +kernel
theorem run28_clear_2 : run28.r.part run28.make 2 1 = true := by decide +kernel
theorem run28_clear_3 : run28.r.part run28.make 3 1 = true := by decide +kernel
theorem run28_clear_01 : run28.r.part run28.make 0 2 = true :=
  Span.join run28_clear_0 run28_clear_1 rfl rfl
theorem run28_clear_02 : run28.r.part run28.make 0 3 = true :=
  Span.join run28_clear_01 run28_clear_2 rfl rfl
theorem run28_clear : run28.r.part run28.make 0 run28.r.count = true :=
  Span.join run28_clear_02 run28_clear_3 rfl rfl
theorem run29_clear_0 : run29.r.part run29.make 0 1 = true := by decide +kernel
theorem run29_clear_1 : run29.r.part run29.make 1 1 = true := by decide +kernel
theorem run29_clear_2 : run29.r.part run29.make 2 1 = true := by decide +kernel
theorem run29_clear_3 : run29.r.part run29.make 3 1 = true := by decide +kernel
theorem run29_clear_01 : run29.r.part run29.make 0 2 = true :=
  Span.join run29_clear_0 run29_clear_1 rfl rfl
theorem run29_clear_02 : run29.r.part run29.make 0 3 = true :=
  Span.join run29_clear_01 run29_clear_2 rfl rfl
theorem run29_clear : run29.r.part run29.make 0 run29.r.count = true :=
  Span.join run29_clear_02 run29_clear_3 rfl rfl

end AsIf.Log1pDiv
