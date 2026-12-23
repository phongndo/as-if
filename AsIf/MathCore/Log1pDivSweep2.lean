import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 2. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run30_clear_0 : run30.r.part run30.make 0 3 = true := by decide +kernel
theorem run30_clear_1 : run30.r.part run30.make 3 3 = true := by decide +kernel
theorem run30_clear_2 : run30.r.part run30.make 6 2 = true := by decide +kernel
theorem run30_clear_01 : run30.r.part run30.make 0 6 = true :=
  Span.join run30_clear_0 run30_clear_1 rfl rfl
theorem run30_clear : run30.r.part run30.make 0 run30.r.count = true :=
  Span.join run30_clear_01 run30_clear_2 rfl rfl
theorem run31_clear_0 : run31.r.part run31.make 0 1 = true := by decide +kernel
theorem run31_clear_1 : run31.r.part run31.make 1 1 = true := by decide +kernel
theorem run31_clear_2 : run31.r.part run31.make 2 1 = true := by decide +kernel
theorem run31_clear_3 : run31.r.part run31.make 3 1 = true := by decide +kernel
theorem run31_clear_01 : run31.r.part run31.make 0 2 = true :=
  Span.join run31_clear_0 run31_clear_1 rfl rfl
theorem run31_clear_02 : run31.r.part run31.make 0 3 = true :=
  Span.join run31_clear_01 run31_clear_2 rfl rfl
theorem run31_clear : run31.r.part run31.make 0 run31.r.count = true :=
  Span.join run31_clear_02 run31_clear_3 rfl rfl
theorem run32_clear_0 : run32.r.part run32.make 0 3 = true := by decide +kernel
theorem run32_clear_1 : run32.r.part run32.make 3 3 = true := by decide +kernel
theorem run32_clear_2 : run32.r.part run32.make 6 2 = true := by decide +kernel
theorem run32_clear_01 : run32.r.part run32.make 0 6 = true :=
  Span.join run32_clear_0 run32_clear_1 rfl rfl
theorem run32_clear : run32.r.part run32.make 0 run32.r.count = true :=
  Span.join run32_clear_01 run32_clear_2 rfl rfl
theorem run33_clear_0 : run33.r.part run33.make 0 3 = true := by decide +kernel
theorem run33_clear_1 : run33.r.part run33.make 3 3 = true := by decide +kernel
theorem run33_clear_2 : run33.r.part run33.make 6 2 = true := by decide +kernel
theorem run33_clear_01 : run33.r.part run33.make 0 6 = true :=
  Span.join run33_clear_0 run33_clear_1 rfl rfl
theorem run33_clear : run33.r.part run33.make 0 run33.r.count = true :=
  Span.join run33_clear_01 run33_clear_2 rfl rfl
theorem run34_clear_0 : run34.r.part run34.make 0 1 = true := by decide +kernel
theorem run34_clear_1 : run34.r.part run34.make 1 1 = true := by decide +kernel
theorem run34_clear_2 : run34.r.part run34.make 2 1 = true := by decide +kernel
theorem run34_clear_3 : run34.r.part run34.make 3 1 = true := by decide +kernel
theorem run34_clear_01 : run34.r.part run34.make 0 2 = true :=
  Span.join run34_clear_0 run34_clear_1 rfl rfl
theorem run34_clear_02 : run34.r.part run34.make 0 3 = true :=
  Span.join run34_clear_01 run34_clear_2 rfl rfl
theorem run34_clear : run34.r.part run34.make 0 run34.r.count = true :=
  Span.join run34_clear_02 run34_clear_3 rfl rfl
theorem run35_clear_0 : run35.r.part run35.make 0 1 = true := by decide +kernel
theorem run35_clear_1 : run35.r.part run35.make 1 1 = true := by decide +kernel
theorem run35_clear : run35.r.part run35.make 0 run35.r.count = true :=
  Span.join run35_clear_0 run35_clear_1 rfl rfl
theorem run36_clear_0 : run36.r.part run36.make 0 1 = true := by decide +kernel
theorem run36_clear_1 : run36.r.part run36.make 1 1 = true := by decide +kernel
theorem run36_clear_2 : run36.r.part run36.make 2 1 = true := by decide +kernel
theorem run36_clear_3 : run36.r.part run36.make 3 1 = true := by decide +kernel
theorem run36_clear_01 : run36.r.part run36.make 0 2 = true :=
  Span.join run36_clear_0 run36_clear_1 rfl rfl
theorem run36_clear_02 : run36.r.part run36.make 0 3 = true :=
  Span.join run36_clear_01 run36_clear_2 rfl rfl
theorem run36_clear : run36.r.part run36.make 0 run36.r.count = true :=
  Span.join run36_clear_02 run36_clear_3 rfl rfl
theorem run37_clear_0 : run37.r.part run37.make 0 1 = true := by decide +kernel
theorem run37_clear_1 : run37.r.part run37.make 1 1 = true := by decide +kernel
theorem run37_clear_2 : run37.r.part run37.make 2 1 = true := by decide +kernel
theorem run37_clear_3 : run37.r.part run37.make 3 1 = true := by decide +kernel
theorem run37_clear_01 : run37.r.part run37.make 0 2 = true :=
  Span.join run37_clear_0 run37_clear_1 rfl rfl
theorem run37_clear_02 : run37.r.part run37.make 0 3 = true :=
  Span.join run37_clear_01 run37_clear_2 rfl rfl
theorem run37_clear : run37.r.part run37.make 0 run37.r.count = true :=
  Span.join run37_clear_02 run37_clear_3 rfl rfl
theorem run38_clear_0 : run38.r.part run38.make 0 3 = true := by decide +kernel
theorem run38_clear_1 : run38.r.part run38.make 3 3 = true := by decide +kernel
theorem run38_clear_2 : run38.r.part run38.make 6 2 = true := by decide +kernel
theorem run38_clear_01 : run38.r.part run38.make 0 6 = true :=
  Span.join run38_clear_0 run38_clear_1 rfl rfl
theorem run38_clear : run38.r.part run38.make 0 run38.r.count = true :=
  Span.join run38_clear_01 run38_clear_2 rfl rfl
theorem run39_clear_0 : run39.r.part run39.make 0 3 = true := by decide +kernel
theorem run39_clear_1 : run39.r.part run39.make 3 3 = true := by decide +kernel
theorem run39_clear_2 : run39.r.part run39.make 6 2 = true := by decide +kernel
theorem run39_clear_01 : run39.r.part run39.make 0 6 = true :=
  Span.join run39_clear_0 run39_clear_1 rfl rfl
theorem run39_clear : run39.r.part run39.make 0 run39.r.count = true :=
  Span.join run39_clear_01 run39_clear_2 rfl rfl
theorem run40_clear_0 : run40.r.part run40.make 0 1 = true := by decide +kernel
theorem run40_clear_1 : run40.r.part run40.make 1 1 = true := by decide +kernel
theorem run40_clear_2 : run40.r.part run40.make 2 1 = true := by decide +kernel
theorem run40_clear_3 : run40.r.part run40.make 3 1 = true := by decide +kernel
theorem run40_clear_01 : run40.r.part run40.make 0 2 = true :=
  Span.join run40_clear_0 run40_clear_1 rfl rfl
theorem run40_clear_02 : run40.r.part run40.make 0 3 = true :=
  Span.join run40_clear_01 run40_clear_2 rfl rfl
theorem run40_clear : run40.r.part run40.make 0 run40.r.count = true :=
  Span.join run40_clear_02 run40_clear_3 rfl rfl
theorem run41_clear_0 : run41.r.part run41.make 0 1 = true := by decide +kernel
theorem run41_clear_1 : run41.r.part run41.make 1 1 = true := by decide +kernel
theorem run41_clear_2 : run41.r.part run41.make 2 1 = true := by decide +kernel
theorem run41_clear_3 : run41.r.part run41.make 3 1 = true := by decide +kernel
theorem run41_clear_01 : run41.r.part run41.make 0 2 = true :=
  Span.join run41_clear_0 run41_clear_1 rfl rfl
theorem run41_clear_02 : run41.r.part run41.make 0 3 = true :=
  Span.join run41_clear_01 run41_clear_2 rfl rfl
theorem run41_clear : run41.r.part run41.make 0 run41.r.count = true :=
  Span.join run41_clear_02 run41_clear_3 rfl rfl
theorem run42_clear_0 : run42.r.part run42.make 0 3 = true := by decide +kernel
theorem run42_clear_1 : run42.r.part run42.make 3 3 = true := by decide +kernel
theorem run42_clear_2 : run42.r.part run42.make 6 2 = true := by decide +kernel
theorem run42_clear_01 : run42.r.part run42.make 0 6 = true :=
  Span.join run42_clear_0 run42_clear_1 rfl rfl
theorem run42_clear : run42.r.part run42.make 0 run42.r.count = true :=
  Span.join run42_clear_01 run42_clear_2 rfl rfl
theorem run43_clear_0 : run43.r.part run43.make 0 3 = true := by decide +kernel
theorem run43_clear_1 : run43.r.part run43.make 3 3 = true := by decide +kernel
theorem run43_clear_2 : run43.r.part run43.make 6 2 = true := by decide +kernel
theorem run43_clear_01 : run43.r.part run43.make 0 6 = true :=
  Span.join run43_clear_0 run43_clear_1 rfl rfl
theorem run43_clear : run43.r.part run43.make 0 run43.r.count = true :=
  Span.join run43_clear_01 run43_clear_2 rfl rfl
theorem run44_clear_0 : run44.r.part run44.make 0 3 = true := by decide +kernel
theorem run44_clear_1 : run44.r.part run44.make 3 3 = true := by decide +kernel
theorem run44_clear_2 : run44.r.part run44.make 6 2 = true := by decide +kernel
theorem run44_clear_01 : run44.r.part run44.make 0 6 = true :=
  Span.join run44_clear_0 run44_clear_1 rfl rfl
theorem run44_clear : run44.r.part run44.make 0 run44.r.count = true :=
  Span.join run44_clear_01 run44_clear_2 rfl rfl
theorem run45_clear_0 : run45.r.part run45.make 0 5 = true := by decide +kernel
theorem run45_clear_1 : run45.r.part run45.make 5 4 = true := by decide +kernel
theorem run45_clear : run45.r.part run45.make 0 run45.r.count = true :=
  Span.join run45_clear_0 run45_clear_1 rfl rfl
theorem run46_clear_0 : run46.r.part run46.make 0 2 = true := by decide +kernel
theorem run46_clear_1 : run46.r.part run46.make 2 2 = true := by decide +kernel
theorem run46_clear : run46.r.part run46.make 0 run46.r.count = true :=
  Span.join run46_clear_0 run46_clear_1 rfl rfl
theorem run47_clear : run47.r.part run47.make 0 run47.r.count = true := by decide +kernel
theorem run48_clear_0 : run48.r.part run48.make 0 6 = true := by decide +kernel
theorem run48_clear_1 : run48.r.part run48.make 6 6 = true := by decide +kernel
theorem run48_clear_2 : run48.r.part run48.make 12 4 = true := by decide +kernel
theorem run48_clear_01 : run48.r.part run48.make 0 12 = true :=
  Span.join run48_clear_0 run48_clear_1 rfl rfl
theorem run48_clear : run48.r.part run48.make 0 run48.r.count = true :=
  Span.join run48_clear_01 run48_clear_2 rfl rfl
theorem run49_clear : run49.r.part run49.make 0 run49.r.count = true := by decide +kernel
theorem run50_clear_0 : run50.r.part run50.make 0 8 = true := by decide +kernel
theorem run50_clear_1 : run50.r.part run50.make 8 8 = true := by decide +kernel
theorem run50_clear_2 : run50.r.part run50.make 16 8 = true := by decide +kernel
theorem run50_clear_3 : run50.r.part run50.make 24 8 = true := by decide +kernel
theorem run50_clear_01 : run50.r.part run50.make 0 16 = true :=
  Span.join run50_clear_0 run50_clear_1 rfl rfl
theorem run50_clear_02 : run50.r.part run50.make 0 24 = true :=
  Span.join run50_clear_01 run50_clear_2 rfl rfl
theorem run50_clear : run50.r.part run50.make 0 run50.r.count = true :=
  Span.join run50_clear_02 run50_clear_3 rfl rfl
theorem run51_clear_0 : run51.r.part run51.make 0 4 = true := by decide +kernel
theorem run51_clear_1 : run51.r.part run51.make 4 4 = true := by decide +kernel
theorem run51_clear_2 : run51.r.part run51.make 8 4 = true := by decide +kernel
theorem run51_clear_3 : run51.r.part run51.make 12 4 = true := by decide +kernel
theorem run51_clear_01 : run51.r.part run51.make 0 8 = true :=
  Span.join run51_clear_0 run51_clear_1 rfl rfl
theorem run51_clear_02 : run51.r.part run51.make 0 12 = true :=
  Span.join run51_clear_01 run51_clear_2 rfl rfl
theorem run51_clear : run51.r.part run51.make 0 run51.r.count = true :=
  Span.join run51_clear_02 run51_clear_3 rfl rfl
theorem run52_clear : run52.r.part run52.make 0 run52.r.count = true := by decide +kernel

end AsIf.Log1pDiv
