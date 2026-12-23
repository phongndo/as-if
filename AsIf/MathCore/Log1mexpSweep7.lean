import AsIf.MathCore.Log1mexpRuns

/-! The sweeps of the function, part 7. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct43_clear_0 : direct43.r.part (sizeAt direct43.r.n 7 7 direct43.c) 0 5 = true := by decide +kernel
theorem direct43_clear_1 : direct43.r.part (sizeAt direct43.r.n 7 7 direct43.c) 5 5 = true := by decide +kernel
theorem direct43_clear : direct43.r.part (sizeAt direct43.r.n 7 7 direct43.c) 0 direct43.r.count = true :=
  Span.join direct43_clear_0 direct43_clear_1 rfl rfl
theorem direct44_clear : direct44.r.part (sizeAt direct44.r.n 6 6 direct44.c) 0 direct44.r.count = true := by decide +kernel
theorem direct45_clear_0 : direct45.r.part (sizeAt direct45.r.n 7 7 direct45.c) 0 5 = true := by decide +kernel
theorem direct45_clear_1 : direct45.r.part (sizeAt direct45.r.n 7 7 direct45.c) 5 5 = true := by decide +kernel
theorem direct45_clear : direct45.r.part (sizeAt direct45.r.n 7 7 direct45.c) 0 direct45.r.count = true :=
  Span.join direct45_clear_0 direct45_clear_1 rfl rfl
theorem direct46_clear : direct46.r.part (sizeAt direct46.r.n 6 6 direct46.c) 0 direct46.r.count = true := by decide +kernel
theorem direct47_clear_0 : direct47.r.part (sizeAt direct47.r.n 7 7 direct47.c) 0 7 = true := by decide +kernel
theorem direct47_clear_1 : direct47.r.part (sizeAt direct47.r.n 7 7 direct47.c) 7 7 = true := by decide +kernel
theorem direct47_clear_2 : direct47.r.part (sizeAt direct47.r.n 7 7 direct47.c) 14 7 = true := by decide +kernel
theorem direct47_clear_01 : direct47.r.part (sizeAt direct47.r.n 7 7 direct47.c) 0 14 = true :=
  Span.join direct47_clear_0 direct47_clear_1 rfl rfl
theorem direct47_clear : direct47.r.part (sizeAt direct47.r.n 7 7 direct47.c) 0 direct47.r.count = true :=
  Span.join direct47_clear_01 direct47_clear_2 rfl rfl
theorem direct48_clear : direct48.r.part (sizeAt direct48.r.n 6 6 direct48.c) 0 direct48.r.count = true := by decide +kernel
theorem direct49_clear_0 : direct49.r.part (sizeAt direct49.r.n 7 7 direct49.c) 0 6 = true := by decide +kernel
theorem direct49_clear_1 : direct49.r.part (sizeAt direct49.r.n 7 7 direct49.c) 6 6 = true := by decide +kernel
theorem direct49_clear : direct49.r.part (sizeAt direct49.r.n 7 7 direct49.c) 0 direct49.r.count = true :=
  Span.join direct49_clear_0 direct49_clear_1 rfl rfl
theorem direct50_clear : direct50.r.part (sizeAt direct50.r.n 8 8 direct50.c) 0 direct50.r.count = true := by decide +kernel
theorem direct51_clear : direct51.r.part (sizeAt direct51.r.n 6 6 direct51.c) 0 direct51.r.count = true := by decide +kernel
theorem direct52_clear : direct52.r.part (sizeAt direct52.r.n 6 6 direct52.c) 0 direct52.r.count = true := by decide +kernel
theorem direct53_clear : direct53.r.part (sizeAt direct53.r.n 7 7 direct53.c) 0 direct53.r.count = true := by decide +kernel
theorem direct54_clear : direct54.r.part (sizeAt direct54.r.n 8 8 direct54.c) 0 direct54.r.count = true := by decide +kernel
theorem direct55_clear : direct55.r.part (sizeAt direct55.r.n 7 7 direct55.c) 0 direct55.r.count = true := by decide +kernel
theorem direct56_clear : direct56.r.part (sizeAt direct56.r.n 6 6 direct56.c) 0 direct56.r.count = true := by decide +kernel
theorem direct57_clear : direct57.r.part (sizeAt direct57.r.n 6 6 direct57.c) 0 direct57.r.count = true := by decide +kernel
theorem direct58_clear : direct58.r.part (sizeAt direct58.r.n 8 8 direct58.c) 0 direct58.r.count = true := by decide +kernel
theorem direct59_clear : direct59.r.part (sizeAt direct59.r.n 6 6 direct59.c) 0 direct59.r.count = true := by decide +kernel
theorem direct60_clear : direct60.r.part (sizeAt direct60.r.n 6 6 direct60.c) 0 direct60.r.count = true := by decide +kernel
theorem direct61_clear : direct61.r.part (sizeAt direct61.r.n 7 7 direct61.c) 0 direct61.r.count = true := by decide +kernel
theorem direct62_clear_0 : direct62.r.part (sizeAt direct62.r.n 8 8 direct62.c) 0 8 = true := by decide +kernel
theorem direct62_clear_1 : direct62.r.part (sizeAt direct62.r.n 8 8 direct62.c) 8 7 = true := by decide +kernel
theorem direct62_clear : direct62.r.part (sizeAt direct62.r.n 8 8 direct62.c) 0 direct62.r.count = true :=
  Span.join direct62_clear_0 direct62_clear_1 rfl rfl
theorem direct63_clear : direct63.r.part (sizeAt direct63.r.n 7 7 direct63.c) 0 direct63.r.count = true := by decide +kernel
theorem direct64_clear : direct64.r.part (sizeAt direct64.r.n 6 6 direct64.c) 0 direct64.r.count = true := by decide +kernel
theorem direct65_clear : direct65.r.part (sizeAt direct65.r.n 6 6 direct65.c) 0 direct65.r.count = true := by decide +kernel
theorem direct66_clear_0 : direct66.r.part (sizeAt direct66.r.n 8 8 direct66.c) 0 5 = true := by decide +kernel
theorem direct66_clear_1 : direct66.r.part (sizeAt direct66.r.n 8 8 direct66.c) 5 5 = true := by decide +kernel
theorem direct66_clear : direct66.r.part (sizeAt direct66.r.n 8 8 direct66.c) 0 direct66.r.count = true :=
  Span.join direct66_clear_0 direct66_clear_1 rfl rfl
theorem direct67_clear : direct67.r.part (sizeAt direct67.r.n 7 7 direct67.c) 0 direct67.r.count = true := by decide +kernel
theorem direct68_clear : direct68.r.part (sizeAt direct68.r.n 8 8 direct68.c) 0 direct68.r.count = true := by decide +kernel
theorem direct69_clear : direct69.r.part (sizeAt direct69.r.n 7 7 direct69.c) 0 direct69.r.count = true := by decide +kernel
theorem direct70_clear : direct70.r.part (sizeAt direct70.r.n 8 8 direct70.c) 0 direct70.r.count = true := by decide +kernel
theorem direct71_clear : direct71.r.part (sizeAt direct71.r.n 7 7 direct71.c) 0 direct71.r.count = true := by decide +kernel
theorem direct72_clear : direct72.r.part (sizeAt direct72.r.n 8 8 direct72.c) 0 direct72.r.count = true := by decide +kernel
theorem direct73_clear : direct73.r.part (sizeAt direct73.r.n 7 7 direct73.c) 0 direct73.r.count = true := by decide +kernel
theorem direct74_clear : direct74.r.part (sizeAt direct74.r.n 6 6 direct74.c) 0 direct74.r.count = true := by decide +kernel
theorem direct75_clear : direct75.r.part (sizeAt direct75.r.n 6 6 direct75.c) 0 direct75.r.count = true := by decide +kernel
theorem direct76_clear : direct76.r.part (sizeAt direct76.r.n 8 8 direct76.c) 0 direct76.r.count = true := by decide +kernel
theorem direct77_clear : direct77.r.part (sizeAt direct77.r.n 8 8 direct77.c) 0 direct77.r.count = true := by decide +kernel
theorem direct78_clear : direct78.r.part (sizeAt direct78.r.n 6 6 direct78.c) 0 direct78.r.count = true := by decide +kernel
theorem direct79_clear : direct79.r.part (sizeAt direct79.r.n 6 6 direct79.c) 0 direct79.r.count = true := by decide +kernel
theorem direct80_clear : direct80.r.part (sizeAt direct80.r.n 7 7 direct80.c) 0 direct80.r.count = true := by decide +kernel
theorem direct81_clear : direct81.r.part (sizeAt direct81.r.n 8 8 direct81.c) 0 direct81.r.count = true := by decide +kernel
theorem direct82_clear : direct82.r.part (sizeAt direct82.r.n 7 7 direct82.c) 0 direct82.r.count = true := by decide +kernel
theorem direct83_clear_0 : direct83.r.part (sizeAt direct83.r.n 8 8 direct83.c) 0 7 = true := by decide +kernel
theorem direct83_clear_1 : direct83.r.part (sizeAt direct83.r.n 8 8 direct83.c) 7 7 = true := by decide +kernel
theorem direct83_clear_2 : direct83.r.part (sizeAt direct83.r.n 8 8 direct83.c) 14 7 = true := by decide +kernel
theorem direct83_clear_01 : direct83.r.part (sizeAt direct83.r.n 8 8 direct83.c) 0 14 = true :=
  Span.join direct83_clear_0 direct83_clear_1 rfl rfl
theorem direct83_clear : direct83.r.part (sizeAt direct83.r.n 8 8 direct83.c) 0 direct83.r.count = true :=
  Span.join direct83_clear_01 direct83_clear_2 rfl rfl
theorem direct84_clear : direct84.r.part (sizeAt direct84.r.n 7 7 direct84.c) 0 direct84.r.count = true := by decide +kernel
theorem direct85_clear_0 : direct85.r.part (sizeAt direct85.r.n 8 8 direct85.c) 0 9 = true := by decide +kernel
theorem direct85_clear_1 : direct85.r.part (sizeAt direct85.r.n 8 8 direct85.c) 9 9 = true := by decide +kernel
theorem direct85_clear_2 : direct85.r.part (sizeAt direct85.r.n 8 8 direct85.c) 18 9 = true := by decide +kernel
theorem direct85_clear_3 : direct85.r.part (sizeAt direct85.r.n 8 8 direct85.c) 27 7 = true := by decide +kernel
theorem direct85_clear_01 : direct85.r.part (sizeAt direct85.r.n 8 8 direct85.c) 0 18 = true :=
  Span.join direct85_clear_0 direct85_clear_1 rfl rfl
theorem direct85_clear_02 : direct85.r.part (sizeAt direct85.r.n 8 8 direct85.c) 0 27 = true :=
  Span.join direct85_clear_01 direct85_clear_2 rfl rfl
theorem direct85_clear : direct85.r.part (sizeAt direct85.r.n 8 8 direct85.c) 0 direct85.r.count = true :=
  Span.join direct85_clear_02 direct85_clear_3 rfl rfl
theorem direct86_clear : direct86.r.part (sizeAt direct86.r.n 8 8 direct86.c) 0 direct86.r.count = true := by decide +kernel
theorem direct87_clear : direct87.r.part (sizeAt direct87.r.n 7 7 direct87.c) 0 direct87.r.count = true := by decide +kernel
theorem direct88_clear : direct88.r.part (sizeAt direct88.r.n 8 8 direct88.c) 0 direct88.r.count = true := by decide +kernel
theorem direct89_clear : direct89.r.part (sizeAt direct89.r.n 6 6 direct89.c) 0 direct89.r.count = true := by decide +kernel
theorem direct90_clear : direct90.r.part (sizeAt direct90.r.n 7 7 direct90.c) 0 direct90.r.count = true := by decide +kernel
theorem direct91_clear_0 : direct91.r.part (sizeAt direct91.r.n 8 8 direct91.c) 0 7 = true := by decide +kernel
theorem direct91_clear_1 : direct91.r.part (sizeAt direct91.r.n 8 8 direct91.c) 7 7 = true := by decide +kernel
theorem direct91_clear_2 : direct91.r.part (sizeAt direct91.r.n 8 8 direct91.c) 14 7 = true := by decide +kernel
theorem direct91_clear_01 : direct91.r.part (sizeAt direct91.r.n 8 8 direct91.c) 0 14 = true :=
  Span.join direct91_clear_0 direct91_clear_1 rfl rfl
theorem direct91_clear : direct91.r.part (sizeAt direct91.r.n 8 8 direct91.c) 0 direct91.r.count = true :=
  Span.join direct91_clear_01 direct91_clear_2 rfl rfl
theorem direct92_clear : direct92.r.part (sizeAt direct92.r.n 7 7 direct92.c) 0 direct92.r.count = true := by decide +kernel
theorem direct93_clear_0 : direct93.r.part (sizeAt direct93.r.n 8 8 direct93.c) 0 8 = true := by decide +kernel
theorem direct93_clear_1 : direct93.r.part (sizeAt direct93.r.n 8 8 direct93.c) 8 7 = true := by decide +kernel
theorem direct93_clear : direct93.r.part (sizeAt direct93.r.n 8 8 direct93.c) 0 direct93.r.count = true :=
  Span.join direct93_clear_0 direct93_clear_1 rfl rfl

end AsIf.Log1mexp
