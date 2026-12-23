import AsIf.MathCore.CloglogRuns

/-! The sweeps of the function, part 4. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk315_clear_0 : walk315.r.part (backAt job.inv walk315.r.g walk315.u walk315.r.n 6 6) 0 22 = true := by decide +kernel
theorem walk315_clear_1 : walk315.r.part (backAt job.inv walk315.r.g walk315.u walk315.r.n 6 6) 22 22 = true := by decide +kernel
theorem walk315_clear : walk315.r.part (backAt job.inv walk315.r.g walk315.u walk315.r.n 6 6) 0 walk315.r.count = true :=
  Span.join walk315_clear_0 walk315_clear_1 rfl rfl
theorem walk316_clear : walk316.r.part (backAt job.inv walk316.r.g walk316.u walk316.r.n 5 5) 0 walk316.r.count = true := by decide +kernel
theorem walk317_clear : walk317.r.part (backAt job.inv walk317.r.g walk317.u walk317.r.n 4 4) 0 walk317.r.count = true := by decide +kernel
theorem walk318_clear : walk318.r.part (backAt job.inv walk318.r.g walk318.u walk318.r.n 5 5) 0 walk318.r.count = true := by decide +kernel
theorem walk319_clear_0 : walk319.r.part (backAt job.inv walk319.r.g walk319.u walk319.r.n 6 6) 0 24 = true := by decide +kernel
theorem walk319_clear_1 : walk319.r.part (backAt job.inv walk319.r.g walk319.u walk319.r.n 6 6) 24 23 = true := by decide +kernel
theorem walk319_clear : walk319.r.part (backAt job.inv walk319.r.g walk319.u walk319.r.n 6 6) 0 walk319.r.count = true :=
  Span.join walk319_clear_0 walk319_clear_1 rfl rfl
theorem walk320_clear_0 : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 5 5) 0 20 = true := by decide +kernel
theorem walk320_clear_1 : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 5 5) 20 20 = true := by decide +kernel
theorem walk320_clear_2 : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 5 5) 40 20 = true := by decide +kernel
theorem walk320_clear_3 : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 5 5) 60 20 = true := by decide +kernel
theorem walk320_clear_4 : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 5 5) 80 17 = true := by decide +kernel
theorem walk320_clear_01 : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 5 5) 0 40 = true :=
  Span.join walk320_clear_0 walk320_clear_1 rfl rfl
theorem walk320_clear_02 : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 5 5) 0 60 = true :=
  Span.join walk320_clear_01 walk320_clear_2 rfl rfl
theorem walk320_clear_03 : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 5 5) 0 80 = true :=
  Span.join walk320_clear_02 walk320_clear_3 rfl rfl
theorem walk320_clear : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 5 5) 0 walk320.r.count = true :=
  Span.join walk320_clear_03 walk320_clear_4 rfl rfl
theorem walk321_clear : walk321.r.part (backAt job.inv walk321.r.g walk321.u walk321.r.n 6 6) 0 walk321.r.count = true := by decide +kernel
theorem direct0_clear : direct0.r.part (sizeAt direct0.up direct0.r.n 7 direct0.c direct0.c') 0 direct0.r.count = true := by decide +kernel
theorem direct1_clear : direct1.r.part (sizeAt direct1.up direct1.r.n 7 direct1.c direct1.c') 0 direct1.r.count = true := by decide +kernel
theorem direct2_clear : direct2.r.part (sizeAt direct2.up direct2.r.n 7 direct2.c direct2.c') 0 direct2.r.count = true := by decide +kernel
theorem direct3_clear : direct3.r.part (sizeAt direct3.up direct3.r.n 6 direct3.c direct3.c') 0 direct3.r.count = true := by decide +kernel
theorem direct4_clear : direct4.r.part (sizeAt direct4.up direct4.r.n 6 direct4.c direct4.c') 0 direct4.r.count = true := by decide +kernel
theorem direct5_clear : direct5.r.part (sizeAt direct5.up direct5.r.n 7 direct5.c direct5.c') 0 direct5.r.count = true := by decide +kernel
theorem direct6_clear : direct6.r.part (sizeAt direct6.up direct6.r.n 7 direct6.c direct6.c') 0 direct6.r.count = true := by decide +kernel
theorem direct7_clear : direct7.r.part (sizeAt direct7.up direct7.r.n 7 direct7.c direct7.c') 0 direct7.r.count = true := by decide +kernel
theorem direct8_clear : direct8.r.part (sizeAt direct8.up direct8.r.n 7 direct8.c direct8.c') 0 direct8.r.count = true := by decide +kernel
theorem direct9_clear : direct9.r.part (sizeAt direct9.up direct9.r.n 7 direct9.c direct9.c') 0 direct9.r.count = true := by decide +kernel
theorem direct10_clear : direct10.r.part (sizeAt direct10.up direct10.r.n 7 direct10.c direct10.c') 0 direct10.r.count = true := by decide +kernel
theorem direct11_clear : direct11.r.part (sizeAt direct11.up direct11.r.n 7 direct11.c direct11.c') 0 direct11.r.count = true := by decide +kernel
theorem direct12_clear : direct12.r.part (sizeAt direct12.up direct12.r.n 7 direct12.c direct12.c') 0 direct12.r.count = true := by decide +kernel
theorem direct13_clear : direct13.r.part (sizeAt direct13.up direct13.r.n 7 direct13.c direct13.c') 0 direct13.r.count = true := by decide +kernel
theorem direct14_clear : direct14.r.part (sizeAt direct14.up direct14.r.n 7 direct14.c direct14.c') 0 direct14.r.count = true := by decide +kernel
theorem direct15_clear : direct15.r.part (sizeAt direct15.up direct15.r.n 6 direct15.c direct15.c') 0 direct15.r.count = true := by decide +kernel
theorem direct16_clear : direct16.r.part (sizeAt direct16.up direct16.r.n 6 direct16.c direct16.c') 0 direct16.r.count = true := by decide +kernel
theorem direct17_clear : direct17.r.part (sizeAt direct17.up direct17.r.n 7 direct17.c direct17.c') 0 direct17.r.count = true := by decide +kernel
theorem direct18_clear : direct18.r.part (sizeAt direct18.up direct18.r.n 6 direct18.c direct18.c') 0 direct18.r.count = true := by decide +kernel
theorem direct19_clear : direct19.r.part (sizeAt direct19.up direct19.r.n 6 direct19.c direct19.c') 0 direct19.r.count = true := by decide +kernel
theorem direct20_clear : direct20.r.part (sizeAt direct20.up direct20.r.n 7 direct20.c direct20.c') 0 direct20.r.count = true := by decide +kernel
theorem direct21_clear : direct21.r.part (sizeAt direct21.up direct21.r.n 7 direct21.c direct21.c') 0 direct21.r.count = true := by decide +kernel
theorem direct22_clear : direct22.r.part (sizeAt direct22.up direct22.r.n 6 direct22.c direct22.c') 0 direct22.r.count = true := by decide +kernel
theorem direct23_clear : direct23.r.part (sizeAt direct23.up direct23.r.n 6 direct23.c direct23.c') 0 direct23.r.count = true := by decide +kernel
theorem direct24_clear : direct24.r.part (sizeAt direct24.up direct24.r.n 7 direct24.c direct24.c') 0 direct24.r.count = true := by decide +kernel
theorem direct25_clear : direct25.r.part (sizeAt direct25.up direct25.r.n 7 direct25.c direct25.c') 0 direct25.r.count = true := by decide +kernel
theorem direct26_clear : direct26.r.part (sizeAt direct26.up direct26.r.n 6 direct26.c direct26.c') 0 direct26.r.count = true := by decide +kernel
theorem direct27_clear : direct27.r.part (sizeAt direct27.up direct27.r.n 6 direct27.c direct27.c') 0 direct27.r.count = true := by decide +kernel
theorem direct28_clear : direct28.r.part (sizeAt direct28.up direct28.r.n 6 direct28.c direct28.c') 0 direct28.r.count = true := by decide +kernel
theorem direct29_clear : direct29.r.part (sizeAt direct29.up direct29.r.n 6 direct29.c direct29.c') 0 direct29.r.count = true := by decide +kernel
theorem direct30_clear : direct30.r.part (sizeAt direct30.up direct30.r.n 6 direct30.c direct30.c') 0 direct30.r.count = true := by decide +kernel
theorem direct31_clear : direct31.r.part (sizeAt direct31.up direct31.r.n 6 direct31.c direct31.c') 0 direct31.r.count = true := by decide +kernel
theorem direct32_clear : direct32.r.part (sizeAt direct32.up direct32.r.n 6 direct32.c direct32.c') 0 direct32.r.count = true := by decide +kernel
theorem direct33_clear : direct33.r.part (sizeAt direct33.up direct33.r.n 6 direct33.c direct33.c') 0 direct33.r.count = true := by decide +kernel
theorem direct34_clear : direct34.r.part (sizeAt direct34.up direct34.r.n 6 direct34.c direct34.c') 0 direct34.r.count = true := by decide +kernel
theorem direct35_clear : direct35.r.part (sizeAt direct35.up direct35.r.n 7 direct35.c direct35.c') 0 direct35.r.count = true := by decide +kernel
theorem direct36_clear : direct36.r.part (sizeAt direct36.up direct36.r.n 5 direct36.c direct36.c') 0 direct36.r.count = true := by decide +kernel
theorem direct37_clear : direct37.r.part (sizeAt direct37.up direct37.r.n 6 direct37.c direct37.c') 0 direct37.r.count = true := by decide +kernel
theorem direct38_clear : direct38.r.part (sizeAt direct38.up direct38.r.n 6 direct38.c direct38.c') 0 direct38.r.count = true := by decide +kernel
theorem direct39_clear : direct39.r.part (sizeAt direct39.up direct39.r.n 6 direct39.c direct39.c') 0 direct39.r.count = true := by decide +kernel
theorem direct40_clear : direct40.r.part (sizeAt direct40.up direct40.r.n 6 direct40.c direct40.c') 0 direct40.r.count = true := by decide +kernel
theorem direct41_clear : direct41.r.part (sizeAt direct41.up direct41.r.n 6 direct41.c direct41.c') 0 direct41.r.count = true := by decide +kernel
theorem direct42_clear : direct42.r.part (sizeAt direct42.up direct42.r.n 6 direct42.c direct42.c') 0 direct42.r.count = true := by decide +kernel
theorem direct43_clear : direct43.r.part (sizeAt direct43.up direct43.r.n 5 direct43.c direct43.c') 0 direct43.r.count = true := by decide +kernel
theorem direct44_clear : direct44.r.part (sizeAt direct44.up direct44.r.n 6 direct44.c direct44.c') 0 direct44.r.count = true := by decide +kernel
theorem direct45_clear : direct45.r.part (sizeAt direct45.up direct45.r.n 6 direct45.c direct45.c') 0 direct45.r.count = true := by decide +kernel
theorem direct46_clear : direct46.r.part (sizeAt direct46.up direct46.r.n 6 direct46.c direct46.c') 0 direct46.r.count = true := by decide +kernel
theorem direct47_clear : direct47.r.part (sizeAt direct47.up direct47.r.n 6 direct47.c direct47.c') 0 direct47.r.count = true := by decide +kernel
theorem direct48_clear : direct48.r.part (sizeAt direct48.up direct48.r.n 6 direct48.c direct48.c') 0 direct48.r.count = true := by decide +kernel
theorem direct49_clear : direct49.r.part (sizeAt direct49.up direct49.r.n 6 direct49.c direct49.c') 0 direct49.r.count = true := by decide +kernel
theorem direct50_clear : direct50.r.part (sizeAt direct50.up direct50.r.n 6 direct50.c direct50.c') 0 direct50.r.count = true := by decide +kernel
theorem direct51_clear : direct51.r.part (sizeAt direct51.up direct51.r.n 6 direct51.c direct51.c') 0 direct51.r.count = true := by decide +kernel
theorem direct52_clear : direct52.r.part (sizeAt direct52.up direct52.r.n 6 direct52.c direct52.c') 0 direct52.r.count = true := by decide +kernel
theorem direct53_clear : direct53.r.part (sizeAt direct53.up direct53.r.n 6 direct53.c direct53.c') 0 direct53.r.count = true := by decide +kernel
theorem direct54_clear : direct54.r.part (sizeAt direct54.up direct54.r.n 6 direct54.c direct54.c') 0 direct54.r.count = true := by decide +kernel
theorem direct55_clear : direct55.r.part (sizeAt direct55.up direct55.r.n 6 direct55.c direct55.c') 0 direct55.r.count = true := by decide +kernel
theorem direct56_clear : direct56.r.part (sizeAt direct56.up direct56.r.n 6 direct56.c direct56.c') 0 direct56.r.count = true := by decide +kernel
theorem direct57_clear : direct57.r.part (sizeAt direct57.up direct57.r.n 6 direct57.c direct57.c') 0 direct57.r.count = true := by decide +kernel
theorem direct58_clear : direct58.r.part (sizeAt direct58.up direct58.r.n 5 direct58.c direct58.c') 0 direct58.r.count = true := by decide +kernel
theorem direct59_clear : direct59.r.part (sizeAt direct59.up direct59.r.n 5 direct59.c direct59.c') 0 direct59.r.count = true := by decide +kernel
theorem direct60_clear : direct60.r.part (sizeAt direct60.up direct60.r.n 5 direct60.c direct60.c') 0 direct60.r.count = true := by decide +kernel
theorem direct61_clear : direct61.r.part (sizeAt direct61.up direct61.r.n 5 direct61.c direct61.c') 0 direct61.r.count = true := by decide +kernel
theorem direct62_clear : direct62.r.part (sizeAt direct62.up direct62.r.n 5 direct62.c direct62.c') 0 direct62.r.count = true := by decide +kernel
theorem direct63_clear : direct63.r.part (sizeAt direct63.up direct63.r.n 5 direct63.c direct63.c') 0 direct63.r.count = true := by decide +kernel
theorem direct64_clear : direct64.r.part (sizeAt direct64.up direct64.r.n 5 direct64.c direct64.c') 0 direct64.r.count = true := by decide +kernel
theorem direct65_clear : direct65.r.part (sizeAt direct65.up direct65.r.n 5 direct65.c direct65.c') 0 direct65.r.count = true := by decide +kernel
theorem direct66_clear : direct66.r.part (sizeAt direct66.up direct66.r.n 5 direct66.c direct66.c') 0 direct66.r.count = true := by decide +kernel
theorem direct67_clear : direct67.r.part (sizeAt direct67.up direct67.r.n 5 direct67.c direct67.c') 0 direct67.r.count = true := by decide +kernel
theorem direct68_clear : direct68.r.part (sizeAt direct68.up direct68.r.n 5 direct68.c direct68.c') 0 direct68.r.count = true := by decide +kernel
theorem direct69_clear : direct69.r.part (sizeAt direct69.up direct69.r.n 5 direct69.c direct69.c') 0 direct69.r.count = true := by decide +kernel
theorem direct70_clear : direct70.r.part (sizeAt direct70.up direct70.r.n 5 direct70.c direct70.c') 0 direct70.r.count = true := by decide +kernel
theorem direct71_clear : direct71.r.part (sizeAt direct71.up direct71.r.n 5 direct71.c direct71.c') 0 direct71.r.count = true := by decide +kernel
theorem direct72_clear : direct72.r.part (sizeAt direct72.up direct72.r.n 5 direct72.c direct72.c') 0 direct72.r.count = true := by decide +kernel
theorem direct73_clear : direct73.r.part (sizeAt direct73.up direct73.r.n 5 direct73.c direct73.c') 0 direct73.r.count = true := by decide +kernel
theorem direct74_clear : direct74.r.part (sizeAt direct74.up direct74.r.n 5 direct74.c direct74.c') 0 direct74.r.count = true := by decide +kernel
theorem direct75_clear : direct75.r.part (sizeAt direct75.up direct75.r.n 5 direct75.c direct75.c') 0 direct75.r.count = true := by decide +kernel
theorem direct76_clear : direct76.r.part (sizeAt direct76.up direct76.r.n 5 direct76.c direct76.c') 0 direct76.r.count = true := by decide +kernel
theorem direct77_clear : direct77.r.part (sizeAt direct77.up direct77.r.n 5 direct77.c direct77.c') 0 direct77.r.count = true := by decide +kernel
theorem direct78_clear : direct78.r.part (sizeAt direct78.up direct78.r.n 5 direct78.c direct78.c') 0 direct78.r.count = true := by decide +kernel
theorem direct79_clear : direct79.r.part (sizeAt direct79.up direct79.r.n 5 direct79.c direct79.c') 0 direct79.r.count = true := by decide +kernel
theorem direct80_clear : direct80.r.part (sizeAt direct80.up direct80.r.n 5 direct80.c direct80.c') 0 direct80.r.count = true := by decide +kernel
theorem direct81_clear : direct81.r.part (sizeAt direct81.up direct81.r.n 5 direct81.c direct81.c') 0 direct81.r.count = true := by decide +kernel
theorem direct82_clear : direct82.r.part (sizeAt direct82.up direct82.r.n 5 direct82.c direct82.c') 0 direct82.r.count = true := by decide +kernel
theorem direct83_clear : direct83.r.part (sizeAt direct83.up direct83.r.n 5 direct83.c direct83.c') 0 direct83.r.count = true := by decide +kernel
theorem direct84_clear : direct84.r.part (sizeAt direct84.up direct84.r.n 5 direct84.c direct84.c') 0 direct84.r.count = true := by decide +kernel
theorem direct85_clear : direct85.r.part (sizeAt direct85.up direct85.r.n 5 direct85.c direct85.c') 0 direct85.r.count = true := by decide +kernel
theorem direct86_clear : direct86.r.part (sizeAt direct86.up direct86.r.n 5 direct86.c direct86.c') 0 direct86.r.count = true := by decide +kernel
theorem direct87_clear : direct87.r.part (sizeAt direct87.up direct87.r.n 5 direct87.c direct87.c') 0 direct87.r.count = true := by decide +kernel
theorem direct88_clear : direct88.r.part (sizeAt direct88.up direct88.r.n 5 direct88.c direct88.c') 0 direct88.r.count = true := by decide +kernel
theorem direct89_clear : direct89.r.part (sizeAt direct89.up direct89.r.n 5 direct89.c direct89.c') 0 direct89.r.count = true := by decide +kernel
theorem direct90_clear : direct90.r.part (sizeAt direct90.up direct90.r.n 5 direct90.c direct90.c') 0 direct90.r.count = true := by decide +kernel
theorem direct91_clear : direct91.r.part (sizeAt direct91.up direct91.r.n 5 direct91.c direct91.c') 0 direct91.r.count = true := by decide +kernel
theorem direct92_clear : direct92.r.part (sizeAt direct92.up direct92.r.n 5 direct92.c direct92.c') 0 direct92.r.count = true := by decide +kernel
theorem direct93_clear : direct93.r.part (sizeAt direct93.up direct93.r.n 5 direct93.c direct93.c') 0 direct93.r.count = true := by decide +kernel

end AsIf.Cloglog
