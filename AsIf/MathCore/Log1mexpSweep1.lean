import AsIf.MathCore.Log1mexpRuns

/-! The sweeps of the function, part 1. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk0_clear_0 : walk0.r.part (backAt job.inv walk0.r.g walk0.u walk0.r.n 9 9) 0 23 = true := by decide +kernel
theorem walk0_clear_1 : walk0.r.part (backAt job.inv walk0.r.g walk0.u walk0.r.n 9 9) 23 23 = true := by decide +kernel
theorem walk0_clear_2 : walk0.r.part (backAt job.inv walk0.r.g walk0.u walk0.r.n 9 9) 46 22 = true := by decide +kernel
theorem walk0_clear_01 : walk0.r.part (backAt job.inv walk0.r.g walk0.u walk0.r.n 9 9) 0 46 = true :=
  Span.join walk0_clear_0 walk0_clear_1 rfl rfl
theorem walk0_clear : walk0.r.part (backAt job.inv walk0.r.g walk0.u walk0.r.n 9 9) 0 walk0.r.count = true :=
  Span.join walk0_clear_01 walk0_clear_2 rfl rfl
theorem walk1_clear : walk1.r.part (backAt job.inv walk1.r.g walk1.u walk1.r.n 9 9) 0 walk1.r.count = true := by decide +kernel
theorem walk2_clear : walk2.r.part (backAt job.inv walk2.r.g walk2.u walk2.r.n 7 7) 0 walk2.r.count = true := by decide +kernel
theorem walk3_clear : walk3.r.part (backAt job.inv walk3.r.g walk3.u walk3.r.n 7 7) 0 walk3.r.count = true := by decide +kernel
theorem walk4_clear : walk4.r.part (backAt job.inv walk4.r.g walk4.u walk4.r.n 9 9) 0 walk4.r.count = true := by decide +kernel
theorem walk5_clear : walk5.r.part (backAt job.inv walk5.r.g walk5.u walk5.r.n 7 7) 0 walk5.r.count = true := by decide +kernel
theorem walk6_clear : walk6.r.part (backAt job.inv walk6.r.g walk6.u walk6.r.n 7 7) 0 walk6.r.count = true := by decide +kernel
theorem walk7_clear : walk7.r.part (backAt job.inv walk7.r.g walk7.u walk7.r.n 6 6) 0 walk7.r.count = true := by decide +kernel
theorem walk8_clear : walk8.r.part (backAt job.inv walk8.r.g walk8.u walk8.r.n 5 5) 0 walk8.r.count = true := by decide +kernel
theorem walk9_clear : walk9.r.part (backAt job.inv walk9.r.g walk9.u walk9.r.n 7 7) 0 walk9.r.count = true := by decide +kernel
theorem walk10_clear : walk10.r.part (backAt job.inv walk10.r.g walk10.u walk10.r.n 9 9) 0 walk10.r.count = true := by decide +kernel
theorem walk11_clear : walk11.r.part (backAt job.inv walk11.r.g walk11.u walk11.r.n 7 7) 0 walk11.r.count = true := by decide +kernel
theorem walk12_clear : walk12.r.part (backAt job.inv walk12.r.g walk12.u walk12.r.n 9 9) 0 walk12.r.count = true := by decide +kernel
theorem walk13_clear : walk13.r.part (backAt job.inv walk13.r.g walk13.u walk13.r.n 7 7) 0 walk13.r.count = true := by decide +kernel
theorem walk14_clear : walk14.r.part (backAt job.inv walk14.r.g walk14.u walk14.r.n 9 9) 0 walk14.r.count = true := by decide +kernel
theorem walk15_clear : walk15.r.part (backAt job.inv walk15.r.g walk15.u walk15.r.n 6 6) 0 walk15.r.count = true := by decide +kernel
theorem walk16_clear : walk16.r.part (backAt job.inv walk16.r.g walk16.u walk16.r.n 7 7) 0 walk16.r.count = true := by decide +kernel
theorem walk17_clear : walk17.r.part (backAt job.inv walk17.r.g walk17.u walk17.r.n 9 9) 0 walk17.r.count = true := by decide +kernel
theorem walk18_clear : walk18.r.part (backAt job.inv walk18.r.g walk18.u walk18.r.n 7 7) 0 walk18.r.count = true := by decide +kernel
theorem walk19_clear : walk19.r.part (backAt job.inv walk19.r.g walk19.u walk19.r.n 7 7) 0 walk19.r.count = true := by decide +kernel
theorem walk20_clear : walk20.r.part (backAt job.inv walk20.r.g walk20.u walk20.r.n 9 9) 0 walk20.r.count = true := by decide +kernel
theorem walk21_clear : walk21.r.part (backAt job.inv walk21.r.g walk21.u walk21.r.n 7 7) 0 walk21.r.count = true := by decide +kernel
theorem walk22_clear : walk22.r.part (backAt job.inv walk22.r.g walk22.u walk22.r.n 7 7) 0 walk22.r.count = true := by decide +kernel
theorem walk23_clear : walk23.r.part (backAt job.inv walk23.r.g walk23.u walk23.r.n 9 9) 0 walk23.r.count = true := by decide +kernel
theorem walk24_clear : walk24.r.part (backAt job.inv walk24.r.g walk24.u walk24.r.n 7 7) 0 walk24.r.count = true := by decide +kernel
theorem walk25_clear : walk25.r.part (backAt job.inv walk25.r.g walk25.u walk25.r.n 5 5) 0 walk25.r.count = true := by decide +kernel
theorem walk26_clear : walk26.r.part (backAt job.inv walk26.r.g walk26.u walk26.r.n 5 5) 0 walk26.r.count = true := by decide +kernel
theorem walk27_clear : walk27.r.part (backAt job.inv walk27.r.g walk27.u walk27.r.n 4 4) 0 walk27.r.count = true := by decide +kernel
theorem walk28_clear : walk28.r.part (backAt job.inv walk28.r.g walk28.u walk28.r.n 6 6) 0 walk28.r.count = true := by decide +kernel
theorem walk29_clear : walk29.r.part (backAt job.inv walk29.r.g walk29.u walk29.r.n 7 7) 0 walk29.r.count = true := by decide +kernel
theorem walk30_clear : walk30.r.part (backAt job.inv walk30.r.g walk30.u walk30.r.n 9 9) 0 walk30.r.count = true := by decide +kernel
theorem walk31_clear : walk31.r.part (backAt job.inv walk31.r.g walk31.u walk31.r.n 7 7) 0 walk31.r.count = true := by decide +kernel
theorem walk32_clear : walk32.r.part (backAt job.inv walk32.r.g walk32.u walk32.r.n 6 6) 0 walk32.r.count = true := by decide +kernel
theorem walk33_clear : walk33.r.part (backAt job.inv walk33.r.g walk33.u walk33.r.n 5 5) 0 walk33.r.count = true := by decide +kernel
theorem walk34_clear : walk34.r.part (backAt job.inv walk34.r.g walk34.u walk34.r.n 5 5) 0 walk34.r.count = true := by decide +kernel
theorem walk35_clear : walk35.r.part (backAt job.inv walk35.r.g walk35.u walk35.r.n 7 7) 0 walk35.r.count = true := by decide +kernel
theorem walk36_clear : walk36.r.part (backAt job.inv walk36.r.g walk36.u walk36.r.n 9 9) 0 walk36.r.count = true := by decide +kernel
theorem walk37_clear : walk37.r.part (backAt job.inv walk37.r.g walk37.u walk37.r.n 6 6) 0 walk37.r.count = true := by decide +kernel
theorem walk38_clear : walk38.r.part (backAt job.inv walk38.r.g walk38.u walk38.r.n 5 5) 0 walk38.r.count = true := by decide +kernel
theorem walk39_clear : walk39.r.part (backAt job.inv walk39.r.g walk39.u walk39.r.n 7 7) 0 walk39.r.count = true := by decide +kernel
theorem walk40_clear : walk40.r.part (backAt job.inv walk40.r.g walk40.u walk40.r.n 9 9) 0 walk40.r.count = true := by decide +kernel
theorem walk41_clear : walk41.r.part (backAt job.inv walk41.r.g walk41.u walk41.r.n 7 7) 0 walk41.r.count = true := by decide +kernel
theorem walk42_clear : walk42.r.part (backAt job.inv walk42.r.g walk42.u walk42.r.n 7 7) 0 walk42.r.count = true := by decide +kernel
theorem walk43_clear : walk43.r.part (backAt job.inv walk43.r.g walk43.u walk43.r.n 6 6) 0 walk43.r.count = true := by decide +kernel
theorem walk44_clear : walk44.r.part (backAt job.inv walk44.r.g walk44.u walk44.r.n 5 5) 0 walk44.r.count = true := by decide +kernel
theorem walk45_clear : walk45.r.part (backAt job.inv walk45.r.g walk45.u walk45.r.n 4 4) 0 walk45.r.count = true := by decide +kernel
theorem walk46_clear : walk46.r.part (backAt job.inv walk46.r.g walk46.u walk46.r.n 9 9) 0 walk46.r.count = true := by decide +kernel
theorem walk47_clear : walk47.r.part (backAt job.inv walk47.r.g walk47.u walk47.r.n 7 7) 0 walk47.r.count = true := by decide +kernel
theorem walk48_clear : walk48.r.part (backAt job.inv walk48.r.g walk48.u walk48.r.n 7 7) 0 walk48.r.count = true := by decide +kernel
theorem walk49_clear : walk49.r.part (backAt job.inv walk49.r.g walk49.u walk49.r.n 9 9) 0 walk49.r.count = true := by decide +kernel
theorem walk50_clear : walk50.r.part (backAt job.inv walk50.r.g walk50.u walk50.r.n 7 7) 0 walk50.r.count = true := by decide +kernel
theorem walk51_clear : walk51.r.part (backAt job.inv walk51.r.g walk51.u walk51.r.n 9 9) 0 walk51.r.count = true := by decide +kernel
theorem walk52_clear : walk52.r.part (backAt job.inv walk52.r.g walk52.u walk52.r.n 7 7) 0 walk52.r.count = true := by decide +kernel
theorem walk53_clear : walk53.r.part (backAt job.inv walk53.r.g walk53.u walk53.r.n 7 7) 0 walk53.r.count = true := by decide +kernel
theorem walk54_clear : walk54.r.part (backAt job.inv walk54.r.g walk54.u walk54.r.n 9 9) 0 walk54.r.count = true := by decide +kernel
theorem walk55_clear : walk55.r.part (backAt job.inv walk55.r.g walk55.u walk55.r.n 7 7) 0 walk55.r.count = true := by decide +kernel
theorem walk56_clear : walk56.r.part (backAt job.inv walk56.r.g walk56.u walk56.r.n 9 9) 0 walk56.r.count = true := by decide +kernel
theorem walk57_clear : walk57.r.part (backAt job.inv walk57.r.g walk57.u walk57.r.n 7 7) 0 walk57.r.count = true := by decide +kernel
theorem walk58_clear : walk58.r.part (backAt job.inv walk58.r.g walk58.u walk58.r.n 7 7) 0 walk58.r.count = true := by decide +kernel
theorem walk59_clear : walk59.r.part (backAt job.inv walk59.r.g walk59.u walk59.r.n 9 9) 0 walk59.r.count = true := by decide +kernel
theorem walk60_clear : walk60.r.part (backAt job.inv walk60.r.g walk60.u walk60.r.n 7 7) 0 walk60.r.count = true := by decide +kernel
theorem walk61_clear : walk61.r.part (backAt job.inv walk61.r.g walk61.u walk61.r.n 6 6) 0 walk61.r.count = true := by decide +kernel
theorem walk62_clear : walk62.r.part (backAt job.inv walk62.r.g walk62.u walk62.r.n 7 7) 0 walk62.r.count = true := by decide +kernel
theorem walk63_clear : walk63.r.part (backAt job.inv walk63.r.g walk63.u walk63.r.n 9 9) 0 walk63.r.count = true := by decide +kernel
theorem walk64_clear : walk64.r.part (backAt job.inv walk64.r.g walk64.u walk64.r.n 7 7) 0 walk64.r.count = true := by decide +kernel
theorem walk65_clear : walk65.r.part (backAt job.inv walk65.r.g walk65.u walk65.r.n 7 7) 0 walk65.r.count = true := by decide +kernel
theorem walk66_clear : walk66.r.part (backAt job.inv walk66.r.g walk66.u walk66.r.n 9 9) 0 walk66.r.count = true := by decide +kernel
theorem walk67_clear : walk67.r.part (backAt job.inv walk67.r.g walk67.u walk67.r.n 6 6) 0 walk67.r.count = true := by decide +kernel
theorem walk68_clear : walk68.r.part (backAt job.inv walk68.r.g walk68.u walk68.r.n 7 7) 0 walk68.r.count = true := by decide +kernel
theorem walk69_clear : walk69.r.part (backAt job.inv walk69.r.g walk69.u walk69.r.n 7 7) 0 walk69.r.count = true := by decide +kernel
theorem walk70_clear : walk70.r.part (backAt job.inv walk70.r.g walk70.u walk70.r.n 9 9) 0 walk70.r.count = true := by decide +kernel
theorem walk71_clear : walk71.r.part (backAt job.inv walk71.r.g walk71.u walk71.r.n 7 7) 0 walk71.r.count = true := by decide +kernel
theorem walk72_clear : walk72.r.part (backAt job.inv walk72.r.g walk72.u walk72.r.n 7 7) 0 walk72.r.count = true := by decide +kernel
theorem walk73_clear : walk73.r.part (backAt job.inv walk73.r.g walk73.u walk73.r.n 9 9) 0 walk73.r.count = true := by decide +kernel
theorem walk74_clear : walk74.r.part (backAt job.inv walk74.r.g walk74.u walk74.r.n 7 7) 0 walk74.r.count = true := by decide +kernel
theorem walk75_clear : walk75.r.part (backAt job.inv walk75.r.g walk75.u walk75.r.n 9 9) 0 walk75.r.count = true := by decide +kernel
theorem walk76_clear : walk76.r.part (backAt job.inv walk76.r.g walk76.u walk76.r.n 7 7) 0 walk76.r.count = true := by decide +kernel
theorem walk77_clear : walk77.r.part (backAt job.inv walk77.r.g walk77.u walk77.r.n 9 9) 0 walk77.r.count = true := by decide +kernel
theorem walk78_clear : walk78.r.part (backAt job.inv walk78.r.g walk78.u walk78.r.n 7 7) 0 walk78.r.count = true := by decide +kernel
theorem walk79_clear : walk79.r.part (backAt job.inv walk79.r.g walk79.u walk79.r.n 7 7) 0 walk79.r.count = true := by decide +kernel
theorem walk80_clear : walk80.r.part (backAt job.inv walk80.r.g walk80.u walk80.r.n 9 9) 0 walk80.r.count = true := by decide +kernel
theorem walk81_clear : walk81.r.part (backAt job.inv walk81.r.g walk81.u walk81.r.n 5 5) 0 walk81.r.count = true := by decide +kernel
theorem walk82_clear : walk82.r.part (backAt job.inv walk82.r.g walk82.u walk82.r.n 7 7) 0 walk82.r.count = true := by decide +kernel
theorem walk83_clear : walk83.r.part (backAt job.inv walk83.r.g walk83.u walk83.r.n 9 9) 0 walk83.r.count = true := by decide +kernel
theorem walk84_clear : walk84.r.part (backAt job.inv walk84.r.g walk84.u walk84.r.n 8 8) 0 walk84.r.count = true := by decide +kernel
theorem walk85_clear : walk85.r.part (backAt job.inv walk85.r.g walk85.u walk85.r.n 6 6) 0 walk85.r.count = true := by decide +kernel
theorem walk86_clear : walk86.r.part (backAt job.inv walk86.r.g walk86.u walk86.r.n 5 5) 0 walk86.r.count = true := by decide +kernel
theorem walk87_clear : walk87.r.part (backAt job.inv walk87.r.g walk87.u walk87.r.n 5 5) 0 walk87.r.count = true := by decide +kernel
theorem walk88_clear : walk88.r.part (backAt job.inv walk88.r.g walk88.u walk88.r.n 9 9) 0 walk88.r.count = true := by decide +kernel
theorem walk89_clear : walk89.r.part (backAt job.inv walk89.r.g walk89.u walk89.r.n 5 5) 0 walk89.r.count = true := by decide +kernel
theorem walk90_clear : walk90.r.part (backAt job.inv walk90.r.g walk90.u walk90.r.n 6 6) 0 walk90.r.count = true := by decide +kernel
theorem walk91_clear : walk91.r.part (backAt job.inv walk91.r.g walk91.u walk91.r.n 7 7) 0 walk91.r.count = true := by decide +kernel
theorem walk92_clear : walk92.r.part (backAt job.inv walk92.r.g walk92.u walk92.r.n 9 9) 0 walk92.r.count = true := by decide +kernel
theorem walk93_clear : walk93.r.part (backAt job.inv walk93.r.g walk93.u walk93.r.n 7 7) 0 walk93.r.count = true := by decide +kernel
theorem walk94_clear : walk94.r.part (backAt job.inv walk94.r.g walk94.u walk94.r.n 5 5) 0 walk94.r.count = true := by decide +kernel
theorem walk95_clear : walk95.r.part (backAt job.inv walk95.r.g walk95.u walk95.r.n 6 6) 0 walk95.r.count = true := by decide +kernel
theorem walk96_clear : walk96.r.part (backAt job.inv walk96.r.g walk96.u walk96.r.n 8 8) 0 walk96.r.count = true := by decide +kernel
theorem walk97_clear : walk97.r.part (backAt job.inv walk97.r.g walk97.u walk97.r.n 9 9) 0 walk97.r.count = true := by decide +kernel
theorem walk98_clear : walk98.r.part (backAt job.inv walk98.r.g walk98.u walk98.r.n 8 8) 0 walk98.r.count = true := by decide +kernel
theorem walk99_clear : walk99.r.part (backAt job.inv walk99.r.g walk99.u walk99.r.n 9 9) 0 walk99.r.count = true := by decide +kernel
theorem walk100_clear : walk100.r.part (backAt job.inv walk100.r.g walk100.u walk100.r.n 8 8) 0 walk100.r.count = true := by decide +kernel
theorem walk101_clear : walk101.r.part (backAt job.inv walk101.r.g walk101.u walk101.r.n 7 7) 0 walk101.r.count = true := by decide +kernel
theorem walk102_clear : walk102.r.part (backAt job.inv walk102.r.g walk102.u walk102.r.n 9 9) 0 walk102.r.count = true := by decide +kernel
theorem walk103_clear : walk103.r.part (backAt job.inv walk103.r.g walk103.u walk103.r.n 8 8) 0 walk103.r.count = true := by decide +kernel
theorem walk104_clear : walk104.r.part (backAt job.inv walk104.r.g walk104.u walk104.r.n 7 7) 0 walk104.r.count = true := by decide +kernel
theorem walk105_clear : walk105.r.part (backAt job.inv walk105.r.g walk105.u walk105.r.n 9 9) 0 walk105.r.count = true := by decide +kernel
theorem walk106_clear : walk106.r.part (backAt job.inv walk106.r.g walk106.u walk106.r.n 8 8) 0 walk106.r.count = true := by decide +kernel
theorem walk107_clear : walk107.r.part (backAt job.inv walk107.r.g walk107.u walk107.r.n 9 9) 0 walk107.r.count = true := by decide +kernel
theorem walk108_clear : walk108.r.part (backAt job.inv walk108.r.g walk108.u walk108.r.n 8 8) 0 walk108.r.count = true := by decide +kernel
theorem walk109_clear : walk109.r.part (backAt job.inv walk109.r.g walk109.u walk109.r.n 7 7) 0 walk109.r.count = true := by decide +kernel
theorem walk110_clear : walk110.r.part (backAt job.inv walk110.r.g walk110.u walk110.r.n 6 6) 0 walk110.r.count = true := by decide +kernel
theorem walk111_clear : walk111.r.part (backAt job.inv walk111.r.g walk111.u walk111.r.n 8 8) 0 walk111.r.count = true := by decide +kernel
theorem walk112_clear : walk112.r.part (backAt job.inv walk112.r.g walk112.u walk112.r.n 9 9) 0 walk112.r.count = true := by decide +kernel
theorem walk113_clear : walk113.r.part (backAt job.inv walk113.r.g walk113.u walk113.r.n 5 5) 0 walk113.r.count = true := by decide +kernel
theorem walk114_clear : walk114.r.part (backAt job.inv walk114.r.g walk114.u walk114.r.n 8 8) 0 walk114.r.count = true := by decide +kernel
theorem walk115_clear : walk115.r.part (backAt job.inv walk115.r.g walk115.u walk115.r.n 6 6) 0 walk115.r.count = true := by decide +kernel
theorem walk116_clear : walk116.r.part (backAt job.inv walk116.r.g walk116.u walk116.r.n 7 7) 0 walk116.r.count = true := by decide +kernel
theorem walk117_clear : walk117.r.part (backAt job.inv walk117.r.g walk117.u walk117.r.n 8 8) 0 walk117.r.count = true := by decide +kernel
theorem walk118_clear : walk118.r.part (backAt job.inv walk118.r.g walk118.u walk118.r.n 7 7) 0 walk118.r.count = true := by decide +kernel
theorem walk119_clear : walk119.r.part (backAt job.inv walk119.r.g walk119.u walk119.r.n 6 6) 0 walk119.r.count = true := by decide +kernel
theorem walk120_clear : walk120.r.part (backAt job.inv walk120.r.g walk120.u walk120.r.n 5 5) 0 walk120.r.count = true := by decide +kernel
theorem walk121_clear : walk121.r.part (backAt job.inv walk121.r.g walk121.u walk121.r.n 8 8) 0 walk121.r.count = true := by decide +kernel
theorem walk122_clear : walk122.r.part (backAt job.inv walk122.r.g walk122.u walk122.r.n 6 6) 0 walk122.r.count = true := by decide +kernel
theorem walk123_clear : walk123.r.part (backAt job.inv walk123.r.g walk123.u walk123.r.n 5 5) 0 walk123.r.count = true := by decide +kernel
theorem walk124_clear : walk124.r.part (backAt job.inv walk124.r.g walk124.u walk124.r.n 7 7) 0 walk124.r.count = true := by decide +kernel
theorem walk125_clear : walk125.r.part (backAt job.inv walk125.r.g walk125.u walk125.r.n 8 8) 0 walk125.r.count = true := by decide +kernel
theorem walk126_clear : walk126.r.part (backAt job.inv walk126.r.g walk126.u walk126.r.n 7 7) 0 walk126.r.count = true := by decide +kernel
theorem walk127_clear : walk127.r.part (backAt job.inv walk127.r.g walk127.u walk127.r.n 8 8) 0 walk127.r.count = true := by decide +kernel
theorem walk128_clear : walk128.r.part (backAt job.inv walk128.r.g walk128.u walk128.r.n 7 7) 0 walk128.r.count = true := by decide +kernel
theorem walk129_clear : walk129.r.part (backAt job.inv walk129.r.g walk129.u walk129.r.n 6 6) 0 walk129.r.count = true := by decide +kernel
theorem walk130_clear : walk130.r.part (backAt job.inv walk130.r.g walk130.u walk130.r.n 8 8) 0 walk130.r.count = true := by decide +kernel
theorem walk131_clear : walk131.r.part (backAt job.inv walk131.r.g walk131.u walk131.r.n 6 6) 0 walk131.r.count = true := by decide +kernel
theorem walk132_clear : walk132.r.part (backAt job.inv walk132.r.g walk132.u walk132.r.n 7 7) 0 walk132.r.count = true := by decide +kernel
theorem walk133_clear : walk133.r.part (backAt job.inv walk133.r.g walk133.u walk133.r.n 8 8) 0 walk133.r.count = true := by decide +kernel
theorem walk134_clear : walk134.r.part (backAt job.inv walk134.r.g walk134.u walk134.r.n 7 7) 0 walk134.r.count = true := by decide +kernel
theorem walk135_clear : walk135.r.part (backAt job.inv walk135.r.g walk135.u walk135.r.n 8 8) 0 walk135.r.count = true := by decide +kernel
theorem walk136_clear : walk136.r.part (backAt job.inv walk136.r.g walk136.u walk136.r.n 6 6) 0 walk136.r.count = true := by decide +kernel
theorem walk137_clear : walk137.r.part (backAt job.inv walk137.r.g walk137.u walk137.r.n 7 7) 0 walk137.r.count = true := by decide +kernel
theorem walk138_clear : walk138.r.part (backAt job.inv walk138.r.g walk138.u walk138.r.n 8 8) 0 walk138.r.count = true := by decide +kernel
theorem walk139_clear : walk139.r.part (backAt job.inv walk139.r.g walk139.u walk139.r.n 8 8) 0 walk139.r.count = true := by decide +kernel
theorem walk140_clear : walk140.r.part (backAt job.inv walk140.r.g walk140.u walk140.r.n 8 8) 0 walk140.r.count = true := by decide +kernel
theorem walk141_clear : walk141.r.part (backAt job.inv walk141.r.g walk141.u walk141.r.n 7 7) 0 walk141.r.count = true := by decide +kernel
theorem walk142_clear : walk142.r.part (backAt job.inv walk142.r.g walk142.u walk142.r.n 8 8) 0 walk142.r.count = true := by decide +kernel
theorem walk143_clear : walk143.r.part (backAt job.inv walk143.r.g walk143.u walk143.r.n 7 7) 0 walk143.r.count = true := by decide +kernel
theorem walk144_clear : walk144.r.part (backAt job.inv walk144.r.g walk144.u walk144.r.n 8 8) 0 walk144.r.count = true := by decide +kernel
theorem walk145_clear : walk145.r.part (backAt job.inv walk145.r.g walk145.u walk145.r.n 8 8) 0 walk145.r.count = true := by decide +kernel
theorem walk146_clear : walk146.r.part (backAt job.inv walk146.r.g walk146.u walk146.r.n 8 8) 0 walk146.r.count = true := by decide +kernel
theorem walk147_clear : walk147.r.part (backAt job.inv walk147.r.g walk147.u walk147.r.n 7 7) 0 walk147.r.count = true := by decide +kernel
theorem walk148_clear : walk148.r.part (backAt job.inv walk148.r.g walk148.u walk148.r.n 8 8) 0 walk148.r.count = true := by decide +kernel

end AsIf.Log1mexp
