import AsIf.MathCore.Log1mexpRuns

/-! The inputs that the sweeps skip, part 1: each is computed on its own. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk0_points : job.settled walk0 0 walk0.r.skip.length = true := by decide +kernel
theorem walk1_points : job.settled walk1 0 walk1.r.skip.length = true := by decide +kernel
theorem walk2_points : job.settled walk2 0 walk2.r.skip.length = true := by decide +kernel
theorem walk3_points : job.settled walk3 0 walk3.r.skip.length = true := by decide +kernel
theorem walk4_points : job.settled walk4 0 walk4.r.skip.length = true := by decide +kernel
theorem walk5_points : job.settled walk5 0 walk5.r.skip.length = true := by decide +kernel
theorem walk6_points : job.settled walk6 0 walk6.r.skip.length = true := by decide +kernel
theorem walk7_points : job.settled walk7 0 walk7.r.skip.length = true := by decide +kernel
theorem walk8_points : job.settled walk8 0 walk8.r.skip.length = true := by decide +kernel
theorem walk9_points : job.settled walk9 0 walk9.r.skip.length = true := by decide +kernel
theorem walk10_points : job.settled walk10 0 walk10.r.skip.length = true := by decide +kernel
theorem walk11_points : job.settled walk11 0 walk11.r.skip.length = true := by decide +kernel
theorem walk12_points : job.settled walk12 0 walk12.r.skip.length = true := by decide +kernel
theorem walk13_points : job.settled walk13 0 walk13.r.skip.length = true := by decide +kernel
theorem walk14_points : job.settled walk14 0 walk14.r.skip.length = true := by decide +kernel
theorem walk15_points : job.settled walk15 0 walk15.r.skip.length = true := by decide +kernel
theorem walk16_points : job.settled walk16 0 walk16.r.skip.length = true := by decide +kernel
theorem walk17_points : job.settled walk17 0 walk17.r.skip.length = true := by decide +kernel
theorem walk18_points : job.settled walk18 0 walk18.r.skip.length = true := by decide +kernel
theorem walk19_points : job.settled walk19 0 walk19.r.skip.length = true := by decide +kernel
theorem walk20_points : job.settled walk20 0 walk20.r.skip.length = true := by decide +kernel
theorem walk21_points : job.settled walk21 0 walk21.r.skip.length = true := by decide +kernel
theorem walk22_points : job.settled walk22 0 walk22.r.skip.length = true := by decide +kernel
theorem walk23_points : job.settled walk23 0 walk23.r.skip.length = true := by decide +kernel
theorem walk24_points : job.settled walk24 0 walk24.r.skip.length = true := by decide +kernel
theorem walk25_points : job.settled walk25 0 walk25.r.skip.length = true := by decide +kernel
theorem walk26_points : job.settled walk26 0 walk26.r.skip.length = true := by decide +kernel
theorem walk27_points : job.settled walk27 0 walk27.r.skip.length = true := by decide +kernel
theorem walk28_points : job.settled walk28 0 walk28.r.skip.length = true := by decide +kernel
theorem walk29_points : job.settled walk29 0 walk29.r.skip.length = true := by decide +kernel
theorem walk30_points : job.settled walk30 0 walk30.r.skip.length = true := by decide +kernel
theorem walk31_points : job.settled walk31 0 walk31.r.skip.length = true := by decide +kernel
theorem walk32_points : job.settled walk32 0 walk32.r.skip.length = true := by decide +kernel
theorem walk33_points : job.settled walk33 0 walk33.r.skip.length = true := by decide +kernel
theorem walk34_points : job.settled walk34 0 walk34.r.skip.length = true := by decide +kernel
theorem walk35_points : job.settled walk35 0 walk35.r.skip.length = true := by decide +kernel
theorem walk36_points : job.settled walk36 0 walk36.r.skip.length = true := by decide +kernel
theorem walk37_points : job.settled walk37 0 walk37.r.skip.length = true := by decide +kernel
theorem walk38_points : job.settled walk38 0 walk38.r.skip.length = true := by decide +kernel
theorem walk39_points : job.settled walk39 0 walk39.r.skip.length = true := by decide +kernel
theorem walk40_points : job.settled walk40 0 walk40.r.skip.length = true := by decide +kernel
theorem walk41_points : job.settled walk41 0 walk41.r.skip.length = true := by decide +kernel
theorem walk42_points : job.settled walk42 0 walk42.r.skip.length = true := by decide +kernel
theorem walk43_points : job.settled walk43 0 walk43.r.skip.length = true := by decide +kernel
theorem walk44_points : job.settled walk44 0 walk44.r.skip.length = true := by decide +kernel
theorem walk45_points : job.settled walk45 0 walk45.r.skip.length = true := by decide +kernel
theorem walk46_points : job.settled walk46 0 walk46.r.skip.length = true := by decide +kernel
theorem walk47_points : job.settled walk47 0 walk47.r.skip.length = true := by decide +kernel
theorem walk48_points : job.settled walk48 0 walk48.r.skip.length = true := by decide +kernel
theorem walk49_points : job.settled walk49 0 walk49.r.skip.length = true := by decide +kernel
theorem walk50_points : job.settled walk50 0 walk50.r.skip.length = true := by decide +kernel
theorem walk51_points : job.settled walk51 0 walk51.r.skip.length = true := by decide +kernel
theorem walk52_points : job.settled walk52 0 walk52.r.skip.length = true := by decide +kernel
theorem walk53_points : job.settled walk53 0 walk53.r.skip.length = true := by decide +kernel
theorem walk54_points : job.settled walk54 0 walk54.r.skip.length = true := by decide +kernel
theorem walk55_points : job.settled walk55 0 walk55.r.skip.length = true := by decide +kernel
theorem walk56_points : job.settled walk56 0 walk56.r.skip.length = true := by decide +kernel
theorem walk57_points : job.settled walk57 0 walk57.r.skip.length = true := by decide +kernel
theorem walk58_points : job.settled walk58 0 walk58.r.skip.length = true := by decide +kernel
theorem walk59_points : job.settled walk59 0 walk59.r.skip.length = true := by decide +kernel
theorem walk60_points : job.settled walk60 0 walk60.r.skip.length = true := by decide +kernel
theorem walk61_points : job.settled walk61 0 walk61.r.skip.length = true := by decide +kernel
theorem walk62_points : job.settled walk62 0 walk62.r.skip.length = true := by decide +kernel
theorem walk63_points : job.settled walk63 0 walk63.r.skip.length = true := by decide +kernel
theorem walk64_points : job.settled walk64 0 walk64.r.skip.length = true := by decide +kernel
theorem walk65_points : job.settled walk65 0 walk65.r.skip.length = true := by decide +kernel
theorem walk66_points : job.settled walk66 0 walk66.r.skip.length = true := by decide +kernel
theorem walk67_points : job.settled walk67 0 walk67.r.skip.length = true := by decide +kernel
theorem walk68_points : job.settled walk68 0 walk68.r.skip.length = true := by decide +kernel
theorem walk69_points : job.settled walk69 0 walk69.r.skip.length = true := by decide +kernel
theorem walk70_points : job.settled walk70 0 walk70.r.skip.length = true := by decide +kernel
theorem walk71_points : job.settled walk71 0 walk71.r.skip.length = true := by decide +kernel
theorem walk72_points : job.settled walk72 0 walk72.r.skip.length = true := by decide +kernel
theorem walk73_points : job.settled walk73 0 walk73.r.skip.length = true := by decide +kernel
theorem walk74_points : job.settled walk74 0 walk74.r.skip.length = true := by decide +kernel
theorem walk75_points : job.settled walk75 0 walk75.r.skip.length = true := by decide +kernel
theorem walk76_points : job.settled walk76 0 walk76.r.skip.length = true := by decide +kernel
theorem walk77_points : job.settled walk77 0 walk77.r.skip.length = true := by decide +kernel
theorem walk78_points : job.settled walk78 0 walk78.r.skip.length = true := by decide +kernel
theorem walk79_points : job.settled walk79 0 walk79.r.skip.length = true := by decide +kernel
theorem walk80_points : job.settled walk80 0 walk80.r.skip.length = true := by decide +kernel
theorem walk81_points : job.settled walk81 0 walk81.r.skip.length = true := by decide +kernel
theorem walk82_points : job.settled walk82 0 walk82.r.skip.length = true := by decide +kernel
theorem walk83_points : job.settled walk83 0 walk83.r.skip.length = true := by decide +kernel
theorem walk84_points : job.settled walk84 0 walk84.r.skip.length = true := by decide +kernel
theorem walk85_points : job.settled walk85 0 walk85.r.skip.length = true := by decide +kernel
theorem walk86_points : job.settled walk86 0 walk86.r.skip.length = true := by decide +kernel
theorem walk87_points : job.settled walk87 0 walk87.r.skip.length = true := by decide +kernel
theorem walk88_points : job.settled walk88 0 walk88.r.skip.length = true := by decide +kernel
theorem walk89_points : job.settled walk89 0 walk89.r.skip.length = true := by decide +kernel
theorem walk90_points : job.settled walk90 0 walk90.r.skip.length = true := by decide +kernel
theorem walk91_points : job.settled walk91 0 walk91.r.skip.length = true := by decide +kernel
theorem walk92_points : job.settled walk92 0 walk92.r.skip.length = true := by decide +kernel
theorem walk93_points : job.settled walk93 0 walk93.r.skip.length = true := by decide +kernel
theorem walk94_points : job.settled walk94 0 walk94.r.skip.length = true := by decide +kernel
theorem walk95_points : job.settled walk95 0 walk95.r.skip.length = true := by decide +kernel
theorem walk96_points : job.settled walk96 0 walk96.r.skip.length = true := by decide +kernel
theorem walk97_points : job.settled walk97 0 walk97.r.skip.length = true := by decide +kernel
theorem walk98_points : job.settled walk98 0 walk98.r.skip.length = true := by decide +kernel
theorem walk99_points : job.settled walk99 0 walk99.r.skip.length = true := by decide +kernel
theorem walk100_points : job.settled walk100 0 walk100.r.skip.length = true := by decide +kernel
theorem walk101_points : job.settled walk101 0 walk101.r.skip.length = true := by decide +kernel
theorem walk102_points : job.settled walk102 0 walk102.r.skip.length = true := by decide +kernel
theorem walk103_points : job.settled walk103 0 walk103.r.skip.length = true := by decide +kernel
theorem walk104_points : job.settled walk104 0 walk104.r.skip.length = true := by decide +kernel
theorem walk105_points : job.settled walk105 0 walk105.r.skip.length = true := by decide +kernel
theorem walk106_points : job.settled walk106 0 walk106.r.skip.length = true := by decide +kernel
theorem walk107_points : job.settled walk107 0 walk107.r.skip.length = true := by decide +kernel
theorem walk108_points : job.settled walk108 0 walk108.r.skip.length = true := by decide +kernel
theorem walk109_points : job.settled walk109 0 walk109.r.skip.length = true := by decide +kernel
theorem walk110_points : job.settled walk110 0 walk110.r.skip.length = true := by decide +kernel
theorem walk111_points : job.settled walk111 0 walk111.r.skip.length = true := by decide +kernel
theorem walk112_points : job.settled walk112 0 walk112.r.skip.length = true := by decide +kernel
theorem walk113_points : job.settled walk113 0 walk113.r.skip.length = true := by decide +kernel
theorem walk114_points : job.settled walk114 0 walk114.r.skip.length = true := by decide +kernel
theorem walk115_points : job.settled walk115 0 walk115.r.skip.length = true := by decide +kernel
theorem walk116_points : job.settled walk116 0 walk116.r.skip.length = true := by decide +kernel
theorem walk117_points : job.settled walk117 0 walk117.r.skip.length = true := by decide +kernel
theorem walk118_points : job.settled walk118 0 walk118.r.skip.length = true := by decide +kernel
theorem walk119_points : job.settled walk119 0 walk119.r.skip.length = true := by decide +kernel
theorem walk120_points : job.settled walk120 0 walk120.r.skip.length = true := by decide +kernel
theorem walk121_points : job.settled walk121 0 walk121.r.skip.length = true := by decide +kernel
theorem walk122_points : job.settled walk122 0 walk122.r.skip.length = true := by decide +kernel
theorem walk123_points : job.settled walk123 0 walk123.r.skip.length = true := by decide +kernel
theorem walk124_points : job.settled walk124 0 walk124.r.skip.length = true := by decide +kernel

end AsIf.Log1mexp
