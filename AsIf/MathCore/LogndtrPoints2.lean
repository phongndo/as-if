import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! The inputs that the sweeps of `logndtrf` skip, part 2: each is computed on its own. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span30_points : span30.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span30.skip.length = true := by decide +kernel
theorem span31_points : span31.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span31.skip.length = true := by decide +kernel
theorem span32_points_0 : span32.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span32_points_1 : span32.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 4 = true := by decide +kernel
theorem span32_points : span32.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span32.skip.length = true :=
  pointRange_join span32_points_0 span32_points_1 rfl rfl
theorem span33_points : span33.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span33.skip.length = true := by decide +kernel
theorem span34_points : span34.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span34.skip.length = true := by decide +kernel
theorem span35_points : span35.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span35.skip.length = true := by decide +kernel
theorem span36_points_0 : span36.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span36_points_1 : span36.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 3 = true := by decide +kernel
theorem span36_points : span36.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span36.skip.length = true :=
  pointRange_join span36_points_0 span36_points_1 rfl rfl
theorem span37_points : span37.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span37.skip.length = true := by decide +kernel
theorem span38_points : span38.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span38.skip.length = true := by decide +kernel
theorem span39_points_0 : span39.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span39_points_1 : span39.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 1 = true := by decide +kernel
theorem span39_points : span39.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span39.skip.length = true :=
  pointRange_join span39_points_0 span39_points_1 rfl rfl
theorem span40_points : span40.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span40.skip.length = true := by decide +kernel
theorem span41_points : span41.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span41.skip.length = true := by decide +kernel
theorem span42_points_0 : span42.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span42_points_1 : span42.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 1 = true := by decide +kernel
theorem span42_points : span42.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span42.skip.length = true :=
  pointRange_join span42_points_0 span42_points_1 rfl rfl
theorem span43_points : span43.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span43.skip.length = true := by decide +kernel
theorem span44_points : span44.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span44.skip.length = true := by decide +kernel
theorem span45_points : span45.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span45.skip.length = true := by decide +kernel
theorem span46_points : span46.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span46.skip.length = true := by decide +kernel
theorem span47_points : span47.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span47.skip.length = true := by decide +kernel
theorem span48_points : span48.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span48.skip.length = true := by decide +kernel
theorem span49_points_0 : span49.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span49_points_1 : span49.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 2 = true := by decide +kernel
theorem span49_points : span49.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span49.skip.length = true :=
  pointRange_join span49_points_0 span49_points_1 rfl rfl
theorem span50_points : span50.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span50.skip.length = true := by decide +kernel
theorem span51_points_0 : span51.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span51_points_1 : span51.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 3 = true := by decide +kernel
theorem span51_points : span51.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span51.skip.length = true :=
  pointRange_join span51_points_0 span51_points_1 rfl rfl
theorem span52_points : span52.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span52.skip.length = true := by decide +kernel
theorem span53_points : span53.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span53.skip.length = true := by decide +kernel
theorem span54_points_0 : span54.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span54_points_1 : span54.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 1 = true := by decide +kernel
theorem span54_points : span54.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span54.skip.length = true :=
  pointRange_join span54_points_0 span54_points_1 rfl rfl
theorem span55_points_0 : span55.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span55_points_1 : span55.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 5 = true := by decide +kernel
theorem span55_points : span55.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span55.skip.length = true :=
  pointRange_join span55_points_0 span55_points_1 rfl rfl
theorem span56_points_0 : span56.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span56_points_1 : span56.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 3 = true := by decide +kernel
theorem span56_points : span56.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span56.skip.length = true :=
  pointRange_join span56_points_0 span56_points_1 rfl rfl
theorem span57_points_0 : span57.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span57_points_1 : span57.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 6 = true := by decide +kernel
theorem span57_points : span57.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span57.skip.length = true :=
  pointRange_join span57_points_0 span57_points_1 rfl rfl
theorem span58_points : span58.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span58.skip.length = true := by decide +kernel
theorem span59_points : span59.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span59.skip.length = true := by decide +kernel
theorem span60_points : span60.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span60.skip.length = true := by decide +kernel
theorem span61_points : span61.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span61.skip.length = true := by decide +kernel
theorem span62_points : span62.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span62.skip.length = true := by decide +kernel
theorem span63_points : span63.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span63.skip.length = true := by decide +kernel
theorem span64_points_0 : span64.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span64_points_1 : span64.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span64_points_2 : span64.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 3 = true := by decide +kernel
theorem span64_points_upto_1 : span64.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span64_points_0 span64_points_1 rfl rfl
theorem span64_points : span64.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span64.skip.length = true :=
  pointRange_join span64_points_upto_1 span64_points_2 rfl rfl
theorem span65_points_0 : span65.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span65_points_1 : span65.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span65_points_2 : span65.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span65_points_3 : span65.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 4 = true := by decide +kernel
theorem span65_points_upto_1 : span65.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span65_points_0 span65_points_1 rfl rfl
theorem span65_points_upto_2 : span65.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span65_points_upto_1 span65_points_2 rfl rfl
theorem span65_points : span65.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span65.skip.length = true :=
  pointRange_join span65_points_upto_2 span65_points_3 rfl rfl
theorem span66_points_0 : span66.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span66_points_1 : span66.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span66_points_2 : span66.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span66_points_3 : span66.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 6 = true := by decide +kernel
theorem span66_points_upto_1 : span66.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span66_points_0 span66_points_1 rfl rfl
theorem span66_points_upto_2 : span66.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span66_points_upto_1 span66_points_2 rfl rfl
theorem span66_points : span66.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span66.skip.length = true :=
  pointRange_join span66_points_upto_2 span66_points_3 rfl rfl
theorem span67_points_0 : span67.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span67_points_1 : span67.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span67_points_2 : span67.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 7 = true := by decide +kernel
theorem span67_points_upto_1 : span67.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span67_points_0 span67_points_1 rfl rfl
theorem span67_points : span67.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span67.skip.length = true :=
  pointRange_join span67_points_upto_1 span67_points_2 rfl rfl
theorem span68_points_0 : span68.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span68_points_1 : span68.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 5 = true := by decide +kernel
theorem span68_points : span68.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span68.skip.length = true :=
  pointRange_join span68_points_0 span68_points_1 rfl rfl
theorem span69_points_0 : span69.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span69_points_1 : span69.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span69_points_2 : span69.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 6 = true := by decide +kernel
theorem span69_points_upto_1 : span69.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span69_points_0 span69_points_1 rfl rfl
theorem span69_points : span69.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span69.skip.length = true :=
  pointRange_join span69_points_upto_1 span69_points_2 rfl rfl
theorem span70_points_0 : span70.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span70_points_1 : span70.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span70_points_2 : span70.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span70_points_3 : span70.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span70_points_4 : span70.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 2 = true := by decide +kernel
theorem span70_points_upto_1 : span70.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span70_points_0 span70_points_1 rfl rfl
theorem span70_points_upto_2 : span70.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span70_points_upto_1 span70_points_2 rfl rfl
theorem span70_points_upto_3 : span70.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span70_points_upto_2 span70_points_3 rfl rfl
theorem span70_points : span70.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span70.skip.length = true :=
  pointRange_join span70_points_upto_3 span70_points_4 rfl rfl
theorem span71_points_0 : span71.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span71_points_1 : span71.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span71_points_2 : span71.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span71_points_3 : span71.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span71_points_4 : span71.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 1 = true := by decide +kernel
theorem span71_points_upto_1 : span71.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span71_points_0 span71_points_1 rfl rfl
theorem span71_points_upto_2 : span71.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span71_points_upto_1 span71_points_2 rfl rfl
theorem span71_points_upto_3 : span71.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span71_points_upto_2 span71_points_3 rfl rfl
theorem span71_points : span71.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span71.skip.length = true :=
  pointRange_join span71_points_upto_3 span71_points_4 rfl rfl
theorem span72_points_0 : span72.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span72_points_1 : span72.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span72_points_2 : span72.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span72_points_3 : span72.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span72_points_4 : span72.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 1 = true := by decide +kernel
theorem span72_points_upto_1 : span72.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span72_points_0 span72_points_1 rfl rfl
theorem span72_points_upto_2 : span72.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span72_points_upto_1 span72_points_2 rfl rfl
theorem span72_points_upto_3 : span72.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span72_points_upto_2 span72_points_3 rfl rfl
theorem span72_points : span72.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span72.skip.length = true :=
  pointRange_join span72_points_upto_3 span72_points_4 rfl rfl
theorem span73_points_0 : span73.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span73_points_1 : span73.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span73_points_2 : span73.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span73_points_3 : span73.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 3 = true := by decide +kernel
theorem span73_points_upto_1 : span73.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span73_points_0 span73_points_1 rfl rfl
theorem span73_points_upto_2 : span73.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span73_points_upto_1 span73_points_2 rfl rfl
theorem span73_points : span73.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span73.skip.length = true :=
  pointRange_join span73_points_upto_2 span73_points_3 rfl rfl
theorem span74_points_0 : span74.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span74_points_1 : span74.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span74_points_2 : span74.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span74_points_3 : span74.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 2 = true := by decide +kernel
theorem span74_points_upto_1 : span74.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span74_points_0 span74_points_1 rfl rfl
theorem span74_points_upto_2 : span74.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span74_points_upto_1 span74_points_2 rfl rfl
theorem span74_points : span74.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span74.skip.length = true :=
  pointRange_join span74_points_upto_2 span74_points_3 rfl rfl
theorem span75_points_0 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span75_points_1 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span75_points_2 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span75_points_3 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span75_points_4 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 10 = true := by decide +kernel
theorem span75_points_5 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 50 10 = true := by decide +kernel
theorem span75_points_6 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 60 10 = true := by decide +kernel
theorem span75_points_7 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 70 2 = true := by decide +kernel
theorem span75_points_upto_1 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span75_points_0 span75_points_1 rfl rfl
theorem span75_points_upto_2 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span75_points_upto_1 span75_points_2 rfl rfl
theorem span75_points_upto_3 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span75_points_upto_2 span75_points_3 rfl rfl
theorem span75_points_upto_4 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 50 = true :=
  pointRange_join span75_points_upto_3 span75_points_4 rfl rfl
theorem span75_points_upto_5 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 60 = true :=
  pointRange_join span75_points_upto_4 span75_points_5 rfl rfl
theorem span75_points_upto_6 : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 70 = true :=
  pointRange_join span75_points_upto_5 span75_points_6 rfl rfl
theorem span75_points : span75.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span75.skip.length = true :=
  pointRange_join span75_points_upto_6 span75_points_7 rfl rfl
theorem span76_points_0 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span76_points_1 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span76_points_2 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span76_points_3 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span76_points_4 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 10 = true := by decide +kernel
theorem span76_points_5 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 50 10 = true := by decide +kernel
theorem span76_points_6 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 60 10 = true := by decide +kernel
theorem span76_points_7 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 70 1 = true := by decide +kernel
theorem span76_points_upto_1 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span76_points_0 span76_points_1 rfl rfl
theorem span76_points_upto_2 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span76_points_upto_1 span76_points_2 rfl rfl
theorem span76_points_upto_3 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span76_points_upto_2 span76_points_3 rfl rfl
theorem span76_points_upto_4 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 50 = true :=
  pointRange_join span76_points_upto_3 span76_points_4 rfl rfl
theorem span76_points_upto_5 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 60 = true :=
  pointRange_join span76_points_upto_4 span76_points_5 rfl rfl
theorem span76_points_upto_6 : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 70 = true :=
  pointRange_join span76_points_upto_5 span76_points_6 rfl rfl
theorem span76_points : span76.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span76.skip.length = true :=
  pointRange_join span76_points_upto_6 span76_points_7 rfl rfl

end AsIf.Logndtr
