import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! The inputs that the sweeps of `logerfcf` skip, part 1: each is computed on its own. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points : span0.points (tinyAt false kappa 63 1) [] (codeF 0 false 63) 0 span0.skip.length = true := by decide +kernel
theorem span1_points : span1.points (tinyAt false kappa 62 1) [] (codeF 0 false 62) 0 span1.skip.length = true := by decide +kernel
theorem span2_points : span2.points (tinyAt false kappa 61 1) [] (codeF 0 false 61) 0 span2.skip.length = true := by decide +kernel
theorem span3_points : span3.points (tinyAt false kappa 60 1) [] (codeF 0 false 60) 0 span3.skip.length = true := by decide +kernel
theorem span4_points : span4.points (tinyAt false kappa 59 1) [] (codeF 0 false 59) 0 span4.skip.length = true := by decide +kernel
theorem span5_points : span5.points (tinyAt false kappa 58 1) [] (codeF 0 false 58) 0 span5.skip.length = true := by decide +kernel
theorem span6_points : span6.points (tinyAt false kappa 57 1) [] (codeF 0 false 57) 0 span6.skip.length = true := by decide +kernel
theorem span7_points : span7.points (tinyAt false kappa 56 1) [] (codeF 0 false 56) 0 span7.skip.length = true := by decide +kernel
theorem span8_points : span8.points (tinyAt false kappa 55 1) [] (codeF 0 false 55) 0 span8.skip.length = true := by decide +kernel
theorem span9_points : span9.points (tinyAt false kappa 54 1) [] (codeF 0 false 54) 0 span9.skip.length = true := by decide +kernel
theorem span10_points : span10.points (tinyAt false kappa 53 1) [] (codeF 0 false 53) 0 span10.skip.length = true := by decide +kernel
theorem span11_points : span11.points (tinyAt false kappa 52 1) [] (codeF 0 false 52) 0 span11.skip.length = true := by decide +kernel
theorem span12_points : span12.points (tinyAt false kappa 51 1) [] (codeF 0 false 51) 0 span12.skip.length = true := by decide +kernel
theorem span13_points : span13.points (tinyAt false kappa 50 1) [] (codeF 0 false 50) 0 span13.skip.length = true := by decide +kernel
theorem span14_points : span14.points (tinyAt false kappa 49 1) [] (codeF 0 false 49) 0 span14.skip.length = true := by decide +kernel
theorem span15_points : span15.points (tinyAt false kappa 48 1) [] (codeF 0 false 48) 0 span15.skip.length = true := by decide +kernel
theorem span16_points : span16.points (tinyAt false kappa 47 1) [] (codeF 0 false 47) 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points (tinyAt false kappa 46 1) [] (codeF 0 false 46) 0 span17.skip.length = true := by decide +kernel
theorem span18_points : span18.points (tinyAt false kappa 45 1) [] (codeF 0 false 45) 0 span18.skip.length = true := by decide +kernel
theorem span19_points : span19.points (tinyAt false kappa 44 1) [] (codeF 0 false 44) 0 span19.skip.length = true := by decide +kernel
theorem span20_points : span20.points (tinyAt false kappa 44 1) [] (codeF 0 false 44) 0 span20.skip.length = true := by decide +kernel
theorem span21_points : span21.points (tinyAt false kappa 44 1) [] (codeF 0 false 44) 0 span21.skip.length = true := by decide +kernel
theorem span22_points : span22.points (tinyAt false kappa 44 1) [] (codeF 0 false 44) 0 span22.skip.length = true := by decide +kernel
theorem span23_points : span23.points (tinyAt false kappa 43 1) [] (codeF 0 false 43) 0 span23.skip.length = true := by decide +kernel
theorem span24_points : span24.points (tinyAt false kappa 42 1) [] (codeF 0 false 42) 0 span24.skip.length = true := by decide +kernel
theorem span25_points : span25.points (tinyAt false kappa 42 1) [] (codeF 0 false 42) 0 span25.skip.length = true := by decide +kernel
theorem span26_points : span26.points (tinyAt false kappa 41 1) [] (codeF 0 false 41) 0 span26.skip.length = true := by decide +kernel
theorem span27_points : span27.points (tinyAt false kappa 41 1) [] (codeF 0 false 41) 0 span27.skip.length = true := by decide +kernel
theorem span28_points : span28.points (tinyAt false kappa 41 1) [] (codeF 0 false 41) 0 span28.skip.length = true := by decide +kernel
theorem span29_points : span29.points (tinyAt false kappa 40 1) [] (codeF 0 false 40) 0 span29.skip.length = true := by decide +kernel
theorem span30_points : span30.points (tinyAt false kappa 40 1) [] (codeF 0 false 40) 0 span30.skip.length = true := by decide +kernel
theorem span31_points : span31.points (tinyAt false kappa 40 1) [] (codeF 0 false 40) 0 span31.skip.length = true := by decide +kernel
theorem span32_points : span32.points (tinyAt false kappa 40 1) [] (codeF 0 false 40) 0 span32.skip.length = true := by decide +kernel
theorem span33_points : span33.points (tinyAt false kappa 40 1) [] (codeF 0 false 40) 0 span33.skip.length = true := by decide +kernel
theorem span34_points : span34.points (tinyAt false kappa 39 1) [] (codeF 0 false 39) 0 span34.skip.length = true := by decide +kernel
theorem span35_points : span35.points (tinyAt false kappa 39 1) [] (codeF 0 false 39) 0 span35.skip.length = true := by decide +kernel
theorem span36_points : span36.points (tinyAt false kappa 39 1) [] (codeF 0 false 39) 0 span36.skip.length = true := by decide +kernel
theorem span37_points : span37.points (tinyAt false kappa 38 1) [] (codeF 0 false 38) 0 span37.skip.length = true := by decide +kernel
theorem span38_points : span38.points (tinyAt false kappa 37 1) [] (codeF 0 false 37) 0 span38.skip.length = true := by decide +kernel
theorem span39_points : span39.points (tinyAt false kappa 37 1) [] (codeF 0 false 37) 0 span39.skip.length = true := by decide +kernel
theorem span40_points : span40.points (tinyAt false kappa 37 1) [] (codeF 0 false 37) 0 span40.skip.length = true := by decide +kernel
theorem span41_points : span41.points (tinyAt false kappa 36 1) [] (codeF 0 false 36) 0 span41.skip.length = true := by decide +kernel
theorem span42_points : span42.points (tinyAt false kappa 36 1) [] (codeF 0 false 36) 0 span42.skip.length = true := by decide +kernel
theorem span43_points : span43.points (tinyAt false kappa 36 1) [] (codeF 0 false 36) 0 span43.skip.length = true := by decide +kernel
theorem span44_points : span44.points (tinyAt false kappa 36 1) [] (codeF 0 false 36) 0 span44.skip.length = true := by decide +kernel
theorem span45_points : span45.points (tinyAt false kappa 35 1) [] (codeF 0 false 35) 0 span45.skip.length = true := by decide +kernel
theorem span46_points : span46.points (tinyAt false kappa 35 1) [] (codeF 0 false 35) 0 span46.skip.length = true := by decide +kernel
theorem span47_points : span47.points (tinyAt false kappa 35 1) [] (codeF 0 false 35) 0 span47.skip.length = true := by decide +kernel
theorem span48_points : span48.points (tinyAt false kappa 35 1) [] (codeF 0 false 35) 0 span48.skip.length = true := by decide +kernel
theorem span49_points : span49.points (tinyAt false kappa 34 1) [] (codeF 0 false 34) 0 span49.skip.length = true := by decide +kernel
theorem span50_points : span50.points (tinyAt false kappa 33 1) [] (codeF 0 false 33) 0 span50.skip.length = true := by decide +kernel
theorem span51_points : span51.points (tinyAt false kappa 32 1) [] (codeF 0 false 32) 0 span51.skip.length = true := by decide +kernel
theorem span52_points : span52.points (tinyAt false kappa 31 1) [] (codeF 0 false 31) 0 span52.skip.length = true := by decide +kernel
theorem span53_points : span53.points (tinyAt false kappa 30 1) [] (codeF 0 false 30) 0 span53.skip.length = true := by decide +kernel
theorem span54_points : span54.points (tinyAt false kappa 30 1) [] (codeF 0 false 30) 0 span54.skip.length = true := by decide +kernel
theorem span55_points : span55.points (tinyAt false kappa 30 1) [] (codeF 0 false 30) 0 span55.skip.length = true := by decide +kernel
theorem span56_points : span56.points (tinyAt false kappa 29 1) [] (codeF 0 false 29) 0 span56.skip.length = true := by decide +kernel
theorem span57_points : span57.points (tinyAt false kappa 28 1) [] (codeF 0 false 28) 0 span57.skip.length = true := by decide +kernel
theorem span58_points : span58.points (tinyAt false kappa 28 1) [] (codeF 0 false 28) 0 span58.skip.length = true := by decide +kernel
theorem span59_points : span59.points (tinyAt false kappa 27 1) [] (codeF 0 false 27) 0 span59.skip.length = true := by decide +kernel
theorem span60_points : span60.points (tinyAt false kappa 27 1) [] (codeF 0 false 27) 0 span60.skip.length = true := by decide +kernel
theorem span61_points : span61.points (tinyAt false kappa 27 1) [] (codeF 0 false 27) 0 span61.skip.length = true := by decide +kernel
theorem span62_points : span62.points (tinyAt false kappa 27 1) [] (codeF 0 false 27) 0 span62.skip.length = true := by decide +kernel
theorem span63_points : span63.points (tinyAt false kappa 27 1) [] (codeF 0 false 27) 0 span63.skip.length = true := by decide +kernel
theorem span64_points : span64.points (tinyAt false kappa 27 1) [] (codeF 0 false 27) 0 span64.skip.length = true := by decide +kernel
theorem span65_points : span65.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span65.skip.length = true := by decide +kernel
theorem span66_points : span66.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span66.skip.length = true := by decide +kernel
theorem span67_points : span67.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span67.skip.length = true := by decide +kernel
theorem span68_points : span68.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span68.skip.length = true := by decide +kernel
theorem span69_points : span69.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span69.skip.length = true := by decide +kernel
theorem span70_points : span70.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span70.skip.length = true := by decide +kernel
theorem span71_points : span71.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span71.skip.length = true := by decide +kernel
theorem span72_points : span72.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span72.skip.length = true := by decide +kernel
theorem span73_points : span73.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span73.skip.length = true := by decide +kernel
theorem span74_points : span74.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span74.skip.length = true := by decide +kernel
theorem span75_points : span75.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span75.skip.length = true := by decide +kernel
theorem span76_points : span76.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span76.skip.length = true := by decide +kernel
theorem span77_points : span77.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span77.skip.length = true := by decide +kernel
theorem span78_points : span78.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span78.skip.length = true := by decide +kernel
theorem span79_points : span79.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span79.skip.length = true := by decide +kernel
theorem span80_points : span80.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span80.skip.length = true := by decide +kernel
theorem span81_points : span81.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span81.skip.length = true := by decide +kernel
theorem span82_points : span82.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span82.skip.length = true := by decide +kernel
theorem span83_points : span83.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span83.skip.length = true := by decide +kernel
theorem span84_points : span84.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span84.skip.length = true := by decide +kernel
theorem span85_points : span85.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span85.skip.length = true := by decide +kernel
theorem span86_points : span86.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span86.skip.length = true := by decide +kernel
theorem span87_points : span87.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span87.skip.length = true := by decide +kernel
theorem span88_points : span88.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span88.skip.length = true := by decide +kernel
theorem span89_points : span89.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span89.skip.length = true := by decide +kernel
theorem span90_points : span90.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span90.skip.length = true := by decide +kernel
theorem span91_points : span91.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span91.skip.length = true := by decide +kernel
theorem span92_points : span92.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span92.skip.length = true := by decide +kernel
theorem span93_points : span93.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span93.skip.length = true := by decide +kernel
theorem span94_points : span94.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span94.skip.length = true := by decide +kernel
theorem span95_points : span95.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span95.skip.length = true := by decide +kernel
theorem span96_points : span96.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span96.skip.length = true := by decide +kernel
theorem span97_points : span97.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span97.skip.length = true := by decide +kernel
theorem span98_points : span98.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span98.skip.length = true := by decide +kernel
theorem span99_points : span99.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span99.skip.length = true := by decide +kernel
theorem span100_points : span100.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span100.skip.length = true := by decide +kernel
theorem span101_points : span101.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span101.skip.length = true := by decide +kernel
theorem span102_points : span102.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span102.skip.length = true := by decide +kernel
theorem span103_points : span103.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span103.skip.length = true := by decide +kernel
theorem span104_points : span104.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span104.skip.length = true := by decide +kernel
theorem span105_points : span105.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span105.skip.length = true := by decide +kernel
theorem span106_points : span106.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span106.skip.length = true := by decide +kernel
theorem span107_points : span107.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span107.skip.length = true := by decide +kernel
theorem span108_points : span108.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span108.skip.length = true := by decide +kernel
theorem span109_points : span109.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span109.skip.length = true := by decide +kernel
theorem span110_points : span110.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span110.skip.length = true := by decide +kernel
theorem span111_points : span111.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span111.skip.length = true := by decide +kernel
theorem span112_points : span112.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span112.skip.length = true := by decide +kernel
theorem span113_points : span113.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span113.skip.length = true := by decide +kernel
theorem span114_points : span114.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span114.skip.length = true := by decide +kernel
theorem span115_points : span115.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span115.skip.length = true := by decide +kernel
theorem span116_points : span116.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span116.skip.length = true := by decide +kernel
theorem span117_points : span117.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span117.skip.length = true := by decide +kernel
theorem span118_points : span118.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span118.skip.length = true := by decide +kernel
theorem span119_points : span119.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span119.skip.length = true := by decide +kernel
theorem span120_points : span120.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span120.skip.length = true := by decide +kernel
theorem span121_points : span121.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span121.skip.length = true := by decide +kernel
theorem span122_points : span122.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span122.skip.length = true := by decide +kernel
theorem span123_points : span123.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span123.skip.length = true := by decide +kernel
theorem span124_points : span124.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span124.skip.length = true := by decide +kernel
theorem span125_points : span125.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span125.skip.length = true := by decide +kernel
theorem span126_points : span126.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span126.skip.length = true := by decide +kernel
theorem span127_points : span127.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span127.skip.length = true := by decide +kernel
theorem span128_points : span128.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span128.skip.length = true := by decide +kernel
theorem span129_points : span129.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span129.skip.length = true := by decide +kernel
theorem span130_points : span130.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span130.skip.length = true := by decide +kernel
theorem span131_points : span131.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span131.skip.length = true := by decide +kernel
theorem span132_points : span132.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span132.skip.length = true := by decide +kernel
theorem span133_points : span133.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span133.skip.length = true := by decide +kernel
theorem span134_points : span134.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span134.skip.length = true := by decide +kernel

end AsIf.Logerfc
