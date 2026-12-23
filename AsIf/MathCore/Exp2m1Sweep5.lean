import AsIf.MathCore.Exp2m1Runs

/-! Sweeps of `exp2m1f`, part 5. A theorem covers one binade at most, so that its numbers stay small. -/

namespace AsIf.Exp2m1
open Power

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span21_0 : span21.part 0 25 = true := by decide +kernel
theorem span21_1 : span21.part 25 26 = true := by decide +kernel
theorem span21_2 : span21.part 51 26 = true := by decide +kernel
theorem span21_3 : span21.part 77 26 = true := by decide +kernel
theorem span21_4 : span21.part 103 26 = true := by decide +kernel
theorem span21_01 : span21.part 0 51 = true := Span.join span21_0 span21_1 rfl rfl
theorem span21_02 : span21.part 0 77 = true := Span.join span21_01 span21_2 rfl rfl
theorem span21_03 : span21.part 0 103 = true := Span.join span21_02 span21_3 rfl rfl
theorem span21_clear : span21.part 0 span21.count = true := Span.join span21_03 span21_4 rfl rfl
theorem span22_clear : span22.part 0 span22.count = true := by decide +kernel
theorem span23_clear : span23.part 0 span23.count = true := by decide +kernel
theorem span24_clear : span24.part 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part 0 span26.count = true := by decide +kernel
theorem span27_clear : span27.part 0 span27.count = true := by decide +kernel
theorem span28_clear : span28.part 0 span28.count = true := by decide +kernel
theorem span29_clear : span29.part 0 span29.count = true := by decide +kernel
theorem span30_clear : span30.part 0 span30.count = true := by decide +kernel
theorem span31_0 : span31.part 0 85 = true := by decide +kernel
theorem span31_1 : span31.part 85 85 = true := by decide +kernel
theorem span31_2 : span31.part 170 86 = true := by decide +kernel
theorem span31_01 : span31.part 0 170 = true := Span.join span31_0 span31_1 rfl rfl
theorem span31_clear : span31.part 0 span31.count = true := Span.join span31_01 span31_2 rfl rfl
theorem span32_clear : span32.part 0 span32.count = true := by decide +kernel
theorem span33_clear : span33.part 0 span33.count = true := by decide +kernel
theorem span34_clear : span34.part 0 span34.count = true := by decide +kernel
theorem span35_clear : span35.part 0 span35.count = true := by decide +kernel
theorem span36_clear : span36.part 0 span36.count = true := by decide +kernel
theorem span37_clear : span37.part 0 span37.count = true := by decide +kernel
theorem span38_clear : span38.part 0 span38.count = true := by decide +kernel
theorem span39_clear : span39.part 0 span39.count = true := by decide +kernel
theorem span40_clear : span40.part 0 span40.count = true := by decide +kernel
theorem span41_clear : span41.part 0 span41.count = true := by decide +kernel
theorem span42_clear : span42.part 0 span42.count = true := by decide +kernel
theorem span43_clear : span43.part 0 span43.count = true := by decide +kernel
theorem span44_clear : span44.part 0 span44.count = true := by decide +kernel
theorem span45_clear : span45.part 0 span45.count = true := by decide +kernel
theorem span46_clear : span46.part 0 span46.count = true := by decide +kernel
theorem span47_clear : span47.part 0 span47.count = true := by decide +kernel
theorem span48_clear : span48.part 0 span48.count = true := by decide +kernel
theorem span49_0 : span49.part 0 144 = true := by decide +kernel
theorem span49_1 : span49.part 144 145 = true := by decide +kernel
theorem span49_clear : span49.part 0 span49.count = true := Span.join span49_0 span49_1 rfl rfl
theorem span50_clear : span50.part 0 span50.count = true := by decide +kernel
theorem span51_clear : span51.part 0 span51.count = true := by decide +kernel
theorem span52_clear : span52.part 0 span52.count = true := by decide +kernel
theorem span53_clear : span53.part 0 span53.count = true := by decide +kernel
theorem span54_clear : span54.part 0 span54.count = true := by decide +kernel
theorem span55_clear : span55.part 0 span55.count = true := by decide +kernel
theorem span56_clear : span56.part 0 span56.count = true := by decide +kernel
theorem span57_clear : span57.part 0 span57.count = true := by decide +kernel
theorem span58_clear : span58.part 0 span58.count = true := by decide +kernel
theorem span59_clear : span59.part 0 span59.count = true := by decide +kernel
theorem span60_clear : span60.part 0 span60.count = true := by decide +kernel
theorem span61_clear : span61.part 0 span61.count = true := by decide +kernel
theorem span62_clear : span62.part 0 span62.count = true := by decide +kernel
theorem span63_clear : span63.part 0 span63.count = true := by decide +kernel
theorem span64_clear : span64.part 0 span64.count = true := by decide +kernel
theorem span65_clear : span65.part 0 span65.count = true := by decide +kernel
theorem span66_clear : span66.part 0 span66.count = true := by decide +kernel
theorem span67_clear : span67.part 0 span67.count = true := by decide +kernel
theorem span68_clear : span68.part 0 span68.count = true := by decide +kernel
theorem span69_clear : span69.part 0 span69.count = true := by decide +kernel
theorem span70_clear : span70.part 0 span70.count = true := by decide +kernel
theorem span71_clear : span71.part 0 span71.count = true := by decide +kernel
theorem span72_clear : span72.part 0 span72.count = true := by decide +kernel
theorem span73_clear : span73.part 0 span73.count = true := by decide +kernel
theorem span74_clear : span74.part 0 span74.count = true := by decide +kernel
theorem span75_clear : span75.part 0 span75.count = true := by decide +kernel
theorem span76_clear : span76.part 0 span76.count = true := by decide +kernel
theorem span77_clear : span77.part 0 span77.count = true := by decide +kernel
theorem span78_clear : span78.part 0 span78.count = true := by decide +kernel
theorem span79_clear : span79.part 0 span79.count = true := by decide +kernel
theorem span80_clear : span80.part 0 span80.count = true := by decide +kernel
theorem span81_clear : span81.part 0 span81.count = true := by decide +kernel
theorem span82_clear : span82.part 0 span82.count = true := by decide +kernel
theorem span83_clear : span83.part 0 span83.count = true := by decide +kernel
theorem span84_clear : span84.part 0 span84.count = true := by decide +kernel
theorem span85_clear : span85.part 0 span85.count = true := by decide +kernel
theorem span86_clear : span86.part 0 span86.count = true := by decide +kernel
theorem span87_clear : span87.part 0 span87.count = true := by decide +kernel
theorem span88_clear : span88.part 0 span88.count = true := by decide +kernel
theorem span89_clear : span89.part 0 span89.count = true := by decide +kernel
theorem span90_clear : span90.part 0 span90.count = true := by decide +kernel
theorem span91_clear : span91.part 0 span91.count = true := by decide +kernel
theorem span92_clear : span92.part 0 span92.count = true := by decide +kernel
theorem span93_clear : span93.part 0 span93.count = true := by decide +kernel
theorem span94_clear : span94.part 0 span94.count = true := by decide +kernel
theorem span95_clear : span95.part 0 span95.count = true := by decide +kernel
theorem span96_clear : span96.part 0 span96.count = true := by decide +kernel
theorem span97_clear : span97.part 0 span97.count = true := by decide +kernel
theorem span98_clear : span98.part 0 span98.count = true := by decide +kernel
theorem span99_clear : span99.part 0 span99.count = true := by decide +kernel
theorem span100_clear : span100.part 0 span100.count = true := by decide +kernel
theorem span101_clear : span101.part 0 span101.count = true := by decide +kernel
theorem span102_clear : span102.part 0 span102.count = true := by decide +kernel
theorem span103_clear : span103.part 0 span103.count = true := by decide +kernel
theorem span104_clear : span104.part 0 span104.count = true := by decide +kernel
theorem span105_clear : span105.part 0 span105.count = true := by decide +kernel
theorem span106_clear : span106.part 0 span106.count = true := by decide +kernel
theorem span107_clear : span107.part 0 span107.count = true := by decide +kernel
theorem span108_clear : span108.part 0 span108.count = true := by decide +kernel
theorem span109_clear : span109.part 0 span109.count = true := by decide +kernel
theorem span110_clear : span110.part 0 span110.count = true := by decide +kernel
theorem span111_clear : span111.part 0 span111.count = true := by decide +kernel
theorem span112_clear : span112.part 0 span112.count = true := by decide +kernel
theorem span113_clear : span113.part 0 span113.count = true := by decide +kernel
theorem span114_clear : span114.part 0 span114.count = true := by decide +kernel
theorem span115_clear : span115.part 0 span115.count = true := by decide +kernel
theorem span116_clear : span116.part 0 span116.count = true := by decide +kernel
theorem span117_clear : span117.part 0 span117.count = true := by decide +kernel
theorem span118_clear : span118.part 0 span118.count = true := by decide +kernel
theorem span119_clear : span119.part 0 span119.count = true := by decide +kernel
theorem span120_clear : span120.part 0 span120.count = true := by decide +kernel
theorem span121_clear : span121.part 0 span121.count = true := by decide +kernel
theorem span122_clear : span122.part 0 span122.count = true := by decide +kernel
theorem span123_clear : span123.part 0 span123.count = true := by decide +kernel
theorem span124_clear : span124.part 0 span124.count = true := by decide +kernel
theorem span125_clear : span125.part 0 span125.count = true := by decide +kernel
theorem span126_clear : span126.part 0 span126.count = true := by decide +kernel
theorem span127_clear : span127.part 0 span127.count = true := by decide +kernel
theorem span128_clear : span128.part 0 span128.count = true := by decide +kernel
theorem span129_clear : span129.part 0 span129.count = true := by decide +kernel
theorem span130_clear : span130.part 0 span130.count = true := by decide +kernel
theorem span131_clear : span131.part 0 span131.count = true := by decide +kernel
theorem span132_clear : span132.part 0 span132.count = true := by decide +kernel
theorem span133_clear : span133.part 0 span133.count = true := by decide +kernel
theorem span134_clear : span134.part 0 span134.count = true := by decide +kernel
theorem span135_clear : span135.part 0 span135.count = true := by decide +kernel
theorem span136_clear : span136.part 0 span136.count = true := by decide +kernel
theorem span137_clear : span137.part 0 span137.count = true := by decide +kernel
theorem span138_clear : span138.part 0 span138.count = true := by decide +kernel
theorem span139_clear : span139.part 0 span139.count = true := by decide +kernel
theorem span140_clear : span140.part 0 span140.count = true := by decide +kernel
theorem span141_clear : span141.part 0 span141.count = true := by decide +kernel
theorem span142_clear : span142.part 0 span142.count = true := by decide +kernel
theorem span143_clear : span143.part 0 span143.count = true := by decide +kernel
theorem span144_clear : span144.part 0 span144.count = true := by decide +kernel
theorem span145_clear : span145.part 0 span145.count = true := by decide +kernel
theorem span146_clear : span146.part 0 span146.count = true := by decide +kernel
theorem span147_clear : span147.part 0 span147.count = true := by decide +kernel

end AsIf.Exp2m1
