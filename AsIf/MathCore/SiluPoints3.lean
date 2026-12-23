import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! The inputs that the sweeps of `siluf` skip, part 3: each is computed on its own. `-2^-24` is left to the proof, because its
value lies within `2^-101` of a midpoint. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span24_points : span24.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span24.skip.length = true := by decide +kernel
theorem span25_points : span25.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span25.skip.length = true := by decide +kernel
theorem span26_points : span26.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span26.skip.length = true := by decide +kernel
theorem span27_points : span27.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span27.skip.length = true := by decide +kernel
theorem span28_points : span28.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span28.skip.length = true := by decide +kernel
theorem span29_points : span29.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span29.skip.length = true := by decide +kernel
theorem span30_points : span30.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span30.skip.length = true := by decide +kernel
theorem span31_points : span31.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span31.skip.length = true := by decide +kernel
theorem span32_points : span32.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span32.skip.length = true := by decide +kernel
theorem span33_points : span33.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span33.skip.length = true := by decide +kernel
theorem span34_points : span34.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span34.skip.length = true := by decide +kernel
theorem span35_points : span35.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span35.skip.length = true := by decide +kernel
theorem span36_points : span36.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span36.skip.length = true := by decide +kernel
theorem span37_points : span37.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span37.skip.length = true := by decide +kernel
theorem span38_points : span38.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span38.skip.length = true := by decide +kernel
theorem span39_points : span39.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span39.skip.length = true := by decide +kernel
theorem span40_points : span40.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span40.skip.length = true := by decide +kernel
theorem span41_points : span41.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span41.skip.length = true := by decide +kernel
theorem span42_points : span42.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span42.skip.length = true := by decide +kernel
theorem span43_points : span43.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span43.skip.length = true := by decide +kernel
theorem span44_points : span44.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span44.skip.length = true := by decide +kernel
theorem span45_points : span45.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span45.skip.length = true := by decide +kernel
theorem span46_points : span46.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span46.skip.length = true := by decide +kernel
theorem span47_points : span47.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span47.skip.length = true := by decide +kernel
theorem span48_points : span48.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span48.skip.length = true := by decide +kernel
theorem span49_points : span49.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span49.skip.length = true := by decide +kernel
theorem span50_points : span50.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (smallF true) 0 span50.skip.length = true := by decide +kernel
theorem span51_points : span51.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (ordinaryF false) 0 span51.skip.length = true := by decide +kernel
theorem span52_points : span52.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (ordinaryF false) 0 span52.skip.length = true := by decide +kernel
theorem span53_points : span53.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (ordinaryF false) 0 span53.skip.length = true := by decide +kernel
theorem span54_points : span54.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (ordinaryF false) 0 span54.skip.length = true := by decide +kernel
theorem span55_points : span55.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (ordinaryF false) 0 span55.skip.length = true := by decide +kernel
theorem span56_points : span56.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (ordinaryF false) 0 span56.skip.length = true := by decide +kernel
theorem span57_points : span57.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (ordinaryF false) 0 span57.skip.length = true := by decide +kernel
theorem span58_points : span58.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (ordinaryF false) 0 span58.skip.length = true := by decide +kernel
theorem span59_points : span59.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (ordinaryF false) 0 span59.skip.length = true := by decide +kernel
theorem span60_points : span60.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span60.skip.length = true := by decide +kernel
theorem span61_points : span61.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span61.skip.length = true := by decide +kernel
theorem span62_points : span62.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span62.skip.length = true := by decide +kernel
theorem span63_points : span63.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span63.skip.length = true := by decide +kernel
theorem span64_points : span64.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span64.skip.length = true := by decide +kernel
theorem span65_points : span65.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span65.skip.length = true := by decide +kernel
theorem span66_points : span66.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span66.skip.length = true := by decide +kernel
theorem span67_points : span67.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span67.skip.length = true := by decide +kernel
theorem span68_points : span68.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span68.skip.length = true := by decide +kernel
theorem span69_points : span69.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span69.skip.length = true := by decide +kernel
theorem span70_points : span70.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span70.skip.length = true := by decide +kernel
theorem span71_points : span71.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span71.skip.length = true := by decide +kernel
theorem span72_points : span72.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span72.skip.length = true := by decide +kernel
theorem span73_points : span73.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span73.skip.length = true := by decide +kernel
theorem span74_points : span74.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span74.skip.length = true := by decide +kernel
theorem span75_points : span75.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span75.skip.length = true := by decide +kernel
theorem span76_points : span76.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span76.skip.length = true := by decide +kernel
theorem span77_points : span77.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span77.skip.length = true := by decide +kernel
theorem span78_points : span78.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span78.skip.length = true := by decide +kernel
theorem span79_points : span79.points (siluAt false 1 12) (0xb3800000#32 :: hardWords) (smallF false) 0 span79.skip.length = true := by decide +kernel

end AsIf.Silu
