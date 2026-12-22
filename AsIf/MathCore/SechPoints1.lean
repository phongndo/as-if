import AsIf.MathCore.SechRuns
import AsIf.MathCore.SechMain

/-! The inputs that the sweeps of `sechf` skip, part 1: each is computed on its own. -/

namespace AsIf.Sech

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points : span0.points hardWords outcomeF 0 span0.skip.length = true := by decide +kernel
theorem span1_points : span1.points hardWords outcomeF 0 span1.skip.length = true := by decide +kernel
theorem span2_points : span2.points hardWords outcomeF 0 span2.skip.length = true := by decide +kernel
theorem span3_points : span3.points hardWords outcomeF 0 span3.skip.length = true := by decide +kernel
theorem span4_points : span4.points hardWords outcomeF 0 span4.skip.length = true := by decide +kernel
theorem span5_points : span5.points hardWords outcomeF 0 span5.skip.length = true := by decide +kernel
theorem span6_points : span6.points hardWords outcomeF 0 span6.skip.length = true := by decide +kernel
theorem span7_points : span7.points hardWords outcomeF 0 span7.skip.length = true := by decide +kernel
theorem span8_points : span8.points hardWords outcomeF 0 span8.skip.length = true := by decide +kernel
theorem span9_points : span9.points hardWords outcomeF 0 span9.skip.length = true := by decide +kernel
theorem span10_points : span10.points hardWords outcomeF 0 span10.skip.length = true := by decide +kernel
theorem span11_points : span11.points hardWords outcomeF 0 span11.skip.length = true := by decide +kernel
theorem span12_points : span12.points hardWords outcomeF 0 span12.skip.length = true := by decide +kernel

end AsIf.Sech
