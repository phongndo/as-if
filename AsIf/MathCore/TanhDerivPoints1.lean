import AsIf.MathCore.TanhDerivRuns
import AsIf.MathCore.TanhDerivMain

/-! The inputs that the sweeps of `(slope 2)` skip, part 1: each is computed on its own. -/

namespace AsIf.TanhDeriv
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points : span0.points (slope 2) [] fast 0 span0.skip.length = true := by decide +kernel
theorem span0_ok : span0.ok (slope 2) = true := by decide +kernel
theorem span1_points : span1.points (slope 2) [] fast 0 span1.skip.length = true := by decide +kernel
theorem span1_ok : span1.ok (slope 2) = true := by decide +kernel
theorem span2_points : span2.points (slope 2) [] fast 0 span2.skip.length = true := by decide +kernel
theorem span2_ok : span2.ok (slope 2) = true := by decide +kernel
theorem span3_points : span3.points (slope 2) [] fast 0 span3.skip.length = true := by decide +kernel
theorem span3_ok : span3.ok (slope 2) = true := by decide +kernel
theorem span4_points : span4.points (slope 2) [] fast 0 span4.skip.length = true := by decide +kernel
theorem span4_ok : span4.ok (slope 2) = true := by decide +kernel
theorem span5_points : span5.points (slope 2) [] fast 0 span5.skip.length = true := by decide +kernel
theorem span5_ok : span5.ok (slope 2) = true := by decide +kernel
theorem span6_points : span6.points (slope 2) [] fast 0 span6.skip.length = true := by decide +kernel
theorem span6_ok : span6.ok (slope 2) = true := by decide +kernel
theorem span7_points : span7.points (slope 2) [] fast 0 span7.skip.length = true := by decide +kernel
theorem span7_ok : span7.ok (slope 2) = true := by decide +kernel
theorem span8_points : span8.points (slope 2) [] fast 0 span8.skip.length = true := by decide +kernel
theorem span8_ok : span8.ok (slope 2) = true := by decide +kernel
theorem span9_points : span9.points (slope 2) [] fast 0 span9.skip.length = true := by decide +kernel
theorem span9_ok : span9.ok (slope 2) = true := by decide +kernel
theorem span10_points : span10.points (slope 2) [] fast 0 span10.skip.length = true := by decide +kernel
theorem span10_ok : span10.ok (slope 2) = true := by decide +kernel
theorem span11_points : span11.points (slope 2) [] fast 0 span11.skip.length = true := by decide +kernel
theorem span11_ok : span11.ok (slope 2) = true := by decide +kernel
theorem span12_points : span12.points (slope 2) [] fast 0 span12.skip.length = true := by decide +kernel
theorem span12_ok : span12.ok (slope 2) = true := by decide +kernel
theorem span13_points : span13.points (slope 2) [] fast 0 span13.skip.length = true := by decide +kernel
theorem span13_ok : span13.ok (slope 2) = true := by decide +kernel
theorem span14_points : span14.points (slope 2) [] fast 0 span14.skip.length = true := by decide +kernel
theorem span14_ok : span14.ok (slope 2) = true := by decide +kernel
theorem span15_points : span15.points (slope 2) [] fast 0 span15.skip.length = true := by decide +kernel
theorem span15_ok : span15.ok (slope 2) = true := by decide +kernel
theorem span16_points : span16.points (slope 2) [] fast 0 span16.skip.length = true := by decide +kernel
theorem span16_ok : span16.ok (slope 2) = true := by decide +kernel
theorem span17_points : span17.points (slope 2) [] fast 0 span17.skip.length = true := by decide +kernel
theorem span17_ok : span17.ok (slope 2) = true := by decide +kernel
theorem span18_points : span18.points (slope 2) [] fast 0 span18.skip.length = true := by decide +kernel
theorem span18_ok : span18.ok (slope 2) = true := by decide +kernel
theorem span19_points : span19.points (slope 2) [] fast 0 span19.skip.length = true := by decide +kernel
theorem span19_ok : span19.ok (slope 2) = true := by decide +kernel
theorem span20_points : span20.points (slope 2) [] fast 0 span20.skip.length = true := by decide +kernel
theorem span20_ok : span20.ok (slope 2) = true := by decide +kernel
theorem span21_points : span21.points (slope 2) [] fast 0 span21.skip.length = true := by decide +kernel
theorem span21_ok : span21.ok (slope 2) = true := by decide +kernel
theorem span22_points : span22.points (slope 2) [] fast 0 span22.skip.length = true := by decide +kernel
theorem span22_ok : span22.ok (slope 2) = true := by decide +kernel
theorem span23_points : span23.points (slope 2) [] fast 0 span23.skip.length = true := by decide +kernel
theorem span23_ok : span23.ok (slope 2) = true := by decide +kernel
theorem span24_points : span24.points (slope 2) [] fast 0 span24.skip.length = true := by decide +kernel
theorem span24_ok : span24.ok (slope 2) = true := by decide +kernel
theorem span25_points : span25.points (slope 2) [] fast 0 span25.skip.length = true := by decide +kernel
theorem span25_ok : span25.ok (slope 2) = true := by decide +kernel
theorem span26_points : span26.points (slope 2) [] fast 0 span26.skip.length = true := by decide +kernel
theorem span26_ok : span26.ok (slope 2) = true := by decide +kernel

end AsIf.TanhDeriv
