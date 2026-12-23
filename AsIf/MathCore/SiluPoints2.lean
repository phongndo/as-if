import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! The inputs that the sweeps of `siluf` skip, part 2: each is computed on its own. `-2^-24` is left to the proof, because its
value lies within `2^-101` of a midpoint. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span6_points : span6.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span6.skip.length = true := by decide +kernel
theorem span7_points : span7.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span7.skip.length = true := by decide +kernel
theorem span8_points : span8.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span8.skip.length = true := by decide +kernel
theorem span9_points : span9.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span9.skip.length = true := by decide +kernel
theorem span10_points_0 : span10.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 27 = true := by decide +kernel
theorem span10_points_1 : span10.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 27 26 = true := by decide +kernel
theorem span10_points : span10.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span10.skip.length = true :=
  pointRange_join span10_points_0 span10_points_1 rfl rfl
theorem span11_points : span11.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span11.skip.length = true := by decide +kernel
theorem span12_points : span12.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span12.skip.length = true := by decide +kernel
theorem span13_points : span13.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span13.skip.length = true := by decide +kernel
theorem span14_points : span14.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span14.skip.length = true := by decide +kernel
theorem span15_points : span15.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span15.skip.length = true := by decide +kernel
theorem span16_points : span16.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span17.skip.length = true := by decide +kernel
theorem span18_points : span18.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span18.skip.length = true := by decide +kernel
theorem span19_points : span19.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span19.skip.length = true := by decide +kernel
theorem span20_points : span20.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span20.skip.length = true := by decide +kernel
theorem span21_points : span21.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span21.skip.length = true := by decide +kernel
theorem span22_points : span22.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span22.skip.length = true := by decide +kernel
theorem span23_points : span23.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span23.skip.length = true := by decide +kernel

end AsIf.Silu
