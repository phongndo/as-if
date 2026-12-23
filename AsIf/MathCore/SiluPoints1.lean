import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! The inputs that the sweeps of `siluf` skip, part 1: each is computed on its own. `-2^-24` is left to the proof, because its
value lies within `2^-101` of a midpoint. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points_0 : span0.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 28 = true := by decide +kernel
theorem span0_points_1 : span0.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 28 28 = true := by decide +kernel
theorem span0_points_2 : span0.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 56 26 = true := by decide +kernel
theorem span0_points_01 : span0.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 56 = true :=
  pointRange_join span0_points_0 span0_points_1 rfl rfl
theorem span0_points : span0.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span0.skip.length = true :=
  pointRange_join span0_points_01 span0_points_2 rfl rfl
theorem span1_points_0 : span1.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 32 = true := by decide +kernel
theorem span1_points_1 : span1.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 32 32 = true := by decide +kernel
theorem span1_points_2 : span1.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 64 32 = true := by decide +kernel
theorem span1_points_01 : span1.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 64 = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span1_points : span1.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span1.skip.length = true :=
  pointRange_join span1_points_01 span1_points_2 rfl rfl
theorem span2_points : span2.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span2.skip.length = true := by decide +kernel
theorem span3_points : span3.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span3.skip.length = true := by decide +kernel
theorem span4_points : span4.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span4.skip.length = true := by decide +kernel
theorem span5_points : span5.points (siluAt true 1 12) (0xb3800000#32 :: hardWords) (ordinaryF true) 0 span5.skip.length = true := by decide +kernel

end AsIf.Silu
