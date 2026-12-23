import AsIf.MathCore.LaplaceRuns
import AsIf.MathCore.LaplaceMain

/-! The inputs that the sweeps of `laplace_cdff` skip, part 2: each is computed on its own. -/

namespace AsIf.Laplace
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch22_points : patch22.points 2 mirrored highP 0 patch22.skip.length = true := by decide +kernel
theorem span0_points : span0.points 2 mirrored highP 0 span0.skip.length = true := by decide +kernel
theorem span1_points : span1.points 2 mirrored highP 0 span1.skip.length = true := by decide +kernel
theorem span2_points : span2.points 2 mirrored highP 0 span2.skip.length = true := by decide +kernel
theorem span3_points : span3.points 2 mirrored highP 0 span3.skip.length = true := by decide +kernel
theorem span4_points : span4.points 2 mirrored highP 0 span4.skip.length = true := by decide +kernel
theorem span5_points : span5.points 2 mirrored highP 0 span5.skip.length = true := by decide +kernel
theorem span6_points : span6.points 2 mirrored highP 0 span6.skip.length = true := by decide +kernel
/-- The input next to `-149*log 2`. Its result is 0, which `between` does not cover. -/
theorem deep_zero : (lowF 0xc2ce8ed0#32 fun y => Nat.beq y.toNat 0) = true := by decide +kernel
theorem tail_points : pointRange lowMix 2 (0xc2ce8ed0#32 :: hardWords) lowP tail.g tail.lo tail.hi tail.skip 0 tail.skip.length = true := by
  decide +kernel

end AsIf.Laplace
