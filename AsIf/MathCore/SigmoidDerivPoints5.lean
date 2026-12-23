import AsIf.MathCore.SigmoidDerivRuns
import AsIf.MathCore.SigmoidDerivMain

/-! The inputs that the sweeps of `(slope 0)` skip, part 5: each is computed on its own. -/

namespace AsIf.SigmoidDeriv
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span144_points : span144.points (slope 0) hardWords fast 0 span144.skip.length = true := by decide +kernel
theorem span144_ok : span144.ok (slope 0) = true := by decide +kernel
theorem span145_points : span145.points (slope 0) hardWords fast 0 span145.skip.length = true := by decide +kernel
theorem span145_ok : span145.ok (slope 0) = true := by decide +kernel
theorem span146_points : span146.points (slope 0) hardWords fast 0 span146.skip.length = true := by decide +kernel
theorem span146_ok : span146.ok (slope 0) = true := by decide +kernel
theorem span147_points : span147.points (slope 0) hardWords fast 0 span147.skip.length = true := by decide +kernel
theorem span147_ok : span147.ok (slope 0) = true := by decide +kernel
theorem span148_points : span148.points (slope 0) hardWords fast 0 span148.skip.length = true := by decide +kernel
theorem span148_ok : span148.ok (slope 0) = true := by decide +kernel
theorem span149_points : span149.points (slope 0) hardWords fast 0 span149.skip.length = true := by decide +kernel
theorem span149_ok : span149.ok (slope 0) = true := by decide +kernel
theorem span150_points : span150.points (slope 0) hardWords fast 0 span150.skip.length = true := by decide +kernel
theorem span150_ok : span150.ok (slope 0) = true := by decide +kernel
theorem span151_points : span151.points (slope 0) hardWords fast 0 span151.skip.length = true := by decide +kernel
theorem span151_ok : span151.ok (slope 0) = true := by decide +kernel
theorem span152_points : span152.points (slope 0) hardWords fast 0 span152.skip.length = true := by decide +kernel
theorem span152_ok : span152.ok (slope 0) = true := by decide +kernel
theorem span153_points : span153.points (slope 0) hardWords fast 0 span153.skip.length = true := by decide +kernel
theorem span153_ok : span153.ok (slope 0) = true := by decide +kernel
theorem span154_points : span154.points (slope 0) hardWords fast 0 span154.skip.length = true := by decide +kernel
theorem span154_ok : span154.ok (slope 0) = true := by decide +kernel
theorem span155_points : span155.points (slope 0) hardWords fast 0 span155.skip.length = true := by decide +kernel
theorem span155_ok : span155.ok (slope 0) = true := by decide +kernel

end AsIf.SigmoidDeriv
