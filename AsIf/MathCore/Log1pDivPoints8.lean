import AsIf.MathCore.Log1pDivRuns

/-! The inputs that the sweeps skip, part 8: each is computed on its own. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run179_points : run179.points 0 run179.r.skip.length = true := by decide +kernel
theorem run180_points : run180.points 0 run180.r.skip.length = true := by decide +kernel
theorem run181_points : run181.points 0 run181.r.skip.length = true := by decide +kernel
theorem run182_points : run182.points 0 run182.r.skip.length = true := by decide +kernel
theorem run183_points : run183.points 0 run183.r.skip.length = true := by decide +kernel
theorem run184_points : run184.points 0 run184.r.skip.length = true := by decide +kernel
theorem run185_points : run185.points 0 run185.r.skip.length = true := by decide +kernel
theorem run186_points : run186.points 0 run186.r.skip.length = true := by decide +kernel
theorem run187_points : run187.points 0 run187.r.skip.length = true := by decide +kernel
theorem run188_points : run188.points 0 run188.r.skip.length = true := by decide +kernel
theorem run189_points : run189.points 0 run189.r.skip.length = true := by decide +kernel
theorem run190_points : run190.points 0 run190.r.skip.length = true := by decide +kernel
theorem run191_points : run191.points 0 run191.r.skip.length = true := by decide +kernel
theorem run192_points : run192.points 0 run192.r.skip.length = true := by decide +kernel
theorem run193_points : run193.points 0 run193.r.skip.length = true := by decide +kernel
theorem run194_points : run194.points 0 run194.r.skip.length = true := by decide +kernel
theorem run195_points : run195.points 0 run195.r.skip.length = true := by decide +kernel
theorem run196_points : run196.points 0 run196.r.skip.length = true := by decide +kernel
theorem run197_points : run197.points 0 run197.r.skip.length = true := by decide +kernel
theorem run198_points : run198.points 0 run198.r.skip.length = true := by decide +kernel
theorem run199_points : run199.points 0 run199.r.skip.length = true := by decide +kernel

end AsIf.Log1pDiv
