import AsIf.MathCore.Log1pDivRuns

/-! The inputs that the sweeps skip, part 9: each is computed on its own. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run200_points : run200.points 0 run200.r.skip.length = true := by decide +kernel
theorem run201_points : run201.points 0 run201.r.skip.length = true := by decide +kernel
theorem run202_points : run202.points 0 run202.r.skip.length = true := by decide +kernel
theorem run203_points : run203.points 0 run203.r.skip.length = true := by decide +kernel
theorem run204_points : run204.points 0 run204.r.skip.length = true := by decide +kernel
theorem run205_points : run205.points 0 run205.r.skip.length = true := by decide +kernel
theorem run206_points : run206.points 0 run206.r.skip.length = true := by decide +kernel
theorem run207_points : run207.points 0 run207.r.skip.length = true := by decide +kernel
theorem run208_points : run208.points 0 run208.r.skip.length = true := by decide +kernel
theorem run209_points : run209.points 0 run209.r.skip.length = true := by decide +kernel
theorem run210_points : run210.points 0 run210.r.skip.length = true := by decide +kernel
theorem run211_points : run211.points 0 run211.r.skip.length = true := by decide +kernel
theorem run212_points : run212.points 0 run212.r.skip.length = true := by decide +kernel
theorem run213_points : run213.points 0 run213.r.skip.length = true := by decide +kernel
theorem run214_points : run214.points 0 run214.r.skip.length = true := by decide +kernel
theorem run215_points : run215.points 0 run215.r.skip.length = true := by decide +kernel
theorem run216_points : run216.points 0 run216.r.skip.length = true := by decide +kernel
theorem run217_points : run217.points 0 run217.r.skip.length = true := by decide +kernel
theorem run218_points : run218.points 0 run218.r.skip.length = true := by decide +kernel
theorem run219_points : run219.points 0 run219.r.skip.length = true := by decide +kernel
theorem run220_points : run220.points 0 run220.r.skip.length = true := by decide +kernel
theorem run221_points : run221.points 0 run221.r.skip.length = true := by decide +kernel
theorem run222_points : run222.points 0 run222.r.skip.length = true := by decide +kernel
theorem run223_points : run223.points 0 run223.r.skip.length = true := by decide +kernel

end AsIf.Log1pDiv
