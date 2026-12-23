import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! The inputs that the sweeps of `logerfcf` skip, part 5: each is computed on its own. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span423_points : span423.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span423.skip.length = true := by decide +kernel
theorem span424_points : span424.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span424.skip.length = true := by decide +kernel
theorem span425_points : span425.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span425.skip.length = true := by decide +kernel
theorem span426_points : span426.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span426.skip.length = true := by decide +kernel
theorem span427_points : span427.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span427.skip.length = true := by decide +kernel
theorem span428_points : span428.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span428.skip.length = true := by decide +kernel
theorem span429_points : span429.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span429.skip.length = true := by decide +kernel
theorem span430_points : span430.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span430.skip.length = true := by decide +kernel
theorem span431_points : span431.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span431.skip.length = true := by decide +kernel
theorem span432_points : span432.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span432.skip.length = true := by decide +kernel
theorem span433_points : span433.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span433.skip.length = true := by decide +kernel
theorem span434_points : span434.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span434.skip.length = true := by decide +kernel
theorem span435_points : span435.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span435.skip.length = true := by decide +kernel
theorem span436_points_0 : span436.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 23 = true := by decide +kernel
theorem span436_points_1 : span436.points (riseAt kappa 1 19) [] (codeF 2 true 0) 23 23 = true := by decide +kernel
theorem span436_points : span436.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span436.skip.length = true :=
  pointRange_join span436_points_0 span436_points_1 rfl rfl
theorem span437_points : span437.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span437.skip.length = true := by decide +kernel
theorem span438_points : span438.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span438.skip.length = true := by decide +kernel
theorem span439_points : span439.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span439.skip.length = true := by decide +kernel
theorem span440_points : span440.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span440.skip.length = true := by decide +kernel
theorem span441_points : span441.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span441.skip.length = true := by decide +kernel
theorem span442_points : span442.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span442.skip.length = true := by decide +kernel
theorem span443_points : span443.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span443.skip.length = true := by decide +kernel
theorem span444_points : span444.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span444.skip.length = true := by decide +kernel
theorem span445_points : span445.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span445.skip.length = true := by decide +kernel
theorem span446_points : span446.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span446.skip.length = true := by decide +kernel
theorem span447_points : span447.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span447.skip.length = true := by decide +kernel
theorem span448_points : span448.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span448.skip.length = true := by decide +kernel
theorem span449_points : span449.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span449.skip.length = true := by decide +kernel
theorem span450_points : span450.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span450.skip.length = true := by decide +kernel
theorem span451_points : span451.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span451.skip.length = true := by decide +kernel
theorem span452_points : span452.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span452.skip.length = true := by decide +kernel
theorem span453_points : span453.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span453.skip.length = true := by decide +kernel
theorem span454_points : span454.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span454.skip.length = true := by decide +kernel
theorem span455_points : span455.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span455.skip.length = true := by decide +kernel
theorem span456_points : span456.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span456.skip.length = true := by decide +kernel
theorem span457_points : span457.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span457.skip.length = true := by decide +kernel
theorem span458_points : span458.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span458.skip.length = true := by decide +kernel
theorem span459_points : span459.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span459.skip.length = true := by decide +kernel
theorem span460_points : span460.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span460.skip.length = true := by decide +kernel
theorem span461_points : span461.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span461.skip.length = true := by decide +kernel
theorem span462_points : span462.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span462.skip.length = true := by decide +kernel
theorem span463_points_0 : span463.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 21 = true := by decide +kernel
theorem span463_points_1 : span463.points (riseAt kappa 1 19) [] (codeF 2 true 0) 21 20 = true := by decide +kernel
theorem span463_points : span463.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span463.skip.length = true :=
  pointRange_join span463_points_0 span463_points_1 rfl rfl
theorem span464_points : span464.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span464.skip.length = true := by decide +kernel
theorem span465_points : span465.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span465.skip.length = true := by decide +kernel
theorem span466_points : span466.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span466.skip.length = true := by decide +kernel
theorem span467_points : span467.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span467.skip.length = true := by decide +kernel
theorem span468_points : span468.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span468.skip.length = true := by decide +kernel
theorem span469_points : span469.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span469.skip.length = true := by decide +kernel
theorem span470_points : span470.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span470.skip.length = true := by decide +kernel
theorem span471_points : span471.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span471.skip.length = true := by decide +kernel
theorem span472_points : span472.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span472.skip.length = true := by decide +kernel
theorem span473_points : span473.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span473.skip.length = true := by decide +kernel
theorem span474_points : span474.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span474.skip.length = true := by decide +kernel
theorem span475_points : span475.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span475.skip.length = true := by decide +kernel
theorem span476_points : span476.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span476.skip.length = true := by decide +kernel
theorem span477_points : span477.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span477.skip.length = true := by decide +kernel
theorem span478_points : span478.points (riseAt kappa 1 19) [] (codeF 2 true 0) 0 span478.skip.length = true := by decide +kernel

end AsIf.Logerfc
