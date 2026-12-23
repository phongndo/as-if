import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 13. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span87_clear : span87.part (cloglogAt span87.n span87.n 8) 0 span87.count = true := by decide +kernel
theorem span88_clear : span88.part (cloglogAt span88.n span88.n 8) 0 span88.count = true := by decide +kernel

end AsIf.Invcloglog
