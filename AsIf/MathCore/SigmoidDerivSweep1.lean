import AsIf.MathCore.SigmoidDerivRuns

/-! Sweeps of `(slope 0)`, part 1. The parts keep the numbers of a theorem small. -/

namespace AsIf.SigmoidDeriv
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_clear : patch0.swept (slope 0) = true := by decide +kernel
theorem patch1_clear : patch1.swept (slope 0) = true := by decide +kernel
theorem patch2_clear : patch2.swept (slope 0) = true := by decide +kernel
theorem patch3_clear : patch3.swept (slope 0) = true := by decide +kernel
theorem patch4_clear : patch4.swept (slope 0) = true := by decide +kernel
theorem patch5_clear : patch5.swept (slope 0) = true := by decide +kernel
theorem patch6_clear : patch6.swept (slope 0) = true := by decide +kernel
theorem patch7_clear : patch7.swept (slope 0) = true := by decide +kernel
theorem patch8_clear : patch8.swept (slope 0) = true := by decide +kernel
theorem patch9_clear : patch9.swept (slope 0) = true := by decide +kernel
theorem patch10_clear : patch10.swept (slope 0) = true := by decide +kernel

end AsIf.SigmoidDeriv
