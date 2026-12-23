import AsIf.MathCore.LaplaceRuns

/-! Sweeps of `laplace_cdff`, part 1. -/

namespace AsIf.Laplace
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_clear : patch0.swept = true := by decide +kernel
theorem patch1_clear : patch1.swept = true := by decide +kernel
theorem patch2_clear : patch2.swept = true := by decide +kernel
theorem patch3_clear : patch3.swept = true := by decide +kernel
theorem patch4_clear : patch4.swept = true := by decide +kernel
theorem patch5_clear : patch5.swept = true := by decide +kernel
theorem patch6_clear : patch6.swept = true := by decide +kernel
theorem patch7_clear : patch7.swept = true := by decide +kernel
theorem patch8_clear : patch8.swept = true := by decide +kernel
theorem patch9_clear : patch9.swept = true := by decide +kernel

end AsIf.Laplace
