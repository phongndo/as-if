import AsIf.MathCore.LaplaceRuns

/-! Sweeps of `laplace_cdff`, part 2. -/

namespace AsIf.Laplace
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch10_clear : patch10.swept = true := by decide +kernel
theorem patch11_clear : patch11.swept = true := by decide +kernel
theorem patch12_clear : patch12.swept = true := by decide +kernel
theorem patch13_clear : patch13.swept = true := by decide +kernel
theorem patch14_clear : patch14.swept = true := by decide +kernel
theorem patch15_clear : patch15.swept = true := by decide +kernel
theorem patch16_clear : patch16.swept = true := by decide +kernel
theorem patch17_clear : patch17.swept = true := by decide +kernel
theorem patch18_clear : patch18.swept = true := by decide +kernel
theorem patch19_clear : patch19.swept = true := by decide +kernel

end AsIf.Laplace
