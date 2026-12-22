import AsIf.MathCore.Expm1Runs

/-! Sweeps of `expm1f`, part 2. A theorem covers one binade at most, so that its numbers stay below 2 GiB. -/

namespace AsIf.Expm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch41_clear : patch41.swept = true := by decide +kernel
theorem patch42_clear : patch42.swept = true := by decide +kernel
theorem patch43_clear : patch43.swept = true := by decide +kernel
theorem patch44_clear : patch44.swept = true := by decide +kernel
theorem patch45_clear : patch45.swept = true := by decide +kernel
theorem patch46_clear : patch46.swept = true := by decide +kernel
theorem patch47_clear : patch47.swept = true := by decide +kernel
theorem patch48_clear : patch48.swept = true := by decide +kernel
theorem patch49_clear : patch49.swept = true := by decide +kernel
theorem patch50_clear : patch50.swept = true := by decide +kernel
theorem patch51_clear : patch51.swept = true := by decide +kernel
theorem patch52_clear : patch52.swept = true := by decide +kernel
theorem patch53_clear : patch53.swept = true := by decide +kernel
theorem patch54_clear : patch54.swept = true := by decide +kernel
theorem patch55_clear : patch55.swept = true := by decide +kernel
theorem patch56_clear : patch56.swept = true := by decide +kernel
theorem patch57_clear : patch57.swept = true := by decide +kernel
theorem patch58_clear : patch58.swept = true := by decide +kernel
theorem patch59_clear : patch59.swept = true := by decide +kernel
theorem patch60_clear : patch60.swept = true := by decide +kernel
theorem patch61_clear : patch61.swept = true := by decide +kernel
theorem patch62_clear : patch62.swept = true := by decide +kernel
theorem patch63_clear : patch63.swept = true := by decide +kernel
theorem patch64_clear : patch64.swept = true := by decide +kernel
theorem patch65_clear : patch65.swept = true := by decide +kernel
theorem patch66_clear : patch66.swept = true := by decide +kernel
theorem patch67_clear : patch67.swept = true := by decide +kernel
theorem patch68_clear : patch68.swept = true := by decide +kernel
theorem patch69_clear : patch69.swept = true := by decide +kernel
theorem patch70_clear : patch70.swept = true := by decide +kernel
theorem patch71_clear : patch71.swept = true := by decide +kernel
theorem patch72_clear : patch72.swept = true := by decide +kernel
theorem patch73_clear : patch73.swept = true := by decide +kernel
theorem patch74_clear : patch74.swept = true := by decide +kernel
theorem patch75_clear : patch75.swept = true := by decide +kernel
theorem patch76_clear : patch76.swept = true := by decide +kernel
theorem patch77_clear : patch77.swept = true := by decide +kernel
theorem patch78_clear : patch78.swept = true := by decide +kernel
theorem patch79_clear : patch79.swept = true := by decide +kernel
theorem patch80_clear : patch80.swept = true := by decide +kernel
theorem patch81_clear : patch81.swept = true := by decide +kernel

end AsIf.Expm1
