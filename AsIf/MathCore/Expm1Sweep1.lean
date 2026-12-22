import AsIf.MathCore.Expm1Runs

/-! Sweeps of `expm1f`, part 1. A theorem covers one binade at most, so that its numbers stay below 2 GiB. -/

namespace AsIf.Expm1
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
theorem patch20_clear : patch20.swept = true := by decide +kernel
theorem patch21_clear : patch21.swept = true := by decide +kernel
theorem patch22_clear : patch22.swept = true := by decide +kernel
theorem patch23_clear : patch23.swept = true := by decide +kernel
theorem patch24_clear : patch24.swept = true := by decide +kernel
theorem patch25_clear : patch25.swept = true := by decide +kernel
theorem patch26_clear : patch26.swept = true := by decide +kernel
theorem patch27_clear : patch27.swept = true := by decide +kernel
theorem patch28_clear : patch28.swept = true := by decide +kernel
theorem patch29_clear : patch29.swept = true := by decide +kernel
theorem patch30_clear : patch30.swept = true := by decide +kernel
theorem patch31_clear : patch31.swept = true := by decide +kernel
theorem patch32_clear : patch32.swept = true := by decide +kernel
theorem patch33_clear : patch33.swept = true := by decide +kernel
theorem patch34_clear : patch34.swept = true := by decide +kernel
theorem patch35_clear : patch35.swept = true := by decide +kernel
theorem patch36_clear : patch36.swept = true := by decide +kernel
theorem patch37_clear : patch37.swept = true := by decide +kernel
theorem patch38_clear : patch38.swept = true := by decide +kernel
theorem patch39_clear : patch39.swept = true := by decide +kernel
theorem patch40_clear : patch40.swept = true := by decide +kernel

end AsIf.Expm1
