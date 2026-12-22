import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a negative `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem neg118_15_0 : partClear curveNeg 118 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg118_15_4194304 : partClear curveNeg 118 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg119_15_0 : partClear curveNeg 119 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg119_15_4194304 : partClear curveNeg 119 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg120_15_0 : partClear curveNeg 120 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg120_15_4194304 : partClear curveNeg 120 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg121_15_0 : partClear curveNeg 121 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg121_15_4194304 : partClear curveNeg 121 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg122_15_0 : partClear curveNeg 122 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg122_15_4194304 : partClear curveNeg 122 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg123_15_0 : partClear curveNeg 123 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg123_15_4194304 : partClear curveNeg 123 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg124_14_0 : partClear curveNeg 124 14 8388608 runsNeg = true := by
  decide +kernel
theorem neg124_14_4194304 : partClear curveNeg 124 14 12582912 runsNeg = true := by
  decide +kernel
theorem neg125_13_0 : partClear curveNeg 125 13 8388608 runsNeg = true := by
  decide +kernel
theorem neg125_13_4194304 : partClear curveNeg 125 13 12582912 runsNeg = true := by
  decide +kernel
theorem neg126_0_0 : partClear curveNeg 126 0 8388608 runsNeg = true := by
  decide +kernel
theorem neg126_11_1 : partClear curveNeg 126 11 8388609 runsNeg = true := by
  decide +kernel
theorem neg126_10_4194305 : partClear curveNeg 126 10 12582913 runsNeg = true := by
  decide +kernel
theorem neg126_9_6291457 : partClear curveNeg 126 9 14680065 runsNeg = true := by
  decide +kernel
theorem neg126_8_7340033 : partClear curveNeg 126 8 15728641 runsNeg = true := by
  decide +kernel
theorem neg126_7_7864321 : partClear curveNeg 126 7 16252929 runsNeg = true := by
  decide +kernel
theorem neg126_6_8126465 : partClear curveNeg 126 6 16515073 runsNeg = true := by
  decide +kernel
theorem neg126_5_8257537 : partClear curveNeg 126 5 16646145 runsNeg = true := by
  decide +kernel
theorem neg126_4_8323073 : partClear curveNeg 126 4 16711681 runsNeg = true := by
  decide +kernel
theorem neg126_3_8355841 : partClear curveNeg 126 3 16744449 runsNeg = true := by
  decide +kernel
theorem neg126_2_8372225 : partClear curveNeg 126 2 16760833 runsNeg = true := by
  decide +kernel
theorem neg126_1_8380417 : partClear curveNeg 126 1 16769025 runsNeg = true := by
  decide +kernel
theorem neg126_1_8384513 : partClear curveNeg 126 1 16773121 runsNeg = true := by
  decide +kernel
theorem neg126_0_8386561 : partClear curveNeg 126 0 16775169 runsNeg = true := by
  decide +kernel
theorem neg126_0_8387585 : partClear curveNeg 126 0 16776193 runsNeg = true := by
  decide +kernel
theorem neg126_0_8388097 : partClear curveNeg 126 0 16776705 runsNeg = true := by
  decide +kernel

end AsIf.Rsqrt1p
