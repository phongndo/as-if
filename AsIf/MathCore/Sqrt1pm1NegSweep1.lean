import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a negative `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem neg102_15 : curveClear curveNeg 102 15 runsNeg = true := by decide +kernel
theorem neg103_15 : curveClear curveNeg 103 15 runsNeg = true := by decide +kernel
theorem neg104_15 : curveClear curveNeg 104 15 runsNeg = true := by decide +kernel
theorem neg105_15 : curveClear curveNeg 105 15 runsNeg = true := by decide +kernel
theorem neg105_0 : curveClear curveNeg 105 0 runsNeg = true := by decide +kernel
theorem neg106_15 : curveClear curveNeg 106 15 runsNeg = true := by decide +kernel
theorem neg106_1 : curveClear curveNeg 106 1 runsNeg = true := by decide +kernel
theorem neg107_15 : curveClear curveNeg 107 15 runsNeg = true := by decide +kernel
theorem neg107_2 : curveClear curveNeg 107 2 runsNeg = true := by decide +kernel
theorem neg108_15 : curveClear curveNeg 108 15 runsNeg = true := by decide +kernel
theorem neg108_3 : curveClear curveNeg 108 3 runsNeg = true := by decide +kernel
theorem neg109_15 : curveClear curveNeg 109 15 runsNeg = true := by decide +kernel
theorem neg109_4 : curveClear curveNeg 109 4 runsNeg = true := by decide +kernel
theorem neg110_15 : curveClear curveNeg 110 15 runsNeg = true := by decide +kernel
theorem neg110_5 : curveClear curveNeg 110 5 runsNeg = true := by decide +kernel
theorem neg111_15 : curveClear curveNeg 111 15 runsNeg = true := by decide +kernel
theorem neg111_6 : curveClear curveNeg 111 6 runsNeg = true := by decide +kernel
theorem neg112_15 : curveClear curveNeg 112 15 runsNeg = true := by decide +kernel
theorem neg112_7 : curveClear curveNeg 112 7 runsNeg = true := by decide +kernel
theorem neg113_15 : curveClear curveNeg 113 15 runsNeg = true := by decide +kernel
theorem neg113_8 : curveClear curveNeg 113 8 runsNeg = true := by decide +kernel
theorem neg114_15 : curveClear curveNeg 114 15 runsNeg = true := by decide +kernel
theorem neg114_9 : curveClear curveNeg 114 9 runsNeg = true := by decide +kernel
theorem neg115_15 : curveClear curveNeg 115 15 runsNeg = true := by decide +kernel
theorem neg115_10 : curveClear curveNeg 115 10 runsNeg = true := by decide +kernel
theorem neg116_15 : curveClear curveNeg 116 15 runsNeg = true := by decide +kernel
theorem neg116_11 : curveClear curveNeg 116 11 runsNeg = true := by decide +kernel
theorem neg117_15 : curveClear curveNeg 117 15 runsNeg = true := by decide +kernel
theorem neg117_12 : curveClear curveNeg 117 12 runsNeg = true := by decide +kernel
theorem neg118_15 : curveClear curveNeg 118 15 runsNeg = true := by decide +kernel
theorem neg118_13 : curveClear curveNeg 118 13 runsNeg = true := by decide +kernel
theorem neg119_15 : curveClear curveNeg 119 15 runsNeg = true := by decide +kernel
theorem neg119_14 : curveClear curveNeg 119 14 runsNeg = true := by decide +kernel
theorem neg120_15 : curveClear curveNeg 120 15 runsNeg = true := by decide +kernel
theorem neg121_15 : curveClear curveNeg 121 15 runsNeg = true := by decide +kernel
theorem neg122_15 : curveClear curveNeg 122 15 runsNeg = true := by decide +kernel
theorem neg123_15 : curveClear curveNeg 123 15 runsNeg = true := by decide +kernel
theorem neg124_14 : curveClear curveNeg 124 14 runsNeg = true := by decide +kernel
theorem neg125_13 : curveClear curveNeg 125 13 runsNeg = true := by decide +kernel
theorem neg126_0 : curveClear curveNeg 126 0 runsNeg = true := by decide +kernel

end AsIf.Sqrt1pm1
