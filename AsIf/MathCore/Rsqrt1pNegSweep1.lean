import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a negative `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem neg102_15_0 : partClear curveNeg 102 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg102_15_4194304 : partClear curveNeg 102 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg103_15_0 : partClear curveNeg 103 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg103_15_4194304 : partClear curveNeg 103 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg104_15_0 : partClear curveNeg 104 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg104_15_4194304 : partClear curveNeg 104 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg105_15_0 : partClear curveNeg 105 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg105_15_4194304 : partClear curveNeg 105 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg106_15_0 : partClear curveNeg 106 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg106_15_4194304 : partClear curveNeg 106 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg107_15_0 : partClear curveNeg 107 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg107_15_4194304 : partClear curveNeg 107 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg108_15_0 : partClear curveNeg 108 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg108_15_4194304 : partClear curveNeg 108 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg109_15_0 : partClear curveNeg 109 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg109_15_4194304 : partClear curveNeg 109 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg110_15_0 : partClear curveNeg 110 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg110_15_4194304 : partClear curveNeg 110 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg111_15_0 : partClear curveNeg 111 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg111_15_4194304 : partClear curveNeg 111 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg112_15_0 : partClear curveNeg 112 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg112_15_4194304 : partClear curveNeg 112 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg113_15_0 : partClear curveNeg 113 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg113_15_4194304 : partClear curveNeg 113 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg114_15_0 : partClear curveNeg 114 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg114_15_4194304 : partClear curveNeg 114 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg115_15_0 : partClear curveNeg 115 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg115_15_4194304 : partClear curveNeg 115 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg116_15_0 : partClear curveNeg 116 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg116_15_4194304 : partClear curveNeg 116 15 12582912 runsNeg = true := by
  decide +kernel
theorem neg117_15_0 : partClear curveNeg 117 15 8388608 runsNeg = true := by
  decide +kernel
theorem neg117_15_4194304 : partClear curveNeg 117 15 12582912 runsNeg = true := by
  decide +kernel

end AsIf.Rsqrt1p
