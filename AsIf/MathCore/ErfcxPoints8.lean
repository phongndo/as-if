import AsIf.MathCore.ErfcxRuns

namespace AsIf.Erfcx
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem far_runs89 : farRunsOf 89 = true := by decide +kernel

end AsIf.Erfcx
