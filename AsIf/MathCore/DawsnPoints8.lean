import AsIf.MathCore.DawsnRuns

namespace AsIf.Dawsn
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem far_runs100 : farRunsOf 100 = true := by decide +kernel

end AsIf.Dawsn
