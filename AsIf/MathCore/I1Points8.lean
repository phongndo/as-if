import AsIf.MathCore.I1Runs

namespace AsIf.I1
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run91_0 : cellRun 91 ((cellPieces 91).take 12) = true := by decide +kernel

end AsIf.I1
