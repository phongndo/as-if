import AsIf.MathCore.K0eRuns

namespace AsIf.K0e
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear815_s_0 : slice true 29 0 815 ((cellPieces 815).take 4) = true := by decide +kernel

end AsIf.K0e
