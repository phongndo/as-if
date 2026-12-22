import AsIf.MathCore.LorentzPoints

/-! Inputs that the sweep skips. -/

namespace AsIf.Lorentz
open Alg

set_option Elab.async false
set_option maxRecDepth 8000

theorem negPoints0 : pointsOk curve fast true false ((runs.drop (0*10)).take 10) = true := by
  decide +kernel
theorem negPoints1 : pointsOk curve fast true false ((runs.drop (1*10)).take 10) = true := by
  decide +kernel
theorem negPoints2 : pointsOk curve fast true false ((runs.drop (2*10)).take 10) = true := by
  decide +kernel
theorem negPoints3 : pointsOk curve fast true false ((runs.drop (3*10)).take 10) = true := by
  decide +kernel
theorem negPoints4 : pointsOk curve fast true false ((runs.drop (4*10)).take 10) = true := by
  decide +kernel
theorem negPoints5 : pointsOk curve fast true false ((runs.drop (5*10)).take 10) = true := by
  decide +kernel

end AsIf.Lorentz
