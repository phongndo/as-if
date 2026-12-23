import AsIf.MathCore.TgammaRingN0

/-! `Γ(x)` at distances below 1/8 on the left of the poles. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem ringN_3 : ringsOk true (ringSides true 41) ringN 3 1 = true := by decide +kernel

theorem ringN_4 : ringsOk true (ringSides true 41) ringN 4 1 = true := by decide +kernel

theorem ringN_5 : ringsOk true (ringSides true 41) ringN 5 1 = true := by decide +kernel


end AsIf.Tgamma
