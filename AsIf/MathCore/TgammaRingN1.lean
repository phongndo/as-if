import AsIf.MathCore.TgammaRingN0

/-! `Γ(x)` at distances below 1/8 on the left of the poles. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem ringN_0 : ringsOk true (ringSides true 41) ringN 0 1 = true := by decide +kernel

theorem ringN_1 : ringsOk true (ringSides true 41) ringN 1 1 = true := by decide +kernel

theorem ringN_2 : ringsOk true (ringSides true 41) ringN 2 1 = true := by decide +kernel


end AsIf.Tgamma
