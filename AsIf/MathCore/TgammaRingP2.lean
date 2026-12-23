import AsIf.MathCore.TgammaRingP0

/-! `Γ(x)` at distances below 1/8 on the right of the poles. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem ringP_3 : ringsOk false (ringSides false 42) ringP 3 1 = true := by decide +kernel

theorem ringP_4 : ringsOk false (ringSides false 42) ringP 4 1 = true := by decide +kernel

theorem ringP_5 : ringsOk false (ringSides false 42) ringP 5 1 = true := by decide +kernel


end AsIf.Tgamma
