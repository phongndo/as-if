import AsIf.MathCore.TgammaRingP0

/-! `Γ(x)` at distances below 1/8 on the right of the poles. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem ringP_0 : ringsOk false (ringSides false 42) ringP 0 1 = true := by decide +kernel

theorem ringP_1 : ringsOk false (ringSides false 42) ringP 1 1 = true := by decide +kernel

theorem ringP_2 : ringsOk false (ringSides false 42) ringP 2 1 = true := by decide +kernel


end AsIf.Tgamma
