import AsIf.MathCore.TgammaRuns

/-! `Γ(x)` for `2^-48 ≤ |x| < 1/64`. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem polar_2_112 : ∃ S, polarOk 2 12 9 4 112 S = true := ⟨[[(4, [65400])], [], [(9, [30775, 40897]), (15, [3119])]], by decide +kernel⟩

theorem polar_2_116 : ∃ S, polarOk 2 12 9 4 116 S = true := ⟨[[(11, [49127])], [], [], [(13, [22291]), (16, [23308])]], by decide +kernel⟩

theorem polar_2_120 : ∃ S, polarOk 2 12 9 4 120 S = true := ⟨[[], [(2, [24253])], [(6, [5585])]], by decide +kernel⟩

theorem polar_2_124 : ∃ S, polarOk 2 12 9 4 124 S = true := ⟨[[(5, [46885]), (8, [6314])], [(6, [53866]), (9, [55345]), (16, [58516])], [], [(1, [46210]), (2, [50005]), (14, [52441])]], by decide +kernel⟩


end AsIf.Tgamma
