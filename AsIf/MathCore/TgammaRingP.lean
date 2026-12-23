import AsIf.MathCore.TgammaRingP1
import AsIf.MathCore.TgammaRingP2
import AsIf.MathCore.TgammaRingP3
import AsIf.MathCore.TgammaRingP4

/-! `Γ(x)` at distances below 1/8 on the right of the poles. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem ringP_points : (ringHits false 21 ringP).all pointOk = true := by decide +kernel

theorem ringP_run (i : Nat) (h : i < 21) : ∃ a c, a ≤ i ∧ i < a+c ∧ ringsOk false (ringSides false 42) ringP a c = true := by
  by_cases h0 : i < 1
  · exact ⟨0, 1, by omega, by omega, ringP_0⟩
  by_cases h1 : i < 2
  · exact ⟨1, 1, by omega, by omega, ringP_1⟩
  by_cases h2 : i < 3
  · exact ⟨2, 1, by omega, by omega, ringP_2⟩
  by_cases h3 : i < 4
  · exact ⟨3, 1, by omega, by omega, ringP_3⟩
  by_cases h4 : i < 5
  · exact ⟨4, 1, by omega, by omega, ringP_4⟩
  by_cases h5 : i < 6
  · exact ⟨5, 1, by omega, by omega, ringP_5⟩
  by_cases h6 : i < 7
  · exact ⟨6, 1, by omega, by omega, ringP_6⟩
  by_cases h7 : i < 10
  · exact ⟨7, 3, by omega, by omega, ringP_7⟩
  by_cases h10 : i < 15
  · exact ⟨10, 5, by omega, by omega, ringP_10⟩
  exact ⟨15, 6, by omega, by omega, ringP_15⟩

end AsIf.Tgamma
