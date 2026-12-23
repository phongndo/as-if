import AsIf.MathCore.TgammaRingN1
import AsIf.MathCore.TgammaRingN2
import AsIf.MathCore.TgammaRingN3
import AsIf.MathCore.TgammaRingN4

/-! `Γ(x)` at distances below 1/8 on the left of the poles. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

theorem ringN_points : (ringHits true 20 ringN).all pointOk = true := by decide +kernel

theorem ringN_run (i : Nat) (h : i < 20) : ∃ a c, a ≤ i ∧ i < a+c ∧ ringsOk true (ringSides true 41) ringN a c = true := by
  by_cases h0 : i < 1
  · exact ⟨0, 1, by omega, by omega, ringN_0⟩
  by_cases h1 : i < 2
  · exact ⟨1, 1, by omega, by omega, ringN_1⟩
  by_cases h2 : i < 3
  · exact ⟨2, 1, by omega, by omega, ringN_2⟩
  by_cases h3 : i < 4
  · exact ⟨3, 1, by omega, by omega, ringN_3⟩
  by_cases h4 : i < 5
  · exact ⟨4, 1, by omega, by omega, ringN_4⟩
  by_cases h5 : i < 6
  · exact ⟨5, 1, by omega, by omega, ringN_5⟩
  by_cases h6 : i < 7
  · exact ⟨6, 1, by omega, by omega, ringN_6⟩
  by_cases h7 : i < 10
  · exact ⟨7, 3, by omega, by omega, ringN_7⟩
  by_cases h10 : i < 15
  · exact ⟨10, 5, by omega, by omega, ringN_10⟩
  exact ⟨15, 5, by omega, by omega, ringN_15⟩

end AsIf.Tgamma
