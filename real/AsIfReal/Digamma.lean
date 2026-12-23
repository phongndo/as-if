import AsIfReal.DigammaOn
import AsIfReal.DigammaBinades

/-!
`digammaf` is correctly rounded: for every finite input that is not a pole the result is the rounded value of the logarithmic derivative of
`Real.Gamma`.
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane Digamma Stirling

/-- **`as_if_digammaf_cr` is correctly rounded** at every finite input that is not 0 or a negative integer. At these poles the definition gives 0,
and `digammaf_special` states the results of the code. -/
theorem digammaf_correct {x : W} (fx : finite x) (np : ∀ n : ℕ, real x ≠ -n) : Rounds (digamma (real x)) (as_if_digammaf_cr x) := by
  change Right x
  unfold finite at fx
  rw [F_sign, F_inf] at fx
  by_cases h0 : x.toNat % 2^31 ≤ 0x200000
  · exact infinite_right (fun h => np 0 (by rw [h, Nat.cast_zero, neg_zero])) h0
  by_cases h1 : x.toNat % 2^31 < 82*2^23
  · exact lowRight.right (by omega) h1
  obtain ⟨c, hc⟩ : ∃ c, c = x.toNat % 2^31/2^23 - 63 := ⟨_, rfl⟩
  have e : x.toNat % 2^31/2^23 = c + 63 := by omega
  by_cases s : 2^31 ≤ x.toNat
  · refine On.word (neg := true) ?_ (decide_eq_true s).symm e (by omega) np
    by_cases h2 : 87 ≤ c
    · exact on_ints h2 (by omega)
    · exact negRight (by omega) (by omega)
  · exact On.word (neg := false) (posRight (by omega) (by omega)) (decide_eq_false s).symm e (by omega) np

end AsIfReal
