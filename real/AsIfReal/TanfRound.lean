import AsIfReal.TanfArc
import AsIfReal.BesselJRound

/-!
From the distance to the midpoints to the rounded result.
-/

namespace AsIfReal.Tanf
open Real AsIf AsIf.Tanf Softsign AsIfReal.BesselI AsIfReal.BesselJ

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- No midpoint of 25 bits lies closer than `A` to `v`. -/
theorem far_clear {A v : ℝ} (F : ∀ h q : ℕ, 2^(h+24) ≤ v → v < 2^(h+25) → A ≤ |v - (2*q+1)*2^h| ∧ 2*A ≤ 2^h) (v0 : 2^78 ≤ v) :
    A ≤ v/2^25 ∧ ∀ {z : ℕ} {J : ℤ}, 2^24 < z → z < 2^25 → z % 2 = 1 → A ≤ |v - z*2^J| := by
  obtain ⟨n, l1, l2⟩ := exists_nat_pow_near (show (1:ℝ) ≤ v by linarith) (show (1:ℝ) < 2 by norm_num)
  have two : (1:ℝ) < 2 := by norm_num
  have n78 : 78 < n + 1 := (pow_lt_pow_iff_right₀ two).mp (lt_of_le_of_lt v0 l2)
  obtain ⟨t, rfl⟩ : ∃ t, n = t+24 := ⟨n-24, by omega⟩
  have b1 : 2^24*(2:ℝ)^t ≤ v := by rw [pow_add] at l1; linarith
  have b2 : v < 2^25*(2:ℝ)^t := by rw [show t+24+1 = t+25 by ring, pow_add] at l2; linarith
  have rt : 2*A ≤ 2^t := (F t 0 l1 l2).2
  refine ⟨by linarith, fun {z J} z0 z1 odd => ?_⟩
  have z0' : (2:ℝ)^24 + 1 ≤ z := by exact_mod_cast z0
  have z1' : (z:ℝ) + 1 ≤ 2^25 := by exact_mod_cast z1
  have G : (0:ℝ) < 2^t := by positivity
  have g0 : (0:ℝ) < 2^J := by positivity
  rcases lt_trichotomy J t with c | c | c
  · have g : (2:ℝ)^J ≤ 2^t/2 := by
      have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show J ≤ (t:ℤ) - 1 by omega)
      rwa [zpow_sub_one₀ two_ne_zero, zpow_natCast, ← div_eq_mul_inv] at this
    have m : (z:ℝ)*2^J ≤ (2^25-1)*(2^t/2) := mul_le_mul (by linarith) g g0.le (by norm_num)
    refine le_trans ?_ (le_abs_self _)
    linarith
  · rw [c, zpow_natCast]
    obtain ⟨q, hq⟩ : ∃ q, z = 2*q+1 := ⟨z/2, by omega⟩
    have := (F t q l1 l2).1
    rw [hq]; push_cast; exact this
  · have g : 2*(2:ℝ)^t ≤ 2^J := by
      have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show (t:ℤ) + 1 ≤ J by omega)
      rw [zpow_add_one₀ two_ne_zero, zpow_natCast] at this; linarith
    have m : (2^24+1)*(2*(2:ℝ)^t) ≤ z*2^J := mul_le_mul z0' g (by positivity) (by positivity)
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- Two numbers near `v` round in the same way. -/
theorem same_word {A v a b : ℝ} (F : ∀ h q : ℕ, 2^(h+24) ≤ v → v < 2^(h+25) → A ≤ |v - (2*q+1)*2^h| ∧ 2*A ≤ 2^h) (v0 : 2^78 ≤ v)
    (ha : |a-v| < A) (hb : |b-v| < A) {w : BitVec 32} (N : Nearest (a/2^110) w) :
    Nearest (b/2^110) w := by
  obtain ⟨sm, C⟩ := far_clear F v0
  have P : (0:ℝ) < 2^110 := by positivity
  refine same_side N fun i => ?_
  rw [lt_div_iff₀ P, lt_div_iff₀ P, div_lt_iff₀ P, div_lt_iff₀ P]
  rcases Stirling.cut_form i with ⟨z, j, z0, z1, o, e⟩ | h
  · have c := C (J := j+(110:ℕ)) z0 z1 o
    rw [zpow_add₀ two_ne_zero, zpow_natCast, ← mul_assoc, ← e] at c
    rcases side_of le_rfl (lt_of_lt_of_le ha c) with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rcases side_of le_rfl (lt_of_lt_of_le hb c) with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · exact .inl ⟨s1, t1⟩
      · linarith
    · rcases side_of le_rfl (lt_of_lt_of_le hb c) with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · linarith
      · exact .inr ⟨s1, t1⟩
  · left
    have t : cut i*2^110 ≤ 1 := by
      calc cut i*2^110 ≤ ((1 - 1/2^24)/2^126)*2^110 := by gcongr
        _ ≤ _ := by norm_num
    have h1 := (abs_lt.mp ha).1
    have h2 := (abs_lt.mp hb).1
    constructor <;> linarith

/-- The same for numbers of either sign: `neg` says that both are near `-v`. -/
theorem same_rounds {A v a b : ℝ} (F : ∀ h q : ℕ, 2^(h+24) ≤ v → v < 2^(h+25) → A ≤ |v - (2*q+1)*2^h| ∧ 2*A ≤ 2^h) (v0 : 2^78 ≤ v)
    (neg : Bool) (ha : |cond neg (-a) a*2^110 - v| < A) (hb : |cond neg (-b) b*2^110 - v| < A)
    {w : BitVec 32} (N : Rounds a w) : Rounds b w := by
  have sm := (far_clear F v0).1
  have P : (0:ℝ) < 2^110 := by positivity
  have pa := (abs_lt.mp ha).1
  have pb := (abs_lt.mp hb).1
  have qa : 0 < cond neg (-a) a := by by_contra c; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp c) P.le; linarith
  have qb : 0 < cond neg (-b) b := by by_contra c; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp c) P.le; linarith
  have go := fun w => same_word (w := w) F v0 ha hb
  rw [mul_div_cancel_right₀ _ P.ne', mul_div_cancel_right₀ _ P.ne'] at go
  cases neg with
  | false =>
    simp only [Bool.cond_false] at qa qb go
    rcases N with N | N
    · exact .inl ⟨qb, go _ N.2⟩
    · exact absurd N.1 (not_lt.mpr qa.le)
  | true =>
    simp only [Bool.cond_true] at qa qb go
    rcases N with N | N
    · exact absurd N.1 (not_lt.mpr (by linarith))
    · exact .inr ⟨by linarith, N.2.1, go _ N.2.2⟩

end AsIfReal.Tanf
