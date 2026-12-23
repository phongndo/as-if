import AsIfReal.TrigSincDeep
import AsIfReal.TrigSincRun
import AsIf.MathCore.TrigSincTable

/-!
The main branch of `sincf` on the binade `t` (`2^(23-t) ≤ x < 2^(24-t)`, `x = M/2^t`, not an integer) rounds
`sin(πx)/(πx)` correctly when the runs of the sweep and the checks of the table pass: a lane far from the midpoints
carries the C result (`main_near`, relative error `182*2^-48`) and the exact value to the same word, and the table
checks the rest.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane
open AsIf.TrigSinc
open AsIfReal.Softsign (dv)
open Real

set_option maxRecDepth 10000

/-- `sin(πx)/(πx)` in the units of a lane. -/
theorem lv_scale {t M : ℕ} (t2 : t ≤ 28) (hM : 0 < M) :
    lv t M * 2^111 = Real.sin (π*(M/2^t))/(π*(M/2^t)) * 2^(135-t) := by
  unfold lv
  have M0 : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : (2:ℝ)^(135-t) = 2^135/2^t := by rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  rw [e, show (M:ℝ)*(π/2^t) = π*(M/2^t) by ring]
  field_simp

/-- A lane far from the midpoints. -/
theorem far_rounds {t M : ℕ} (t1 : 1 ≤ t) (t2 : t ≤ 28) (m1 : 2^23 ≤ M) (m2 : M < 2^24)
    (r0 : (M:ℤ) - nOf t M*2^t ≠ 0) {V : ℤ} (hV : |(V:ℝ)/2^111 - lv t M| ≤ 1/2^45*|lv t M| + 1/2^49)
    (F : Far V.natAbs) : Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) (mainOf t M) := by
  obtain ⟨q, eq, R⟩ := main_near t1 t2 m1 m2 r0
  have sc := lv_scale t2 (by omega : 0 < M)
  generalize Real.sin (π*(M/2^t))/(π*(M/2^t)) = v at R sc ⊢
  have K : (0:ℝ) < 2^(135-t) := by positivity
  set B := v*2^(135-t)
  set X := |(V:ℝ)|
  have na : ((V.natAbs : ℕ) : ℝ) = X := (AsIfReal.Softsign.abs_int V).symm
  have big : (2:ℝ)^92 ≤ X := by rw [← na]; exact_mod_cast F.big
  -- the lane
  have hb' : |(V:ℝ) - B| ≤ |B|/2^45 + 2^62 := by
    have P : (0:ℝ) < 2^111 := by positivity
    have k : |(V:ℝ) - B| = |(V:ℝ)/2^111 - lv t M| * 2^111 := by
      rw [← sc, show (V:ℝ) - lv t M * 2^111 = ((V:ℝ)/2^111 - lv t M) * 2^111 by
        rw [sub_mul, div_mul_cancel₀ _ P.ne'], abs_mul, abs_of_pos P]
    have hB : |B| = |lv t M| * 2^111 := by rw [← sc, abs_mul, abs_of_pos P]
    calc |(V:ℝ) - B| = |(V:ℝ)/2^111 - lv t M| * 2^111 := k
      _ ≤ (1/2^45 * |lv t M| + 1/2^49) * 2^111 := mul_le_mul_of_nonneg_right hV P.le
      _ = |B|/2^45 + 2^62 := by rw [hB]; ring
  have Y0 := abs_nonneg B
  have YX : |B| ≤ 101/100*X := by
    have := abs_sub_abs_le_abs_sub B (V:ℝ)
    rw [abs_sub_comm] at this
    have : (2:ℝ)^62 ≤ X/2^30 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hb : |B - V| < room X := by
    unfold room
    rw [abs_sub_comm]
    linarith
  -- the C result
  have hq := R.err
  have ha : |dv q * 2^(135-t) - V| < room X := by
    have k : |dv q * 2^(135-t) - B| ≤ 182/2^48 * |B| := by
      rw [show dv q * 2^(135-t) - B = (dv q - v) * 2^(135-t) by ring, abs_mul, abs_of_pos K,
        show |B| = |v| * 2^(135-t) by rw [abs_mul, abs_of_pos K]]
      have := mul_le_mul_of_nonneg_right hq K.le
      linarith
    have := abs_sub_le (dv q * 2^(135-t)) B (V:ℝ)
    have hbv : |B - V| ≤ |B|/2^45 + 2^62 := by rw [abs_sub_comm]; exact hb'
    unfold room
    linarith
  have B0 : 0 < |B| := by
    have := abs_sub_abs_le_abs_sub (V:ℝ) B
    linarith
  have v0 : v ≠ 0 := by
    intro c
    have : B = 0 := by rw [show B = v * 2^(135-t) from rfl, c, zero_mul]
    rw [this, abs_zero] at B0; exact lt_irrefl _ B0
  have ne : real q.hi + real q.lo ≠ 0 := by
    intro c
    have : dv q = 0 := c
    rw [this, zero_sub, abs_neg] at hq
    have : |v| ≤ 182/2^48 * |v| := hq
    have := abs_pos.mpr v0
    linarith
  have N := AsIfReal.Softsign.nearest_sum R.ok.hi R.ok.lo ne
  rw [← eq] at N
  have N' : Rounds (dv q*2^(135-t)/2^(135-t)) (mainOf t M) := by
    rw [mul_div_cancel_right₀ _ K.ne']; exact N
  have := rounds_same F (by omega : 135 - t ≤ 174) ha hb N'
  rwa [mul_div_cancel_right₀ _ K.ne'] at this

/-- An input that is not an integer is not a multiple of `2^t`. -/
theorem mod_ne {t M : ℕ} (R : Reduced t M) (r0 : (M:ℤ) - nOf t M*2^t ≠ 0) : M % 2^t ≠ 0 := by
  intro h
  apply r0
  have d : (2^t : ℤ) ∣ (M:ℤ) - nOf t M*2^t := by
    have : (2^t : ℤ) ∣ (M:ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h
    exact dvd_sub this (dvd_mul_left _ _)
  obtain ⟨c, hc⟩ := d
  have hh := R.half
  rw [hc, Int.natAbs_mul, Int.natAbs_pow, show (2:ℤ).natAbs = 2 from rfl] at hh
  have : c.natAbs = 0 := by
    by_contra n
    have : 2^t*1 ≤ 2^t*c.natAbs := Nat.mul_le_mul_left _ (by omega)
    have : 0 < 2^t := Nat.two_pow_pos t
    omega
  rw [hc, Int.natAbs_eq_zero.mp this, mul_zero]

/-- What a lane of the sweep says, for an input that is not an integer. -/
theorem seen_rounds {t M : ℕ} (t1 : 1 ≤ t) (t2 : t ≤ 28) (m1 : 2^23 ≤ M) (m2 : M < 2^24)
    (r0 : (M:ℤ) - nOf t M*2^t ≠ 0) (hH : (hardList t).contains M = false) (S : Seen (deepOf t) t M)
    (D : (deepList t).all (deepOk t) = true) :
    Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) (mainOf t M) := by
  obtain ⟨V, hV, far | dp⟩ := S
  · exact far_rounds t1 t2 m1 m2 r0 hV far
  · unfold deepOf at dp
    rw [Bool.or_eq_true, Bool.or_eq_true, hH] at dp
    rcases dp with (z | c) | c
    · exact absurd (Nat.eq_of_beq_eq_true z) (mod_ne (reduced t1 t2 m1 m2) r0)
    · exact absurd c Bool.false_ne_true
    · rw [List.all_eq_true] at D
      exact deep_sound t1 t2 m1 m2 r0 (D M (List.contains_iff_mem.mp c))

/-- **The binade `t`**, from the runs and the table, for the inputs that the C code does not take from its table. -/
theorem binade_ok {t : ℕ} (t1 : 1 ≤ t) (t2 : t ≤ 28) (hs : ∀ k < 8, run (deepOf t) t (32*k) 32 = true)
    (D : (deepList t).all (deepOk t) = true) {M : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24)
    (r0 : (M:ℤ) - nOf t M*2^t ≠ 0) (hH : (hardList t).contains M = false) :
    Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) (mainOf t M) := by
  have R := reduced t1 t2 m1 m2
  have nz := mod_ne R r0
  obtain ⟨k, i, hk, hi, hM⟩ : ∃ k i, k < 8 ∧ i < 2^15*32 ∧ M = 2^23 + 2^15*(32*k) + i :=
    ⟨(M - 2^23)/2^20, (M - 2^23) % 2^20, by omega, by omega, by omega⟩
  have S := run_ok t2 (by omega : 32*k + 32 ≤ 256) (hs k hk) i hi (fun _ => by rw [← hM]; exact nz)
  rw [← hM] at S
  exact seen_rounds t1 t2 m1 m2 r0 hH S D

end AsIfReal.TrigSinc
