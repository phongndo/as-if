import AsIfReal.Math64.DdOps
import AsIfReal.Math64.LogCore
import AsIfReal.Math64.PowSum

/-!
The logarithm of pow: `asif_m64_pow_ln` is within `9/8 * 2^-76` of `log X`, relative to `log X`.
-/

namespace AsIfReal.Math64.PowLn
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem log_series {r : ℝ} (h : |r| ≤ 1/2^7) :
    |log (1+r) - (r - r^2/2 + r^3*series r)| ≤ |r|^12*(1/12 + 1/2^6) := by
  have s := abs_log_sub_add_sum_range_le (show |-r| < 1 by
    rw [abs_neg]; exact h.trans_lt (by norm_num)) 12
  rw [abs_neg, sub_neg_eq_add] at s
  have e : ∑ i ∈ Finset.range 12, (-r)^(i+1)/((i:ℝ)+1) =
      -(r - r^2/2 + r^3*series r) + r^12/12 := by
    unfold series rest
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [e] at s
  have p : 0 ≤ |r|^12 := by positivity
  have s' : |-(r - r^2/2 + r^3*series r) + r^12/12 + log (1+r)| ≤ |r|^12*(1/2^6) := by
    refine s.trans ?_
    rw [div_le_iff₀ (by linarith), show |r|^(12+1) = |r|^12 * |r| from pow_succ _ _, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) p
  have t : |r^12/12| ≤ |r|^12*(1/12) := by
    rw [abs_div, abs_pow, abs_of_pos (show (0:ℝ) < 12 by norm_num)]; linarith
  have := abs_dif s' t
  rw [show -(r - r^2/2 + r^3*series r) + r^12/12 + log (1+r) - r^12/12 =
    log (1+r) - (r - r^2/2 + r^3*series r) by ring] at this
  linarith

theorem series_le {r : ℝ} (h : |r| ≤ 1/2^7) : |series r| ≤ 0.336 := by
  obtain ⟨s0, s1⟩ := square_le h
  have b : |rest r| ≤ 0.21 := by
    have x1 := abs_le.mp h
    have s2 : |r^2| ≤ 1/2^14 := by rwa [abs_of_nonneg s0]
    have m {A X Y Z : ℝ} (hX : |X| ≤ Y) (hA : |A| ≤ Z) : |X*A| ≤ Y*Z := by
      rw [abs_mul]; exact mul_le_mul hX hA (abs_nonneg _) ((abs_nonneg _).trans hX)
    have c (a : ℝ) (y : ℝ) (ha : |a| ≤ y) : |a| ≤ y := ha
    have t1 := abs_sum (m h (c (-1/10) (1/10) (by rw [abs_of_neg] <;> norm_num)))
      (c (1/9) (1/9) (by rw [abs_of_pos]; norm_num))
    have t2 := abs_sum (m s2 (c (1/11) (1/11) (by rw [abs_of_pos]; norm_num))) t1
    have t3 := abs_sum (m h (c (-1/8) (1/8) (by rw [abs_of_neg] <;> norm_num)))
      (c (1/7) (1/7) (by rw [abs_of_pos]; norm_num))
    have t4 := abs_sum (m h (c (-1/6) (1/6) (by rw [abs_of_neg] <;> norm_num)))
      (c (1/5) (1/5) (by rw [abs_of_pos]; norm_num))
    have t5 := abs_sum (m (m s2 s2) t2) (abs_sum (m s2 t3) t4)
    unfold rest
    exact t5.trans (by norm_num)
  have m : |r*(-1/4)| ≤ 1/2^9 := by
    rw [abs_mul, show |(-1/4:ℝ)| = 1/4 by rw [abs_of_neg] <;> norm_num]; linarith
  have m' : |r^2*rest r| ≤ 1/2^14*0.21 := by
    rw [abs_mul, abs_of_nonneg s0]
    exact mul_le_mul s1 b (abs_nonneg _) (by positivity)
  have := abs_sum (show |(1/3:ℝ)| ≤ 1/3 by rw [abs_of_pos]; norm_num) (abs_sum m m')
  unfold series
  exact this.trans (by norm_num)

theorem series_size {r : ℝ} (r7 : |r| ≤ 1/2^7) :
    |r - r^2/2 + r^3*series r - r| ≤ 0.51*|r|^2 := by
  have a : |r^3*series r| ≤ 1/2^7*|r|^2*0.336 := by
    rw [abs_mul, abs_pow, show |r|^3 = |r| * |r|^2 by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right r7 (by positivity)) (series_le r7) (abs_nonneg _)
      (by positivity)
  have b : |r^2/2| ≤ |r|^2/2 := by rw [abs_div, abs_two, abs_pow]
  have c := abs_dif a b
  rw [show r^3*series r - r^2/2 = r - r^2/2 + r^3*series r - r by ring] at c
  have : 0 ≤ |r|^2 := by positivity
  linarith

/-- The errors next to 1, where the logarithm is as small as `r`. -/
theorem near_one {r D : ℝ} (r7 : |r| ≤ 1/2^7) (r60 : 1/2^60 ≤ |r|)
    (hd : |D - (r - r^2/2 + r^3*series r)| ≤
      (0.262*(|r| * |r|^3) + 9*|r|^3/2^53 + 20*|r|/2^53 + 5*0)/2^53 + 60*tiny) :
    |D - Real.log (1+r)| ≤ 9/8*|Real.log (1+r)|/2^76 := by
  have t := tiny_small
  have s := log_series r7
  have z := series_size r7
  have r0 := abs_nonneg r
  have p2 : |r|^2 ≤ |r|/2^7 := by rw [pow_two]; nlinarith
  have p3 : |r|^3 ≤ |r|/2^14 := by
    rw [show |r|^3 = |r|^2 * |r| by ring]; nlinarith [pow_nonneg r0 2]
  have p4 : |r| * |r|^3 ≤ |r|/2^21 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ r0 r7 3).trans (by norm_num)) r0
  have p12 : |r|^12 ≤ |r|/2^77 := by
    rw [show |r|^12 = |r|^11 * |r| by ring, div_eq_mul_inv, mul_comm |r|]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ r0 r7 11).trans (by norm_num)) r0
  generalize r - r^2/2 + r^3*series r = S at *
  generalize Real.log (1+r) = L at *
  have e := abs_dif hd s
  rw [show D - S - (L - S) = D - L by ring] at e
  have big := abs_dif (abs_dif (le_refl |L|) s) z
  rw [show L - (L - S) - (S - r) = r by ring] at big
  linarith

/-- The errors elsewhere. -/
theorem elsewhere {r D w v L V A T : ℝ} (r7 : |r| ≤ 1/2^7)
    (hg : |w + v + Real.log (1+r) - L| ≤ T)
    (hd : |D - (w + v + (r - r^2/2 + r^3*series r))| ≤
        (0.262*(|r| * |r|^3) + 9*|r|^3/2^53 + 20*A/2^53 + 5*V)/2^53 + 60*tiny) :
    |D - L| ≤ (0.0082 + (20*A/2^53 + 5*V)*2^23)/2^76 + 1/2^87 + T := by
  have t := tiny_small
  have s := log_series r7
  have r0 := abs_nonneg r
  have p3 : |r|^3 ≤ 1/2^21 := (pow_le_pow_left₀ r0 r7 3).trans (by norm_num)
  have p4 : |r| * |r|^3 ≤ 1/2^28 := by
    refine (mul_le_mul r7 p3 (by positivity) (by positivity)).trans (by norm_num)
  have p12 : |r|^12 ≤ 1/2^84 := (pow_le_pow_left₀ r0 r7 12).trans (by norm_num)
  generalize r - r^2/2 + r^3*series r = S at *
  generalize Real.log (1+r) = M at *
  have e := abs_sum (abs_dif hd s) hg
  rw [show D - (w + v + S) - (M - S) + (w + v + M - L) = D - L by ring] at e
  linarith

/-- **The logarithm for pow.** `X` is the number that `n` stands for. -/
theorem pow_ln {n : Sscaled} (m1 : 2^52 ≤ n.m.toNat) (m2 : n.m.toNat < 2^53)
    (e1 : n.e.toNat ≤ 2097) {X : ℝ} (hX : X = n.m.toNat * 2^((n.e.toNat : ℤ) - 1126))
    (ne : X ≠ 1) :
    Approx (1/2^52) (9/8/2^76) (asif_m64_pow_ln n) (Real.log X) := by
  obtain ⟨w, v, r, form, fw, fv, fr, r7, h⟩ := LogCore.reduced m1 m2 e1 hX ne
  have form : asif_m64_pow_ln n = total w v r := by
    unfold asif_m64_pow_ln
    rw [form]
    rfl
  rw [form]
  clear form
  have t3 := tiny_small
  have done {D : Sdd} (h : finiteDD D ∧ |real64 D.lo| ≤ |realDD D|/2^53 ∧
      |realDD D - Real.log X| ≤ 9/8*|Real.log X|/2^76) :
      Approx (1/2^52) (9/8/2^76) D (Real.log X) := by
    obtain ⟨a, b, c⟩ := h
    refine ⟨⟨a, ?_⟩, c.trans (le_of_eq (by ring))⟩
    have := abs_add_le (real64 D.hi) (real64 D.lo)
    unfold realDD at b
    linarith [abs_nonneg (real64 D.hi)]
  apply done
  rcases h with ⟨ew, ev, r60, lX⟩ | ⟨size, order, wr, wA, v1, hg, h⟩
  · have s := sum_near (A := |real64 r|) (V := 0) fw fv fr r7 (by rw [ew]; simp)
      (r7.trans (by norm_num)) (by rw [ev]; simp) (.inr ew)
      (by rw [ew]; simp only [zero_add]; linarith [abs_nonneg (real64 r)])
      (by rw [ew]; simp only [zero_add]; linarith)
    rw [ew, ev, zero_add, zero_add] at s
    rw [lX]
    exact ⟨s.1, s.2.1, near_one r7 r60 s.2.2⟩
  · rcases h with ⟨A1, V1, hg⟩ | far
    · have s := sum_near (A := 1) (V := 1/2^43) fw fv fr r7 A1 (by norm_num) V1 order
        (by linarith) (by linarith)
      have e := elsewhere r7 hg s.2.2
      exact ⟨s.1, s.2.1, by linarith⟩
    · have s := sum_near (A := 2^10) (V := 1/2^33) fw fv fr r7 wA (by norm_num) v1 order
        (by linarith) (by linarith)
      have e := elsewhere r7 hg s.2.2
      exact ⟨s.1, s.2.1, by linarith⟩

end AsIfReal.Math64.PowLn
