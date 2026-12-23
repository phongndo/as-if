import AsIfReal.TrigammaPairs
import AsIfReal.DigammaTurn
import AsIf.MathCore.TrigammaLeft

/-! The error of `as_if_trigammaf_cr` for negative inputs. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Trigamma Real
open AsIfReal.Softsign AsIfReal.Stirling

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x w : W} {a d φ c p : ℝ}

/-- A relative bound of the error of the sine of `π*w`, in units of `2^-48`. -/
noncomputable def sineLoss (w : ℝ) : ℝ :=
  if w ≤ 1/2^8 then 825/10 else if w < 1/32 then 1682/10 else if w < 1/8 then 65 else 433/10

theorem sineLoss_range (w : ℝ) : 433/10 ≤ sineLoss w ∧ sineLoss w ≤ 1682/10 := by
  unfold sineLoss; split_ifs <;> norm_num

/-- The bound of the sine for the first quarter. -/
theorem sine_loss {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1/4) : Digamma.sinLoss (π*t) ≤ sineLoss t*Real.sin (π*t) := by
  obtain ⟨p0, p1⟩ := Digamma.pi_bounds
  have q0 : 31415/10000*t ≤ π*t := by gcongr
  have q1 : π*t ≤ 31416/10000*t := by gcongr
  have s := Digamma.sin_low (φ := π*t) (by positivity)
  obtain ⟨φ, e⟩ : ∃ φ, φ = π*t := ⟨_, rfl⟩
  rw [← e] at q0 q1 s ⊢
  have φp : 0 < φ := by linarith
  have low {k m : ℝ} (k0 : 0 ≤ k) (h : φ ≤ m) : k*(φ*(1 - m^2/6)) ≤ k*Real.sin φ := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ s) k0
    gcongr
  unfold sineLoss
  split_ifs with c1 c2 c3
  · have l := low (k := 825/10) (m := 1/80) (by norm_num) (by norm_num at *; linarith)
    unfold Digamma.sinLoss
    rw [ite_eq_left (by norm_num at *; linarith)]
    norm_num at *; linarith
  · have l := low (k := 1682/10) (m := 9818/100000) (by norm_num) (by norm_num at *; linarith)
    unfold Digamma.sinLoss
    split <;> norm_num at * <;> linarith
  · have m : Digamma.sinLoss φ = 2943/100*φ + 3377/1000 := by
      unfold Digamma.sinLoss; rw [ite_eq_right (by norm_num at *; linarith)]
    rw [m]
    rcases le_total φ (1/5) with g | g
    · have l := low (k := 65) (by norm_num) g
      norm_num at *; linarith
    · have l := low (k := 65) (m := 3928/10000) (by norm_num) (by norm_num at *; linarith)
      norm_num at *; linarith
  · have m : Digamma.sinLoss φ = 2943/100*φ + 3377/1000 := by
      unfold Digamma.sinLoss; rw [ite_eq_right (by norm_num at *; linarith)]
    have l := low (k := 433/10) (m := 7854/10000) (by norm_num) (by norm_num at *; linarith)
    rw [m]
    norm_num at *; linarith

theorem cosine_loss {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/4) : Digamma.cosLoss (π*t) ≤ 433/10*Real.cos (π*t) := by
  obtain ⟨p0, p1⟩ := Digamma.pi_bounds
  have pp := Real.pi_pos
  have q0 : 0 ≤ π*t := by positivity
  have q1 : π*t ≤ π/4 := by nlinarith
  have c := Real.cos_le_cos_of_nonneg_of_le_pi q0 (by linarith) q1
  rw [Real.cos_pi_div_four] at c
  have r : (7071/10000:ℝ) ≤ √2/2 := by
    have : (14142/10000:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have q2 : (π*t)^2 ≤ (7854/10000)^2 := by gcongr; linarith
  unfold Digamma.cosLoss
  norm_num at *; linarith

/-- **The sine in the reflection.** -/
theorem sine_word (f : finite w) (h0 : 1/2^26 ≤ real w) (h1 : real w ≤ 1/2) :
    Is (sineOf w) (Real.sin (π*real w)) (sineLoss (real w)/2^48*Real.sin (π*real w)) := by
  obtain ⟨p0, p1⟩ := Digamma.pi_bounds
  have w0 : 0 < real w := lt_of_lt_of_le (by positivity) h0
  have T : (0:ℝ) < 2^149 := by positivity
  have q : finite 0x3e800000#32 ∧ val 0x3e800000#32 = 2^147 := by unfold finite; decide +kernel
  rcases le_or_gt (real w) (1/4) with c | c
  · have le : fle w 0x3e800000#32 = true := by
      rw [AsIf.MathCore.fle_iff f q.1, q.2]
      unfold real at c; rw [div_le_iff₀ T] at c
      have : (val w : ℝ) ≤ 2^147 := c.trans (by norm_num)
      exact_mod_cast this
    have q0 : 31415/10000*real w ≤ π*real w := by gcongr
    have q1 : π*real w ≤ 31416/10000*real w := by gcongr
    have i := (Digamma.fraction_near (Digamma.angle f (le_trans (by norm_num) h0) c) (by norm_num at *; linarith) (by norm_num at *; linarith)).1
    unfold sineOf
    rw [le, Bool.cond_true]
    exact i.mono (le_of_le_of_eq (div_le_div_of_nonneg_right (sine_loss w0 c) (by positivity)) (by ring))
  have loss : sineLoss (real w) = 433/10 := by
    unfold sineLoss
    rw [ite_eq_right (by norm_num at *; linarith), ite_eq_right (by norm_num at *; linarith), ite_eq_right (by norm_num at *; linarith)]
  have g : (2^147:ℤ) < val w := by
    unfold real at c; rw [lt_div_iff₀ T] at c
    have : (2^147:ℝ) < val w := lt_of_eq_of_lt (by norm_num) c
    exact_mod_cast this
  have g1 : val w ≤ 2^148 := by
    unfold real at h1; rw [div_le_iff₀ T] at h1
    have : (val w : ℝ) ≤ 2^148 := h1.trans (by norm_num)
    exact_mod_cast this
  have gt : fle w 0x3e800000#32 = false := by
    rw [Bool.eq_false_iff, ne_eq, AsIf.MathCore.fle_iff f q.1, q.2]; exact not_le.mpr g
  have wh : finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148 := by unfold finite; decide +kernel
  -- The complement is exact.
  obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain f (e := 124) (by omega) : 2^124 ∣ (val w).natAbs)
  have diff : val 0x3f000000#32 - val w = (2^24 - k)*2^124 := by rw [wh.2, hk]; push_cast; ring
  obtain ⟨fd, ed⟩ := fsub_exact wh.1 f (fits_of (2^24 - k).natAbs 124 (by rw [diff, Int.natAbs_mul, Int.natAbs_pow]; rfl)
    (by push_cast at hk; omega) (by norm_num))
  have rd : real (fsub 0x3f000000#32 w) = 1/2 - real w := by
    unfold real; rw [ed, wh.2]; push_cast; ring
  rw [loss, show π*real w = π/2 - π*(1/2 - real w) by ring, Real.sin_pi_div_two_sub]
  by_cases half : k = 2^24
  · have e0 : real w = 1/2 := by unfold real; rw [hk, half]; push_cast; norm_num
    have ew : w = 0x3f000000#32 := word_eq f wh.1 (by rw [wh.2, hk, half]; norm_num) (by omega)
    rw [e0, ew]
    have k : sineOf 0x3f000000#32 = ⟨0x3f800000#32, 0#32⟩ ∨ sineOf 0x3f000000#32 = ⟨0x3f800000#32, 0x80000000#32⟩ := by decide +kernel
    have o : Is (sineOf 0x3f000000#32) 1 0 := by
      rcases k with k | k <;> rw [k]
      · exact pair_one
      · have := pair_const (h := 0x3f800000#32) (l := 0x80000000#32) (y := 1) (e := 0) (by unfold finite; decide +kernel)
          (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
        simpa using this
    simpa using o.mono (by norm_num : (0:ℝ) ≤ 433/10/2^48*1)
  unfold sineOf
  rw [gt, Bool.cond_false]
  have b0 : 1/2^25 ≤ real (fsub 0x3f000000#32 w) := by
    unfold real; rw [ed, diff, le_div_iff₀ T]
    have : (1:ℤ) ≤ 2^24 - k := by push_cast at hk; omega
    have : (1:ℝ) ≤ 2^24 - k := by exact_mod_cast this
    push_cast; norm_num at *; linarith
  have b1 : real (fsub 0x3f000000#32 w) ≤ 1/4 := by rw [rd]; linarith
  have w0 : 0 < real (fsub 0x3f000000#32 w) := lt_of_lt_of_le (by positivity) b0
  have q0 : 31415/10000*real (fsub 0x3f000000#32 w) ≤ π*real (fsub 0x3f000000#32 w) := by gcongr
  have q1 : π*real (fsub 0x3f000000#32 w) ≤ 31416/10000*real (fsub 0x3f000000#32 w) := by gcongr
  have i := (Digamma.fraction_near (Digamma.angle fd (le_trans (by norm_num) b0) b1) (by norm_num at *; linarith) (by norm_num at *; linarith)).2
  have l := cosine_loss w0.le b1
  rw [rd] at i l
  exact i.mono (le_of_le_of_eq (div_le_div_of_nonneg_right l (by positivity)) (by ring))

/-- `π^2/sin (π*r)^2`. -/
noncomputable def csc (r : ℝ) : ℝ := π^2/(Real.sin (π*r))^2

theorem csc_abs (r : ℝ) : csc |r| = csc r := by
  unfold csc
  rcases abs_choice r with e | e <;> rw [e]
  rw [mul_neg, Real.sin_neg, neg_sq]

theorem csc_int (r : ℝ) (n : ℤ) : csc (r + n) = csc r := by
  unfold csc
  rw [show π*(r + n) = π*r + n*π by ring, Real.sin_add_int_mul_pi, mul_pow]
  rw [show ((-1:ℝ)^n)^2 = 1 by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp, one_mul]

theorem sine_pos (h0 : 1/2^26 ≤ d) (h1 : d ≤ 1/2) : 1/2^25 ≤ Real.sin (π*d) ∧ Real.sin (π*d) ≤ π*d := by
  have dp : 0 < d := lt_of_lt_of_le (by positivity) h0
  have pp := Real.pi_pos
  have := Real.mul_le_sin (x := π*d) (by positivity) (by nlinarith)
  rw [show 2/π*(π*d) = 2*d by field_simp] at this
  exact ⟨by norm_num at *; linarith, Real.sin_le (by positivity)⟩

theorem csc_low (h0 : 1/2^26 ≤ d) (h1 : d ≤ 1/2) : 1/d^2 ≤ csc d ∧ 9869/1000 ≤ csc d ∧ csc d ≤ 2^54 := by
  have dp : 0 < d := lt_of_lt_of_le (by positivity) h0
  obtain ⟨s0, s1⟩ := sine_pos h0 h1
  obtain ⟨p0, p1⟩ := Digamma.pi_bounds
  have pp := Real.pi_pos
  have sp : 0 < Real.sin (π*d) := lt_of_lt_of_le (by positivity) s0
  unfold csc
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1/d^2 = π^2/(π*d)^2 by field_simp]
    gcongr
  · have : (Real.sin (π*d))^2 ≤ 1 := by
      calc _ ≤ (1:ℝ)^2 := by gcongr; exact Real.sin_le_one _
        _ = 1 := by norm_num
    rw [le_div_iff₀ (by positivity)]
    have low : (31415/10000)^2 ≤ π^2 := by gcongr
    calc 9869/1000*(Real.sin (π*d))^2 ≤ 9869/1000*1 := by gcongr
      _ ≤ (31415/10000)^2 := by norm_num
      _ ≤ _ := low
  · rw [div_le_iff₀ (by positivity)]
    calc π^2 ≤ (31416/10000)^2 := by gcongr
      _ ≤ 2^54*(1/2^25)^2 := by norm_num
      _ ≤ _ := by gcongr

/-- **The square of the cosecant.** -/
theorem csc_word (f : finite w) (h0 : 1/2^26 ≤ |real w|) (h1 : |real w| ≤ 1/2) :
    Is (cscOf w) (csc (real w)) ((2*sineLoss |real w| + 209/10)/2^48*csc (real w)) := by
  have m := Digamma.mag_real w
  have fa := Digamma.mag_finite f
  have i := sine_word fa (by rw [m]; exact h0) (by rw [m]; exact h1)
  rw [m] at i
  rw [← csc_abs]
  obtain ⟨d, e⟩ : ∃ d, d = |real w| := ⟨_, rfl⟩
  rw [← e] at h0 h1 i ⊢
  obtain ⟨s0, s1⟩ := sine_pos h0 h1
  obtain ⟨u0, u1⟩ := sineLoss_range d
  obtain ⟨p0, p1⟩ := Digamma.pi_bounds
  have pp := Real.pi_pos
  unfold cscOf csc
  dsimp only
  have s2 := Real.sin_le_one (π*d)
  generalize sineLoss d = u at *
  generalize Real.sin (π*d) = s at *
  generalize sineOf (fabsf w) = S at *
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have ap : |π| = π := abs_of_pos pp
  have quot : Is (asif_df_div ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ S) (π/s) ((u + 74/10)/2^48*(π/s)) := by
    refine Digamma.pi_pair.div i (by rw [ap]; norm_num; linarith) ?_ sp (by rw [ap]; linarith) (by rw [ap]; linarith) (by norm_num at *; linarith)
      (by linarith) ?_
    · have : u/2^48*s ≤ 1682/10/2^48*s := by gcongr
      norm_num at *; linarith
    · rw [ap, show u/2^48*s/s = u/2^48 by field_simp, ← mul_div_assoc]
      gcongr ?_/s
      have : u/2^48*π*(1 + 1/2^19) ≤ (u + 33/1000)/2^48*π := by
        have : u*(1+1/2^19) ≤ u + 33/1000 := by norm_num at *; linarith
        calc _ = u*(1+1/2^19)/2^48*π := by ring
          _ ≤ _ := by gcongr
      have : 97/100/2^48*(1+1/2^19) ≤ 31/100/2^48*π := by norm_num at *; linarith
      rw [add_mul]
      have e : (u + 74/10)/2^48*π = (u + 33/1000)/2^48*π + 31/100/2^48*π + 7057/1000/2^48*π := by ring
      have : 705/100/2^48*π ≤ 7057/1000/2^48*π := mul_le_mul_of_nonneg_right (by norm_num) pp.le
      linarith
  have q0 : 0 < π/s := by positivity
  have aq : |π/s| = π/s := abs_of_pos q0
  have q1 : 3 ≤ π/s := by rw [le_div_iff₀ sp]; linarith
  have q2 : π/s ≤ 2^27 := by
    rw [div_le_iff₀ sp]
    have : (2:ℝ)^27*(1/2^25) ≤ 2^27*s := by gcongr
    norm_num at *; linarith
  have b : (u + 74/10)/2^48*(π/s) ≤ |π/s|/2^20 := by
    rw [aq]
    have : (u + 74/10)/2^48 ≤ 1/2^20 := by norm_num at *; linarith
    calc _ ≤ 1/2^20*(π/s) := by gcongr
      _ = _ := by ring
  have big : 9 ≤ π/s*(π/s) := by nlinarith
  have top : π/s*(π/s) ≤ 2^27*2^27 := by gcongr
  rw [show π^2/s^2 = π/s*(π/s) by ring]
  refine quot.mul quot b b (by rw [aq]; norm_num at *; linarith) (by rw [aq]; norm_num at *; linarith) ?_
  rw [aq]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = π/s*(π/s) := ⟨_, rfl⟩
  have t : u*Q ≤ 1682/10*Q := by gcongr; rw [hQ]; positivity
  have m : (u + 74/10)/2^48*(π/s)*(π/s) = (u*Q + 74/10*Q)/2^48 := by rw [hQ]; ring
  have g : (2*u + 209/10)/2^48*Q = (2*(u*Q) + 209/10*Q)/2^48 := by ring
  rw [m, ← hQ, g]
  rw [← hQ] at big
  norm_num at *; linarith

/-! ### The argument of the other term -/

/-- The fraction of an input is exact. -/
theorem rest_word (f : finite x) (a0 : 1/2^22 ≤ -real x) (a1 : -real x < 2^23) (ni : ∀ n : ℤ, real x ≠ n) :
    finite (fsub x (rintf x)) ∧ (∃ n : ℤ, real (fsub x (rintf x)) = real x + n) ∧ 1/2^26 ≤ |real (fsub x (rintf x))| ∧
      |real (fsub x (rintf x))| ≤ 1/2 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v1 : -val x < 2^172 := by
    have : -(val x : ℝ) < 2^172 := by
      unfold real at a1; rw [← neg_div, div_lt_iff₀ T] at a1; exact a1.trans_le (by norm_num)
    exact_mod_cast this
  have v0 : 2^127 ≤ -val x := by
    have : (2^127 : ℝ) ≤ -(val x : ℝ) := by
      unfold real at a0; rw [← neg_div, le_div_iff₀ T] at a0; exact le_trans (by norm_num) a0
    exact_mod_cast this
  obtain ⟨n, fn, en, -, b1, b2⟩ := AsIf.Sincos.rint_large f (by omega)
  have nz : val x - n*2^149 ≠ 0 := by
    intro z
    refine ni n ?_
    have : val x = n*2^149 := by omega
    unfold real; rw [this]; push_cast; field_simp; norm_num
  have key : EFT.Fits F (val x - n*2^149) ∧ 2^123 ≤ (val x - n*2^149).natAbs := by
    by_cases c : 2^148 ≤ (val x).natAbs
    · obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain f (e := 125) (by omega) : 2^125 ∣ (val x).natAbs)
      have e : val x - n*2^149 = (k - n*2^24)*2^125 := by rw [hk]; push_cast; ring
      push_cast at hk
      refine ⟨fits_of (k - n*2^24).natAbs 125 (by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl) (by omega) (by norm_num), by omega⟩
    · obtain rfl : n = 0 := by omega
      rw [Int.zero_mul, Int.sub_zero]
      exact ⟨fits f, by omega⟩
  obtain ⟨fr, er⟩ := fsub_exact f fn (by rw [en]; exact key.1)
  rw [en] at er
  refine ⟨fr, ⟨-n, ?_⟩, ?_, ?_⟩
  · unfold real; rw [er]; push_cast; field_simp; ring
  · refine le_trans (le_of_eq ?_) ((Digamma.le_nat (n := 2^123)).mpr (by rw [er]; exact key.2)); push_cast; norm_num
  · refine ((Digamma.nat_le (n := 2^148)).mpr (by rw [er]; omega)).trans (le_of_eq ?_); push_cast; norm_num

/-- `1 - x` is exact as a pair. -/
theorem left_arg (f : finite x) (a0 : 0 < -real x) (a1 : -real x < 2^23) :
    Is (asif_df_2sum 0x3f800000#32 (fneg x)) (1 + -real x) 0 ∧ (1/2^19 ≤ -real x → Coarse (asif_df_2sum 0x3f800000#32 (fneg x))) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have w1 := Digamma.word_one
  have r1 : real 0x3f800000#32 = 1 := by unfold real; rw [w1.2]; push_cast; norm_num
  have fn : finite (fneg x) := finite_neg f
  have P := two_pair w1.1 fn (by rw [r1, real_neg, abs_one, abs_of_pos a0]; norm_num at *; linarith)
  obtain ⟨o, e⟩ := ok_of_pair P
  have s := P.sum
  have v : dv (asif_df_2sum 0x3f800000#32 (fneg x)) = 1 + -real x := by
    rw [e, w1.2, ← real_neg]; unfold real; push_cast; field_simp; norm_num
  refine ⟨⟨o, by rw [v, _root_.sub_self, abs_zero]⟩, fun g => ?_⟩
  have big : 1/2 ≤ real (asif_df_2sum 0x3f800000#32 (fneg x)).hi := by
    have l := o.small
    have b := abs_le.mp (le_refl |real (asif_df_2sum 0x3f800000#32 (fneg x)).lo|)
    unfold dv at v
    rcases abs_cases (real (asif_df_2sum 0x3f800000#32 (fneg x)).hi) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at l <;> norm_num at * <;> linarith
  have m1 : 2^(106+23) ≤ (val (fneg x)).natAbs := Digamma.le_nat.mp (by
    rw [real_neg, abs_of_pos a0]; push_cast; norm_num at *; linarith)
  have m2 : 2^(106+23) ≤ (val (asif_df_2sum 0x3f800000#32 (fneg x)).hi).natAbs := Digamma.le_nat.mp (by
    rw [abs_of_pos (by linarith)]; push_cast; norm_num at *; linarith)
  obtain ⟨k1, h1⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain fn m1 : 2^106 ∣ (val (fneg x)).natAbs)
  obtain ⟨k2, h2⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain o.hi m2 :
    2^106 ∣ (val (asif_df_2sum 0x3f800000#32 (fneg x)).hi).natAbs)
  push_cast at h1 h2
  have h3 : val (asif_df_2sum 0x3f800000#32 (fneg x)).lo = 2^106*(2^43 + k1 - k2) := by rw [w1.2] at s; omega
  refine ⟨k2, 2^43 + k1 - k2, ?_, ?_⟩
  · unfold real; rw [h2]; push_cast; field_simp; norm_num; ring
  · unfold real; rw [h3]; push_cast; field_simp; norm_num; ring

/-- What the code uses below 0, in units of `2^-48` of the result. `d` is the distance from the next
pole and `a` the distance from 0. -/
noncomputable def loss (d a : ℝ) : ℝ :=
  if d ≤ 1/2^8 then 190 else if d < 1/32 then 362 else if d < 1/8 then 160 else if a < 8 then 142 else 113

/-- The two errors together. -/
theorem weigh_left {s K η C0 P0 : ℝ} (hc : C0 ≤ c) (hp : p ≤ P0) (c0 : 0 ≤ c) (p0 : 0 ≤ p) (k1 : 2*s + 2395/100 ≤ K)
    (k2 : 0 ≤ K + 46 + η) (e : P0*(K + 46 + η) ≤ C0*(K - 2*s - 2395/100)) :
    (2*s + 209/10)/2^48*c + (47 + η)/2^48*p + 101/100/2^48*(2*(c - p) + (c + p)) ≤ K/2^48*(c - p) := by
  have m1 : C0*(K - 2*s - 2395/100) ≤ c*(K - 2*s - 2395/100) := by gcongr; linarith
  have m2 : p*(K + 46 + η) ≤ P0*(K + 46 + η) := by gcongr
  have key : (2*s + 209/10)*c + (47 + η)*p + 101/100*(2*(c - p) + (c + p)) ≤ K*(c - p) := by linarith
  calc _ = ((2*s + 209/10)*c + (47 + η)*p + 101/100*(2*(c - p) + (c + p)))/2^48 := by ring
    _ ≤ (K*(c - p))/2^48 := by gcongr
    _ = _ := by ring

theorem trigamma_nine : trigamma 9 ≤ 118/1000 := by
  have := (abs_le.mp (trigamma_near (x := 9) (by norm_num))).2
  unfold Stirling.tail at this
  norm_num at *; linarith

/-- **The error below 0.** -/
theorem left_word (f : finite x) (a0 : 1/2^22 ≤ -real x) (a1 : -real x < 2^23) (ni : ∀ n : ℤ, real x ≠ n) {n : ℤ}
    (hn : |real x + n| ≤ 1/2) : 8 ≤ trigamma (real x) ∧ 1/|real x + n|^2 ≤ trigamma (real x) + 1645/1000 ∧
      Is (left x) (trigamma (real x)) (loss |real x + n| (-real x)/2^48*trigamma (real x)) := by
  have ap : 0 < -real x := lt_of_lt_of_le (by positivity) a0
  obtain ⟨fr, ⟨m, en⟩, r0, r1⟩ := rest_word f a0 a1 ni
  have C := csc_word fr r0 r1
  have same : |real x + m| = |real x + n| := by
    rw [en] at r1
    have a := abs_le.mp hn
    have b := abs_le.mp r1
    rcases lt_trichotomy m n with g | g | g
    · have : (m:ℝ) + 1 ≤ n := by exact_mod_cast g
      rw [show real x + m = -(1/2) by linarith, show real x + n = 1/2 by linarith, abs_neg]
    · rw [g]
    · have : (n:ℝ) + 1 ≤ m := by exact_mod_cast g
      rw [show real x + m = 1/2 by linarith, show real x + n = -(1/2) by linarith, abs_neg]
  rw [en, same] at r0
  rw [en, same, csc_int] at C
  obtain ⟨l1, l2, l3⟩ := csc_low r0 hn
  rw [csc_abs, csc_int] at l1 l2 l3
  obtain ⟨arg, coarse⟩ := left_arg f ap a1
  have p0 := lt_of_lt_of_le (by positivity) (trigamma_pos (x := 1 + -real x) (by linarith))
  have p1 : trigamma (1 + -real x) ≤ 1645/1000 := by
    refine (trigamma_anti one_pos (by linarith)).trans ?_
    rw [trigamma_one]
    have : π^2 ≤ (31416/10000)^2 := by gcongr; exact Digamma.pi_bounds.2
    norm_num at *; linarith
  have reflect : trigamma (real x) = csc (real x) - trigamma (1 + -real x) := by
    rw [trigamma_reflect ni (by linarith), show 1 - real x = 1 + -real x by ring]; rfl
  rw [reflect]
  refine ⟨by linarith, by linarith, ?_⟩
  obtain ⟨u0, u1⟩ := sineLoss_range |real x + n|
  have ac : |csc (real x)| = csc (real x) := abs_of_pos (by linarith)
  have go {η K C0 P0 : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 141)
      (G : Is (asif_trigamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x))) (trigamma (1 + -real x)) ((47 + η)/2^48*trigamma (1 + -real x)))
      (hc : C0 ≤ csc (real x)) (hp : trigamma (1 + -real x) ≤ P0) (k1 : 2*sineLoss |real x + n| + 2395/100 ≤ K)
      (e : P0*(K + 46 + η) ≤ C0*(K - 2*sineLoss |real x + n| - 2395/100)) :
      Is (left x) (csc (real x) - trigamma (1 + -real x)) (K/2^48*(csc (real x) - trigamma (1 + -real x))) := by
    have W := weigh_left hc hp (by linarith) p0.le k1 (by linarith) e
    have ap : |(-trigamma (1 + -real x))| = trigamma (1 + -real x) := by rw [abs_neg, abs_of_pos p0]
    unfold left
    rw [sub_eq_add_neg]
    generalize sineLoss |real x + n| = s at *
    generalize trigamma (1 + -real x) = t at *
    generalize csc (real x) = q at *
    have k1 : (2*s + 209/10)/2^48 ≤ 1/2^20 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    have k2 : (47 + η)/2^48 ≤ 1/2^20 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    have k1 := mul_le_mul_of_nonneg_right k1 (by linarith : 0 ≤ q)
    have k2 := mul_le_mul_of_nonneg_right k2 p0.le
    have aq : |q + -t| = q - t := by rw [← sub_eq_add_neg]; exact abs_of_pos (by linarith)
    refine C.add G.neg ?_ ?_ ?_ ?_ ?_
    · rw [ac]; linarith
    · rw [ap]; linarith
    · rw [ac, ap, aq]; linarith
    · rw [ac, ap]; exact le_trans (by linarith : q + t ≤ 2^54 + 2) (by norm_num)
    · rw [ac, ap, aq]; exact W
  have big {D : ℝ} (h : |real x + n| ≤ D) : 1/D^2 ≤ csc (real x) := by
    refine le_trans ?_ l1
    have : 0 < |real x + n| := lt_of_lt_of_le (by positivity) r0
    gcongr
  by_cases tiny : -real x < 1/2^19
  · have n0 : n = 0 := by
      by_contra h
      have a := abs_le.mp hn
      rcases lt_or_gt_of_ne h with g | g
      · have : (n:ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        norm_num at *; linarith
      · have : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        norm_num at *; linarith
    have d8 : |real x + n| ≤ 1/2^8 := by
      rw [n0, Int.cast_zero, add_zero, abs_of_neg (by linarith)]; norm_num at *; linarith
    have G := (ge1_near (arg.mono (E := 1/2^42) (by positivity)) (by linarith) (by norm_num at *; linarith) (by positivity) (le_refl (1/2^42)) (.inr (le_refl _))).mono
      (E := (47 + 141)/2^48*trigamma (1 + -real x)) (by gcongr; norm_num)
    have h1 := big d8
    unfold loss
    rw [ite_eq_left d8]
    have s : sineLoss |real x + n| = 825/10 := by unfold sineLoss; exact ite_eq_left d8
    exact go (by norm_num) (by norm_num) G h1 p1 (by rw [s]; norm_num) (by rw [s]; norm_num)
  have G := (ge1_near arg (by linarith) (by norm_num at *; linarith) le_rfl (by positivity) (.inl (coarse (not_lt.mp tiny)))).mono
      (E := (47 + 0)/2^48*trigamma (1 + -real x)) (by gcongr; norm_num)
  revert go
  unfold loss
  rw [show sineLoss |real x + n| = if |real x + n| ≤ 1/2^8 then 825/10 else if |real x + n| < 1/32 then 1682/10
    else if |real x + n| < 1/8 then 65 else 433/10 from rfl]
  split_ifs with c1 c2 c3 c4 <;> intro go
  · exact go le_rfl (by norm_num) G (big c1) p1 (by norm_num) (by norm_num)
  · exact go le_rfl (by norm_num) G (big c2.le) p1 (by norm_num) (by norm_num)
  · exact go le_rfl (by norm_num) G (big c3.le) p1 (by norm_num) (by norm_num)
  · exact go le_rfl (by norm_num) G l2 p1 (by norm_num) (by norm_num)
  · exact go le_rfl (by norm_num) G l2 ((trigamma_anti (by norm_num) (by linarith)).trans trigamma_nine) (by norm_num) (by norm_num)

end AsIfReal.Trigamma
