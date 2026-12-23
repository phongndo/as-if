import AsIfReal.StirlingPairs
import AsIf.MathCore.TrigammaParts
import AsIf.MathCore.RsqrtTools

/-! The error of `asif_trigamma_ge1_df`. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real
open AsIf.Trigamma (step more ge1_eq)
open AsIfReal.Softsign AsIfReal.Stirling

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-- The value of a literal word. -/
macro "word" : tactic => `(tactic| (unfold real; norm_num))

theorem lit {w : W} {n : ℤ} (h : val w = n) : real w = (n:ℝ)/2^149 := by unfold real; rw [h]

theorem word_c7 : finite 0x3f955555#32 ∧ |real 0x3f955555#32 - 7/6| ≤ 1/2^24 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  have : |((val 0x3f955555#32 : ℚ)/2^149 - 7/6)| ≤ 1/2^24 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).mpr this
  unfold real; push_cast at this ⊢; exact this

theorem word_c6 : finite 0xbe819608#32 ∧ |real 0xbe819608#32 - (-691/2730)| ≤ 1/63000 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  have : |((val 0xbe819608#32 : ℚ)/2^149 - (-691/2730))| ≤ 1/63000 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).mpr this
  unfold real; push_cast at this ⊢; exact this

theorem word_c5 : finite 0x3d9b13b1#32 ∧ |real 0x3d9b13b1#32 - 5/66| ≤ 1/27000 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  have : |((val 0x3d9b13b1#32 : ℚ)/2^149 - 5/66)| ≤ 1/27000 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).mpr this
  unfold real; push_cast at this ⊢; exact this

theorem word_c4 : finite 0xbd088889#32 ∧ |real 0xbd088889#32 - (-1/30)| ≤ 1/2^29 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  have : |((val 0xbd088889#32 : ℚ)/2^149 - (-1/30))| ≤ 1/2^29 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).mpr this
  unfold real; push_cast at this ⊢; exact this

/-- A constant pair, from facts about its integers. -/
theorem pair_const {h l : W} {y e : ℚ} (fh : finite h) (fl : finite l) (s : 2^24*(val l).natAbs ≤ (val h).natAbs)
    (n : |((val h + val l : ℤ) : ℚ)/2^149 - y| ≤ e) : Is ⟨h, l⟩ y e := by
  refine ⟨⟨fh, fl, natAbs_real s⟩, ?_⟩
  have := (Rat.cast_le (K := ℝ)).mpr n
  push_cast at this
  unfold dv real
  rw [← add_div]; exact this

theorem pair_one : Is ⟨0x3f800000#32, 0#32⟩ 1 0 := by
  have := pair_const (h := 0x3f800000#32) (l := 0#32) (y := 1) (e := 0) (by unfold finite; decide +kernel)
    (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using this

theorem pair_zero : Is ⟨0#32, 0#32⟩ 0 0 := by
  have := pair_const (h := 0#32) (l := 0#32) (y := 0) (e := 0) (by unfold finite; decide +kernel)
    (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using this

theorem pair_c3 : Is ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ (1/42) (45/10^11) := by
  have := pair_const (h := 0x3cc30c31#32) (l := 0xb073cf3d#32) (y := 1/42) (e := 45/10^11) (by unfold finite; decide +kernel)
    (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at this; exact this

theorem pair_c2 : Is ⟨0xbd088889#32, 0x30888889#32⟩ (-1/30) (746/10^12) := by
  have := pair_const (h := 0xbd088889#32) (l := 0x30888889#32) (y := -1/30) (e := 746/10^12) (by unfold finite; decide +kernel)
    (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at this; exact this

theorem pair_c1 : Is ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ (1/6) (1/2^52) := by
  have := pair_const (h := 0x3e2aaaab#32) (l := 0xb1aaaaab#32) (y := 1/6) (e := 1/2^52) (by unfold finite; decide +kernel)
    (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at this; exact this

theorem half : finite 0x3f000000#32 ∧ real 0x3f000000#32 = 1/2 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  rw [lit (show val 0x3f000000#32 = 2^148 by decide +kernel)]; push_cast; norm_num

/-! ### The polynomial -/

variable {r : DF} {w t c : W} {W0 τ γ e g E : ℝ}

/-- `c + w*t` in one rounding, for small numbers. -/
theorem fma_step (fw : finite w) (ft : finite t) (fc : finite c) (hw : |real w - W0| ≤ W0/2^23) (w0 : 0 < W0)
    (w1 : W0 ≤ 1/98) (ht : |real t - τ| ≤ e) (hc : |real c - γ| ≤ g) (T : |τ| ≤ 2) (G : |γ| ≤ 1) (e1 : e ≤ 1/2^10)
    (g1 : g ≤ 1/2^10) (hE : g + e/97 + 1/2^28 + |γ|/2^23 ≤ E) :
    finite (fmaf w t c) ∧ |real (fmaf w t c) - (γ + W0*τ)| ≤ E := by
  have e0 := (abs_nonneg _).trans ht
  have g0 := (abs_nonneg _).trans hc
  have p := abs_le.mp hw
  have q : |real w*real t - W0*τ| ≤ e/97 + 1/98/2^22 := by
    have s : real w*real t - W0*τ = (real w - W0)*real t + W0*(real t - τ) := by ring
    have a := abs_add_le ((real w - W0)*real t) (W0*(real t - τ))
    have b : |real t| ≤ 2 + e := by have := abs_near ht; linarith
    have m1 : |(real w - W0)*real t| ≤ W0/2^23*(2+e) := by rw [abs_mul]; gcongr
    have m2 : |W0*(real t - τ)| ≤ W0*e := by rw [abs_mul, abs_of_pos w0]; gcongr
    have m3 : W0/2^23*(2+e) ≤ 1/98/2^23*(2+e) := by gcongr
    have m4 : W0*e ≤ 1/98*e := by gcongr
    rw [s]; norm_num at *; linarith
  have q2 : |real w*real t + real c - (γ + W0*τ)| ≤ e/97 + 1/98/2^22 + g := by
    have a := abs_add_le (real w*real t - W0*τ) (real c - γ)
    rw [show real w*real t + real c - (γ + W0*τ) = real w*real t - W0*τ + (real c - γ) by ring]; linarith
  have q3 : |γ + W0*τ| ≤ |γ| + 1/49 := by
    have a := abs_add_le γ (W0*τ)
    have b : |W0*τ| ≤ 1/98*2 := by rw [abs_mul, abs_of_pos w0]; gcongr
    linarith
  have q4 := abs_near q2
  obtain ⟨f, m⟩ := fma_real fw ft fc (by norm_num at *; linarith)
  refine ⟨f, ?_⟩
  have a := abs_add_le (real (fmaf w t c) - (real w*real t + real c)) (real w*real t + real c - (γ + W0*τ))
  rw [sub_add_sub_cancel] at a
  norm_num at *; linarith [abs_nonneg γ]

/-- The value of the polynomial in `W0 = 1/y^2`. -/
noncomputable def polyValue (W0 : ℝ) : ℝ :=
  1/6 + W0*(-1/30 + W0*(1/42 + W0*(-1/30 + W0*(5/66 + W0*(-691/2730 + W0*(7/6))))))

theorem poly_near (h : Is r W0 e) (w0 : 1/2^68 ≤ W0) (w1 : W0 ≤ 1/98) (e1 : e ≤ W0/2^40) :
    Is (AsIf.Trigamma.poly r) (polyValue W0) (8/10^10*W0 + 1/2^48) := by
  have pos : 0 < W0 := lt_of_lt_of_le (by positivity) w0
  have aw : |W0| = W0 := abs_of_pos pos
  have hw : |real r.hi - W0| ≤ W0/2^23 := by
    have s := h.1.small
    have n := h.2
    have a1 := abs_add_le (dv r - W0) (-real r.lo)
    rw [abs_neg, show dv r - W0 + -real r.lo = real r.hi - W0 by unfold dv; ring] at a1
    have a2 := abs_near (le_refl |real r.hi - W0|)
    rw [aw] at a2
    linarith
  obtain ⟨f1, m1⟩ := fma_step (E := 1/60000) h.1.hi word_c7.1 word_c6.1 hw pos w1 word_c7.2 word_c6.2
    (by norm_num) (by norm_num [abs_div]) (by norm_num) (by norm_num) (by rw [abs_of_neg (by norm_num)]; norm_num)
  have T1 : |-691/2730 + W0*(7/6)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨f2, m2⟩ := fma_step (E := 1/26000) h.1.hi f1 word_c5.1 hw pos w1 m1 word_c5.2
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
  obtain ⟨T2l, T2u⟩ := abs_le.mp T1
  have R1 : |W0*(-691/2730 + W0*(7/6))| ≤ 1/98 := by
    rw [abs_mul, aw]
    calc W0 * |-691/2730 + W0*(7/6)| ≤ 1/98*1 := by gcongr
      _ = _ := by norm_num
  have T2 : |5/66 + W0*(-691/2730 + W0*(7/6))| ≤ 1/11 := by
    have := abs_le.mp R1; rw [abs_le]; constructor <;> linarith
  obtain ⟨f3, m3⟩ := fma_step (E := 41/10^8) h.1.hi f2 word_c4.1 hw pos w1 m2 word_c4.2
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_neg (by norm_num)]; norm_num)
  have R2 : |W0*(5/66 + W0*(-691/2730 + W0*(7/6)))| ≤ 1/1078 := by
    rw [abs_mul, aw]
    calc W0 * |5/66 + W0*(-691/2730 + W0*(7/6))| ≤ 1/98*(1/11) := by gcongr
      _ = _ := by norm_num
  unfold AsIf.Trigamma.poly polyValue
  dsimp only
  generalize 5/66 + W0*(-691/2730 + W0*(7/6)) = τ2 at *
  generalize fmaf r.hi (fmaf r.hi (fmaf r.hi 0x3f955555#32 0xbe819608#32) 0x3d9b13b1#32) 0xbd088889#32 = t3 at *
  have T3 : |-1/30 + W0*τ2| ≤ 35/1000 := by
    have := abs_le.mp R2; rw [abs_le]; constructor <;> linarith
  generalize -1/30 + W0*τ2 = τ3 at *
  -- The product.
  have B3 := abs_near m3
  have q : |real r.hi*real t3 - W0*τ3| ≤ W0*(415/10^9) := by
    have s : real r.hi*real t3 - W0*τ3 = (real r.hi - W0)*real t3 + W0*(real t3 - τ3) := by ring
    have a := abs_add_le ((real r.hi - W0)*real t3) (W0*(real t3 - τ3))
    have n1 : |(real r.hi - W0)*real t3| ≤ W0/2^23*(4/100) := by rw [abs_mul]; gcongr; linarith
    have n2 : |W0*(real t3 - τ3)| ≤ W0*(41/10^8) := by rw [abs_mul, aw]; gcongr
    rw [s]; norm_num at *; linarith
  have B4 : |W0*τ3| ≤ W0*(35/1000) := by rw [abs_mul, aw]; gcongr
  have B5 := abs_near q
  obtain ⟨f4, m4⟩ := mul_real h.1.hi f3 (by norm_num at *; linarith)
  have m4 : |real (fmul r.hi t3) - W0*τ3| ≤ 43/10^10 := by
    have a := abs_add_le (real (fmul r.hi t3) - real r.hi*real t3) (real r.hi*real t3 - W0*τ3)
    rw [sub_add_sub_cancel] at a
    norm_num at *; linarith
  generalize fmul r.hi t3 = m at *
  have B6 := abs_near m4
  have C4 := abs_le.mp B4
  have D4 := abs_le.mp m4
  have p1 : Is (asif_df_add_f ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ m) (1/42 + W0*τ3) (48/10^10) := by
    have q := pair_c3.addf (E := 46/10^11) f4 (by norm_num [abs_of_pos]) (by
        rw [abs_of_pos (show (0:ℝ) < 1/42 by norm_num), abs_of_pos (show 0 < 1/42 + real m by linarith)]
        linarith) (by rw [abs_of_pos (show (0:ℝ) < 1/42 by norm_num)]; linarith) (by
        rw [abs_of_pos (show (0:ℝ) < 1/42 by norm_num), abs_of_pos (show 0 < 1/42 + real m by linarith)]
        norm_num at *; linarith)
    refine ⟨q.1, ?_⟩
    have a := abs_add_le (dv (asif_df_add_f ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ m) - (1/42 + real m)) (real m - W0*τ3)
    rw [show dv (asif_df_add_f ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ m) - (1/42 + real m) + (real m - W0*τ3) =
      dv (asif_df_add_f ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ m) - (1/42 + W0*τ3) by ring] at a
    have := q.2; linarith
  have T4 : 2/100 ≤ 1/42 + W0*τ3 ∧ 1/42 + W0*τ3 ≤ 3/100 := by constructor <;> linarith
  generalize 1/42 + W0*τ3 = τ4 at *
  obtain ⟨T4a, T4b⟩ := T4
  have a4 : |τ4| = τ4 := abs_of_pos (by linarith)
  generalize asif_df_add_f ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ m = P1 at *
  have W4 : W0*τ4 ≤ W0*(3/100) := mul_le_mul_of_nonneg_left T4b pos.le
  have W4' : W0*(2/100) ≤ W0*τ4 := mul_le_mul_of_nonneg_left T4a pos.le
  have e0 := (abs_nonneg _).trans h.2
  have eτ4 : e*τ4 ≤ W0/2^40*(3/100) := mul_le_mul e1 T4b (by linarith) (by positivity)
  have q1 := p1.mul (E := W0*(49/10^10)) h (by rw [a4]; linarith) (by rw [aw]; linarith)
    (by rw [a4, aw]; linarith) (by rw [a4, aw]; linarith) (by rw [a4, aw]; linarith)
  rw [mul_comm τ4] at q1
  have T5a : -1/30 + W0*τ4 ≤ -32/1000 := by linarith
  have T5b : -1/30 ≤ -1/30 + W0*τ4 := by linarith
  have c30 : |(-1/30:ℝ)| = 1/30 := by norm_num [abs_div]
  have z4 : |W0*τ4| = W0*τ4 := abs_of_nonneg (by linarith)
  have s4 : |-1/30 + W0*τ4| = -(-1/30 + W0*τ4) := abs_of_neg (by linarith)
  have p2 := pair_c2.add (E := 797/10^12) q1 (by rw [c30]; norm_num) (by rw [z4]; linarith)
    (by rw [c30, z4, s4]; linarith) (by rw [c30, z4]; linarith) (by rw [c30, z4, s4]; linarith)
  generalize -1/30 + W0*τ4 = τ5 at *
  generalize asif_df_add ⟨0xbd088889#32, 0x30888889#32⟩ (asif_df_mul P1 r) = P2 at *
  have a5 : |τ5| = -τ5 := abs_of_neg (by linarith)
  have W5 : W0*(32/1000) ≤ W0*(-τ5) := mul_le_mul_of_nonneg_left (by linarith) pos.le
  have W5' : W0*(-τ5) ≤ W0*(1/30) := mul_le_mul_of_nonneg_left (by linarith) pos.le
  have eτ5 : e*(-τ5) ≤ W0/2^40*(1/30) := mul_le_mul e1 (by linarith) (by linarith) (by positivity)
  have q2 := p2.mul (E := W0*(7971/10^13)) h (by rw [a5]; linarith) (by rw [aw]; linarith)
    (by rw [a5, aw]; linarith) (by rw [a5, aw]; linarith) (by rw [a5, aw]; linarith)
  rw [mul_comm τ5] at q2
  have c6 : |(1/6:ℝ)| = 1/6 := abs_of_pos (by norm_num)
  have z5 : |W0*τ5| = -(W0*τ5) := abs_of_neg (by linarith)
  have s5 : |1/6 + W0*τ5| = 1/6 + W0*τ5 := abs_of_pos (by linarith)
  exact pair_c1.add q2 (by rw [c6]; norm_num) (by rw [z5]; linarith) (by rw [c6, z5, s5]; linarith)
    (by rw [c6, z5]; linarith) (by rw [c6, z5, s5]; linarith)

/-! ### The series -/

theorem poly_value (w : ℝ) : w + w^2*(1/2) + w^2*w*polyValue (w^2) = tail w := by
  unfold polyValue tail; ring

theorem poly_size {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1/98) : 16/100 ≤ polyValue w ∧ polyValue w ≤ 1/6 := by
  unfold polyValue
  have a1 : -691/2730 + w*(7/6) ≤ 0 ∧ -1 ≤ -691/2730 + w*(7/6) := by constructor <;> linarith
  generalize -691/2730 + w*(7/6) = t1 at *
  have a2 : 0 ≤ 5/66 + w*t1 ∧ 5/66 + w*t1 ≤ 1 := by constructor <;> nlinarith
  generalize 5/66 + w*t1 = t2 at *
  have a3 : -1/30 + w*t2 ≤ 0 ∧ -1 ≤ -1/30 + w*t2 := by constructor <;> nlinarith
  generalize -1/30 + w*t2 = t3 at *
  have a4 : 0 ≤ 1/42 + w*t3 ∧ 1/42 + w*t3 ≤ 1/42 := by constructor <;> nlinarith
  generalize 1/42 + w*t3 = t4 at *
  have a5 : -1/30 + w*t4 ≤ 0 ∧ -1/30 ≤ -1/30 + w*t4 := by constructor <;> nlinarith
  generalize -1/30 + w*t4 = t5 at *
  constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- The Stirling series of a pair, for an argument from about 10 on. -/
theorem series_near {X : DF} {y δ η : ℝ} (h : Is X y δ) (y0 : 999/100 ≤ y) (y1 : y ≤ 2^34) (η0 : 0 ≤ η)
    (η1 : η ≤ 1/2^42) (hδ : δ ≤ 11*η) :
    Is (AsIf.Trigamma.series X) (tail (1/y)) ((147/10/2^48 + 13/10*η + 802/10^12*(1/y)^4)*(1/y)) := by
  have yp : 0 < y := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = 1/y := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 1002/10000 := by rw [hw, div_le_iff₀ yp]; linarith
  have w2 : 1/2^34 ≤ w := by rw [hw]; gcongr
  have aw : |w| = w := abs_of_pos w0
  have w3 : w*w ≤ 1002/10000*w := by gcongr
  have w4 : 1/2^34*w ≤ w*w := by gcongr
  have ww : 0 < w*w := by positivity
  have s0 : w^2 ≤ 1/98 := by rw [pow_two]; linarith
  have s1 : 1/2^68 ≤ w^2 := by rw [pow_two]; norm_num at *; linarith
  have as : |w^2| = w^2 := abs_of_pos (by positivity)
  have d1 : δ/y ≤ 112/100*η := by
    rw [div_le_iff₀ yp]
    have : 112/100*η*(999/100) ≤ 112/100*η*y := by gcongr
    linarith
  have i1 := pair_one.div (E := (706/100/2^48 + 113/100*η)*w) h (by norm_num) (by
    have : δ ≤ 11*(1/2^42) := by linarith
    norm_num at *; linarith) yp (by norm_num) (by norm_num) (by norm_num at *; linarith) (by norm_num at *; linarith) (by
      rw [abs_one, div_eq_mul_one_div _ y, ← hw]
      refine mul_le_mul_of_nonneg_right ?_ w0.le
      norm_num at *; linarith)
  rw [← hw] at i1 ⊢
  unfold AsIf.Trigamma.series
  dsimp only
  generalize asif_df_div ⟨0x3f800000#32, 0#32⟩ X = I at *
  have ηw : η*w ≤ 1/2^42*w := by gcongr
  have ηw0 : 0 ≤ η*w := by positivity
  have small : (706/100/2^48 + 113/100*η)*w ≤ |w|/2^20 := by rw [aw]; norm_num at *; linarith
  have i2 := i1.mul (E := (202/10/2^48 + 227/100*η)*w^2) i1 small small (by rw [aw]; norm_num at *; linarith)
    (by rw [aw]; norm_num at *; linarith) (by
      rw [aw]
      have e : ((706/100/2^48 + 113/100*η)*w*w + (706/100/2^48 + 113/100*η)*w*w)*(1+1/2^21) + 601/100/2^48*(w*w) =
        ((706/100/2^48 + 113/100*η)*2*(1+1/2^21) + 601/100/2^48)*w^2 := by ring
      rw [e]
      have : (1:ℝ)/2^145 ≤ 1/2^60*w^2 := by norm_num at *; linarith
      have : ((706/100/2^48 + 113/100*η)*2*(1+1/2^21) + 601/100/2^48 + 1/2^60)*w^2 ≤ (202/10/2^48 + 227/100*η)*w^2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
      linarith)
  rw [← pow_two] at i2
  generalize asif_df_mul I I = S at *
  have e1 : 202/10/2^48 + 227/100*η ≤ 1/2^40 := by norm_num at *; linarith
  have small2 : (202/10/2^48 + 227/100*η)*w^2 ≤ w^2/2^40 := by
    calc _ ≤ 1/2^40*w^2 := by gcongr
      _ = _ := by ring
  have p0 := poly_near i2 s1 s0 small2
  have sz := poly_size (w := w^2) (by positivity) s0
  generalize AsIf.Trigamma.poly S = Q at *
  have pv := poly_value w
  generalize polyValue (w^2) = V at *
  have V0 : 0 < V := by linarith [sz.1]
  have aV : |V| = V := abs_of_pos V0
  have small2' : (202/10/2^48 + 227/100*η)*w^2 ≤ |w^2|/2^20 := by rw [as]; norm_num at *; linarith
  -- `inv2/2`
  have i3 := i2.mulf (E := (112/10/2^48 + 114/100*η)*w^2) half.1 small2' (by
      rw [as, half.2, abs_of_pos (by norm_num)]; norm_num at *; linarith) (by
      rw [as, half.2, abs_of_pos (by norm_num)]; norm_num at *; linarith) (by
      rw [as, half.2, abs_of_pos (by norm_num)]
      have : (1:ℝ)/2^146 ≤ 1/2^60*w^2 := by norm_num at *; linarith
      have : ((202/10/2^48 + 227/100*η)*(1/2) + 201/100/2^48*(1/2) + 1/2^60)*w^2 ≤ (112/10/2^48 + 114/100*η)*w^2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
      linarith)
  rw [half.2] at i3
  generalize asif_df_mul_f S 0x3f000000#32 = H at *
  have q0 : 0 < w^2 := by positivity
  have c1 : (112/10/2^48 + 114/100*η)*w^2 ≤ 1/2^40*w^2 := by gcongr; norm_num at *; linarith
  have ah : |w^2*(1/2)| = w^2*(1/2) := abs_of_pos (by positivity)
  have i4 := i1.add (E := (706/100/2^48 + 113/100*η)*w + (112/10/2^48 + 114/100*η)*w^2 + 303/100/2^48*(w + w^2/2)) i3
    small (by rw [ah]; norm_num at *; linarith) (by
      rw [aw, ah, abs_of_pos (by positivity)]; linarith) (by rw [aw, ah]; norm_num at *; linarith) (by
      rw [aw, ah, abs_of_pos (by positivity)]; norm_num at *; linarith)
  -- the third power
  have p3 : 0 < w^2*w := by positivity
  have a3 : |w^2*w| = w^2*w := abs_of_pos p3
  have r1 : w^2*w ≤ 1002/10000*w^2 := by rw [mul_comm]; gcongr
  have r2 : 1/2^102 ≤ w^2*w := by
    calc (1:ℝ)/2^102 = 1/2^68*(1/2^34) := by norm_num
      _ ≤ _ := by gcongr
  have i5 := i2.mul (E := (334/10/2^48 + 341/100*η)*(w^2*w) + 1/2^145) i1 small2' small
    (by rw [as, aw]; norm_num at *; linarith) (by rw [as, aw]; norm_num at *; linarith) (by
      rw [as, aw]
      have e : ((202/10/2^48 + 227/100*η)*w^2*w + (706/100/2^48 + 113/100*η)*w*w^2)*(1+1/2^21) +
          601/100/2^48*(w^2*w) = (((202/10/2^48 + 227/100*η) + (706/100/2^48 + 113/100*η))*(1+1/2^21) +
            601/100/2^48)*(w^2*w) := by ring
      rw [e]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ p3.le) le_rfl
      linarith)
  generalize asif_df_mul S I = C at *
  have c5 : (334/10/2^48 + 341/100*η)*(w^2*w) ≤ 1/2^40*(w^2*w) := by gcongr; norm_num at *; linarith
  have v1 : 16/100*(w^2*w) ≤ w^2*w*V := by
    calc 16/100*(w^2*w) = w^2*w*(16/100) := by ring
      _ ≤ _ := by gcongr; exact sz.1
  have v2 : w^2*w*V ≤ 1/6*(w^2*w) := by
    calc w^2*w*V ≤ w^2*w*(1/6) := by gcongr; exact sz.2
      _ = _ := by ring
  have i6 := i5.mul (E := (78/10/2^48 + 6/10*η + 801/10^12*w^2)*(w^2*w) + 2/2^145) p0
    (by rw [a3]; norm_num at *; linarith) (by rw [aV]; norm_num at *; linarith)
    (by rw [a3, aV]; norm_num at *; linarith) (by rw [a3, aV]; norm_num at *; linarith) (by
      rw [a3, aV]
      have f1 : ((334/10/2^48 + 341/100*η)*(w^2*w) + 1/2^145)*V ≤ ((334/10/2^48 + 341/100*η)*(w^2*w) + 1/2^145)*(1/6) := by
        gcongr; exact sz.2
      have f2 : 0 ≤ η*(w^2*w) := by positivity
      have f3 : 0 ≤ w^2*(w^2*w) := by positivity
      calc _ ≤ (((334/10/2^48 + 341/100*η)*(w^2*w) + 1/2^145)*(1/6) + (8/10^10*w^2 + 1/2^48)*(w^2*w))*(1+1/2^21) +
          601/100/2^48*(1/6*(w^2*w)) + 1/2^145 := by gcongr
        _ ≤ _ := by norm_num at *; linarith)
  have T : 0 < w + w^2*(1/2) + w^2*w*V := by positivity
  have c6 : (78/10/2^48 + 6/10*η + 801/10^12*w^2)*(w^2*w) ≤ 1/2^29*(w^2*w) := by gcongr; norm_num at *; linarith
  have f4 : w^2*(w^2*w) = w^4*w := by ring
  have f5 : 0 ≤ w^4*w := by positivity
  have f6 : η*w^2 ≤ 1002/10000*(η*w) := by
    calc η*w^2 = η*(w*w) := by ring
      _ ≤ η*(1002/10000*w) := by gcongr
      _ = _ := by ring
  have f7 : η*(w^2*w) ≤ 1002/10000*(1002/10000*(η*w)) := by
    calc η*(w^2*w) ≤ η*(1002/10000*w^2) := by gcongr
      _ = 1002/10000*(η*w^2) := by ring
      _ ≤ _ := by gcongr
  have i7 := i4.add (E := (147/10/2^48 + 13/10*η + 802/10^12*w^4)*w) i6 (by
      rw [abs_of_pos (show 0 < w + w^2*(1/2) by positivity)]; norm_num at *; linarith) (by
      rw [abs_of_pos (show 0 < w^2*w*V by positivity)]; norm_num at *; linarith) (by
      rw [abs_of_pos T, abs_of_pos (show 0 < w + w^2*(1/2) by positivity), abs_of_pos (show 0 < w^2*w*V by positivity)]
      linarith) (by
      rw [abs_of_pos (show 0 < w + w^2*(1/2) by positivity), abs_of_pos (show 0 < w^2*w*V by positivity)]
      norm_num at *; linarith) (by
      rw [abs_of_pos T, abs_of_pos (show 0 < w + w^2*(1/2) by positivity), abs_of_pos (show 0 < w^2*w*V by positivity)]
      have e1 : (78/10/2^48 + 6/10*η + 801/10^12*w^2)*(w^2*w) = 78/10/2^48*(w^2*w) + 6/10*(η*(w^2*w)) +
        801/10^12*(w^4*w) := by rw [← f4]; ring
      have e2 : (147/10/2^48 + 13/10*η + 802/10^12*w^4)*w = 147/10/2^48*w + 13/10*(η*w) + 802/10^12*(w^4*w) := by ring
      have e3 : (706/100/2^48 + 113/100*η)*w = 706/100/2^48*w + 113/100*(η*w) := by ring
      have e4 : (112/10/2^48 + 114/100*η)*w^2 = 112/10/2^48*w^2 + 114/100*(η*w^2) := by ring
      rw [e1, e2, e3, e4]
      clear e1 e2 e3 e4 i1 i2 i3 i4 i5 i6 c1 c5 c6 small small2 small2' f4 pv p0
      norm_num at *; linarith)
  rwa [pv] at i7

/-! ### The recurrence -/

/-- Both words are multiples of `2^-43`. -/
def Coarse (X : DF) : Prop := ∃ m n : ℤ, real X.hi = m/2^43 ∧ real X.lo = n/2^43

theorem multiple {w : W} (f : finite w) (h : 1/2^20 ≤ |real w|) : ∃ m : ℤ, real w = m/2^43 := by
  have g : 2^(106+23) ≤ (val w).natAbs := by
    unfold real at h
    rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149), le_div_iff₀ (by positivity)] at h
    have : ((2^129 : ℕ) : ℝ) ≤ (val w).natAbs := by push_cast; norm_num at *; linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.natCast_dvd.mpr (AsIf.Exp2.grain f g)
  refine ⟨m, ?_⟩
  unfold real
  rw [hm, div_eq_div_iff (by positivity) (by positivity)]
  push_cast; ring

/-- The argument of the next step. -/
theorem next_near {X : DF} {y δ η : ℝ} (h : Is X y δ) (y0 : 1/2^23 ≤ y) (y1 : y ≤ 11) (hδ : δ ≤ y/2^20) (η0 : 0 ≤ η)
    (hc : Coarse X ∨ 1/2^42 ≤ η) : Is (asif_df_add_f X 0x3f800000#32) (y+1) (δ+η) ∧
      (Coarse (asif_df_add_f X 0x3f800000#32) ∨ 1/2^42 ≤ η) := by
  have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
  have ay : |y| = y := abs_of_pos yp
  have r1 := Hypot1.real_one
  rcases hc with ⟨m, n, hm, hn⟩ | big
  swap
  · refine ⟨?_, .inr big⟩
    have := h.addf (E := δ+η) r1.1 (by rwa [ay]) (by rw [r1.2, ay, abs_one, abs_of_pos (by linarith)]; linarith)
      (by rw [r1.2, ay, abs_one]; norm_num at *; linarith) (by
        rw [r1.2, ay, abs_of_pos (by linarith)]; norm_num at *; linarith)
    rwa [r1.2] at this
  have H := h.high (by rwa [ay])
  rw [ay] at H
  have H' := abs_le.mp H
  have hp : 0 < real X.hi := by norm_num at *; linarith
  have l1 := h.1.small
  rw [abs_of_pos hp] at l1
  obtain ⟨o, e⟩ := two_real h.1.hi r1.1 (by rw [r1.2, abs_of_pos hp, abs_one]; norm_num at *; linarith)
  rw [r1.2] at e
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum X.hi 0x3f800000#32 = S at *
  have s1 := o.small
  have es : real S.hi + real S.lo = real X.hi + 1 := e
  have sl := abs_le.mp s1
  have shi : 1/2 ≤ real S.hi := by
    by_contra c
    rcases le_or_gt 0 (real S.hi) with p | p
    · rw [abs_of_nonneg p] at sl; norm_num at *; linarith
    · rw [abs_of_neg p] at sl; norm_num at *; linarith
  have shp : |real S.hi| = real S.hi := abs_of_pos (by linarith)
  rw [shp] at s1 sl
  obtain ⟨m2, hm2⟩ := multiple o.hi (by rw [shp]; norm_num at *; linarith)
  have hl2 : real S.lo = ((m + 2^43 - m2 : ℤ) : ℝ)/2^43 := by
    have : real S.lo = real X.hi + 1 - real S.hi := by linarith
    rw [this, hm, hm2]; push_cast; ring
  -- The sum of the low parts is exact.
  obtain ⟨k, hk⟩ : ∃ k, k = m + 2^43 - m2 + n := ⟨_, rfl⟩
  have sum : real S.lo + real X.lo = (k:ℝ)/2^43 := by rw [hl2, hn, hk]; push_cast; ring
  have kb : k.natAbs ≤ 2^24 := by
    have t := abs_add_le (real S.lo) (real X.lo)
    rw [sum, abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^43), div_le_iff₀ (by positivity)] at t
    have : (k.natAbs : ℝ) ≤ (2^24 : ℕ) := by push_cast; norm_num at *; linarith
    exact_mod_cast this
  have kv : val S.lo + val X.lo = k*2^106 := by
    have : ((val S.lo + val X.lo : ℤ) : ℝ) = ((k*2^106 : ℤ) : ℝ) := by
      have a : real S.lo + real X.lo = ((val S.lo + val X.lo : ℤ) : ℝ)/2^149 := by unfold real; push_cast; ring
      rw [a, div_eq_div_iff (by positivity) (by positivity)] at sum
      push_cast at sum ⊢
      have : (2:ℝ)^149 = 2^106*2^43 := by norm_num
      rw [this] at sum
      have p : (0:ℝ) < 2^43 := by positivity
      nlinarith [mul_right_cancel₀ p.ne' (show (↑(val S.lo) + ↑(val X.lo))*(2:ℝ)^43 = (k*2^106)*2^43 by linarith)]
    exact_mod_cast this
  obtain ⟨f3, v3⟩ := fadd_exact o.lo h.1.lo (AsIf.EFT.Lane.fits_of k.natAbs 106 (by
    rw [kv, Int.natAbs_mul]; rfl) kb (by decide))
  have r3 : real (fadd S.lo X.lo) = real S.lo + real X.lo := by unfold real; rw [v3]; push_cast; ring
  have t := abs_add_le (real S.lo) (real X.lo)
  rw [← r3] at t
  obtain ⟨o4, e4⟩ := fast_real o.hi f3 (by
      have := abs_add_le (real S.hi) (real (fadd S.lo X.lo)); rw [shp] at this; norm_num at *; linarith) (by
      rw [shp]; norm_num at *; linarith)
  generalize asif_df_fast2sum S.hi (fadd S.lo X.lo) = Z at *
  have val4 : dv Z = dv X + 1 := by rw [e4, r3]; unfold dv; linarith
  have zl := abs_le.mp o4.small
  have ez : real Z.hi + real Z.lo = dv X + 1 := val4
  have n0 := abs_le.mp h.2
  have zhi : 1/2 ≤ real Z.hi := by
    by_contra c
    rcases le_or_gt 0 (real Z.hi) with p | p
    · rw [abs_of_nonneg p] at zl; norm_num at *; linarith
    · rw [abs_of_neg p] at zl; norm_num at *; linarith
  obtain ⟨m5, hm5⟩ := multiple o4.hi (by rw [abs_of_pos (by linarith)]; norm_num at *; linarith)
  refine ⟨⟨o4, ?_⟩, .inl ⟨m5, m + n + 2^43 - m5, hm5, ?_⟩⟩
  · rw [val4, show dv X + 1 - (y+1) = dv X - y by ring]; linarith [h.2]
  · have : real Z.lo = real X.hi + real X.lo + 1 - real Z.hi := by
      have : dv X = real X.hi + real X.lo := rfl
      linarith
    rw [this, hm, hn, hm5]; push_cast; ring

/-- The state after `j` steps from `x`. -/
def Inv (x η : ℝ) (j : ℕ) (s : DF × DF) : Prop :=
  Is s.2 (x+j) ((j+1)*η) ∧ (Coarse s.2 ∨ 1/2^42 ≤ η) ∧
  Is s.1 (∑ i ∈ Finset.range j, 1/(x+i)^2) (((133/10 + 304/100*j)/2^48 + 21/10*η)*∑ i ∈ Finset.range j, 1/(x+i)^2)

theorem more_real {s : DF × DF} (f : finite s.2.hi) : more s = decide (real s.2.hi < 10) := by
  unfold more
  rw [show flt s.2.hi 0x41200000#32 = decide (val s.2.hi < val 0x41200000#32) from
    AsIf.MathCore.flt_eq f (by unfold finite; decide +kernel)]
  congr 1
  have : real 0x41200000#32 = 10 := by
    rw [lit (show val 0x41200000#32 = 10*2^149 by decide +kernel)]; push_cast; norm_num
  rw [← this]
  unfold real
  rw [div_lt_div_iff_of_pos_right (by positivity), Int.cast_lt]

theorem Inv.next {x η : ℝ} (x1 : 1 ≤ x) (η0 : 0 ≤ η) (η1 : η ≤ 1/2^42) {j : ℕ} {s : DF × DF} (h : Inv x η j s)
    (hj : j ≤ 9) (lt : x + j ≤ 11) : Inv x η (j+1) (step s) := by
  obtain ⟨hX, hc, hA⟩ := h
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have j1 : (j:ℝ) ≤ 9 := by exact_mod_cast hj
  obtain ⟨y, hy⟩ : ∃ y, y = x + j := ⟨_, rfl⟩
  rw [← hy] at hX lt
  have yp : 1 ≤ y := by linarith
  have ay : |y| = y := abs_of_pos (by linarith)
  have d0 : (j+1)*η ≤ y*η := by gcongr; linarith
  have d1 : y*η ≤ y*(1/2^42) := by gcongr
  have small : (j+1)*η ≤ |y|/2^20 := by rw [ay]; norm_num at *; linarith
  have yy : y ≤ y*y := by nlinarith
  have i1 := hX.mul (E := (201/100*η + 602/100/2^48)*(y*y)) hX small small (by rw [ay]; norm_num at *; linarith)
    (by rw [ay]; nlinarith) (by
      rw [ay]
      have : ((j+1)*η*y + (j+1)*η*y)*(1+1/2^21) ≤ (y*η*y + y*η*y)*(1+1/2^21) := by gcongr
      have e : (y*η*y + y*η*y)*(1+1/2^21) = (2*(1+1/2^21))*(η*(y*y)) := by ring
      have : 0 ≤ η*(y*y) := by positivity
      norm_num at *; linarith)
  have b1 : (201/100*η + 602/100/2^48)*(y*y) ≤ 1/2^40*(y*y) := by gcongr; norm_num at *; linarith
  have i2 := pair_one.div (E := (131/10/2^48 + 202/100*η)*(1/(y*y))) i1 (by norm_num) (by norm_num at *; linarith)
    (by positivity) (by norm_num) (by norm_num) (by norm_num at *; linarith) (by nlinarith) (by
      rw [abs_one, mul_div_cancel_right₀ _ (by positivity : y*y ≠ 0), div_eq_mul_one_div _ (y*y)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      norm_num at *; linarith)
  obtain ⟨A, eA⟩ : ∃ A, A = ∑ i ∈ Finset.range j, 1/(x+i)^2 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [eA]; positivity
  rw [← eA] at hA
  have t0 : 0 < 1/(y*y) := by positivity
  have hc0 : (133/10 + 304/100*(j:ℝ))/2^48 + 21/10*η ≤ 1/2^40 := by norm_num at *; linarith
  have b2 : ((133/10 + 304/100*(j:ℝ))/2^48 + 21/10*η)*A ≤ 1/2^40*A := by gcongr
  have b3 : (131/10/2^48 + 202/100*η)*(1/(y*y)) ≤ 1/2^40*(1/(y*y)) := by gcongr; norm_num at *; linarith
  have Asz : A ≤ 9 := by
    rw [eA]
    calc ∑ i ∈ Finset.range j, 1/(x+i)^2 ≤ ∑ i ∈ Finset.range j, (1:ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have : (1:ℝ) ≤ x + i := by have : (0:ℝ) ≤ i := Nat.cast_nonneg i
                                     linarith
          rw [div_le_one (by positivity)]
          nlinarith
      _ = j := by simp
      _ ≤ 9 := j1
  have t1 : 1/(y*y) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have i3 := hA.add (E := ((133/10 + 304/100*((j+1 : ℕ):ℝ))/2^48 + 21/10*η)*(A + 1/(y*y))) i2
    (by rw [abs_of_nonneg A0]; norm_num at *; linarith)
    (by rw [abs_of_pos t0]; linarith)
    (by rw [abs_of_nonneg A0, abs_of_pos t0, abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_nonneg A0, abs_of_pos t0]; norm_num at *; linarith) (by
      rw [abs_of_nonneg A0, abs_of_pos t0, abs_of_pos (by linarith)]
      push_cast
      have e : ((133/10 + 304/100*((j:ℝ)+1))/2^48 + 21/10*η)*(A + 1/(y*y)) =
        ((133/10 + 304/100*(j:ℝ))/2^48 + 21/10*η)*A + (133/10/2^48 + 21/10*η)*(1/(y*y)) + 304/100/2^48*(j*(1/(y*y))) +
          304/100/2^48*(A + 1/(y*y)) := by ring
      have p1 : 0 ≤ j*(1/(y*y)) := by positivity
      have p2 : 0 ≤ η*(1/(y*y)) := by positivity
      rw [e]
      generalize ((133/10 + 304/100*(j:ℝ))/2^48 + 21/10*η)*A = B at *
      have e2 : (133/10/2^48 + 21/10*η)*(1/(y*y)) = 133/10/2^48*(1/(y*y)) + 21/10*(η*(1/(y*y))) := by ring
      have e3 : (131/10/2^48 + 202/100*η)*(1/(y*y)) = 131/10/2^48*(1/(y*y)) + 202/100*(η*(1/(y*y))) := by ring
      rw [e2, e3]
      generalize 1/(y*y) = t at *
      norm_num at *; linarith)
  have n := next_near hX (by norm_num at *; linarith) lt (by rwa [ay] at small) η0 hc
  refine ⟨?_, n.2, ?_⟩
  · have := n.1
    rw [hy] at this
    push_cast
    rw [← add_assoc]
    refine this.mono (le_of_eq (by ring))
  · rw [Finset.sum_range_succ, ← eA, ← hy, pow_two]
    exact i3

/-- The loop ends after at most 10 steps. -/
theorem loop_near {x η : ℝ} (x1 : 1 ≤ x) (η0 : 0 ≤ η) (η1 : η ≤ 1/2^42) (f : ℕ) {j : ℕ} {s : DF × DF} (h : Inv x η j s)
    (hj : j ≤ 10) (hf : 11 ≤ j + f) :
    ∃ n s', whileLoop more step f s = some s' ∧ n ≤ 10 ∧ Inv x η n s' ∧ 999/100 ≤ x + n := by
  induction f generalizing j s with
  | zero => omega
  | succ f ih =>
    have xj : (0:ℝ) < x + j := by have : (0:ℝ) ≤ j := Nat.cast_nonneg j
                                  linarith
    have hi := h.1.high (by
      rw [abs_of_pos xj]
      have : ((j:ℝ)+1)*η ≤ (x+j)*(1/2^42) :=
        (mul_le_mul_of_nonneg_right (by linarith) η0).trans (mul_le_mul_of_nonneg_left η1 xj.le)
      linarith)
    rw [abs_of_pos xj] at hi
    have hi := abs_le.mp hi
    unfold whileLoop
    rw [more_real h.1.1.hi]
    by_cases c : real s.2.hi < 10
    · rw [decide_eq_true c, Bool.cond_true]
      have j9 : j ≤ 9 := by
        by_contra n
        have : (10:ℝ) ≤ j := by exact_mod_cast (show 10 ≤ j by omega)
        linarith
      have nx := h.next x1 η0 η1 j9 (by linarith)
      exact ih nx (by omega) (by omega)
    · rw [decide_eq_false c, Bool.cond_false]
      exact ⟨j, s, rfl, hj, h, by have := not_lt.mp c; linarith⟩

/-- The Stirling series is within `2^-50` relative of the trigamma function, and more than `1/y`. -/
theorem tail_close {y : ℝ} (h : 999/100 ≤ y) : |tail (1/y) - trigamma y| ≤ 1/4/2^48*(1/y) ∧ 1/y ≤ trigamma y ∧
    1/y ≤ tail (1/y) ∧ tail (1/y) ≤ 1 := by
  have yp : 0 < y := by linarith
  have near := trigamma_near yp
  obtain ⟨w, hw⟩ : ∃ w, w = 1/y := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 1002/10000 := by rw [hw, div_le_iff₀ yp]; linarith
  rw [← hw] at near ⊢
  have p16 : w^16 ≤ (1002/10000)^16 := by gcongr
  have b : 3617/510*w^17 ≤ 1/4/2^48*w := by
    calc 3617/510*w^17 = 3617/510*w^16*w := by ring
      _ ≤ 3617/510*(1002/10000)^16*w := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have s1 : w^2 ≤ 1/98 := by
    calc w^2 ≤ (1002/10000)^2 := by gcongr
      _ ≤ _ := by norm_num
  have sz := poly_size (w := w^2) (by positivity) s1
  have v := poly_value w
  have t0 : w + w^2*(1/2) ≤ tail w := by
    have : 0 ≤ w^2*w*polyValue (w^2) := by have := sz.1; positivity
    linarith
  have b2 : 3617/510*w^17 ≤ w^2*(1/2) := by
    calc 3617/510*w^17 = 3617/510*w^15*w^2 := by ring
      _ ≤ 3617/510*(1002/10000)^15*w^2 := by gcongr
      _ ≤ 1/2*w^2 := by gcongr; norm_num
      _ = _ := by ring
  have n := abs_le.mp near
  have up : w^2*w*polyValue (w^2) ≤ 1/98*(1002/10000)*(1/6) :=
    mul_le_mul (mul_le_mul s1 w1 w0.le (by norm_num)) sz.2 (by linarith [sz.1]) (by norm_num)
  refine ⟨by rw [abs_sub_comm]; exact near.trans b, by linarith, by have : 0 ≤ w^2 := by positivity
                                                                    linarith, by linarith⟩

/-- The recurrence `trigamma y = 1/y^2 + trigamma (y+1)`, `n` times. -/
theorem shift_sum {y : ℝ} (h : 0 < y) (n : ℕ) :
    trigamma y = ∑ i ∈ Finset.range n, 1/(y+i)^2 + trigamma (y+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, trigamma_add_one (x := y+n) (by positivity),
      show y + ((n+1 : ℕ) : ℝ) = y + n + 1 by push_cast; ring]
    ring

theorem get_some {α : Type} [Inhabited α] {o : Option α} {a : α} (h : o = some a) : o.getD default = a := by rw [h]; rfl

/-- **`asif_trigamma_ge1_df`** for an argument from 1 on. If the words of the pair are not multiples of
`2^-43`, `η` is `2^-42`. -/
theorem ge1_near {X : DF} {x η : ℝ} (h : Is X x η) (x1 : 1 ≤ x) (x2 : x ≤ 2^33) (η0 : 0 ≤ η) (η1 : η ≤ 1/2^42)
    (hc : Coarse X ∨ 1/2^42 ≤ η) :
    Is (asif_trigamma_ge1_df X) (trigamma x) ((47/2^48 + 22/10*η)*trigamma x) := by
  have start : Inv x η 0 (⟨0#32, 0#32⟩, X) := by
    refine ⟨?_, hc, ?_⟩
    · simpa using h
    · simpa using pair_zero
  obtain ⟨n, ⟨acc, X'⟩, e, n10, ⟨hX, -, hA⟩, far⟩ := loop_near x1 η0 η1 64 start (by omega) (by omega)
  rw [ge1_eq, e]
  change Is (asif_df_add acc (AsIf.Trigamma.series X')) _ _
  have n1 : (n:ℝ) ≤ 10 := by exact_mod_cast n10
  dsimp only at hX hA
  have hS := series_near hX far (by linarith) η0 η1 (mul_le_mul_of_nonneg_right (by linarith) η0)
  obtain ⟨c1, c2, c3, c4⟩ := tail_close far
  have sum := shift_sum (y := x) (by linarith) n
  have yp : 0 < x + n := by linarith
  obtain ⟨A, eA⟩ : ∃ A, A = ∑ i ∈ Finset.range n, 1/(x+i)^2 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [eA]; positivity
  rw [← eA] at hA sum
  obtain ⟨w, hw⟩ : ∃ w, w = 1/(x+n) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 1002/10000 := by rw [hw, div_le_iff₀ yp]; linarith
  rw [← hw] at hS c1 c2 c3 c4
  generalize trigamma (x+n) = Q at *
  generalize tail w = T at *
  have w4 : w^4 ≤ 101/10^6 := by
    calc w^4 ≤ (1002/10000)^4 := by gcongr
      _ ≤ _ := by norm_num
  have eS : (147/10/2^48 + 13/10*η + 802/10^12*w^4)*w ≤ (377/10/2^48 + 13/10*η)*w := by
    refine mul_le_mul_of_nonneg_right ?_ w0.le
    linarith
  have ηw : 0 ≤ η*w := by positivity
  have ηA : 0 ≤ η*A := by positivity
  have ηA1 : η*A ≤ 1/2^42*A := mul_le_mul_of_nonneg_right η1 A0
  have ηw1 : η*w ≤ 1/2^42*w := mul_le_mul_of_nonneg_right η1 w0.le
  have hA' := hA.mono (E := (437/10/2^48 + 21/10*η)*A) (mul_le_mul_of_nonneg_right (by linarith) A0)
  have hS' := hS.mono eS
  have Tp : 0 < T := by linarith
  have Asz : A ≤ 10 := by
    rw [eA]
    calc ∑ i ∈ Finset.range n, 1/(x+i)^2 ≤ ∑ i ∈ Finset.range n, (1:ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have : (1:ℝ) ≤ x + i := by have : (0:ℝ) ≤ i := Nat.cast_nonneg i
                                     linarith
          rw [div_le_one (by positivity)]
          nlinarith
      _ = n := by simp
      _ ≤ 10 := n1
  have c1' := abs_le.mp c1
  have aT : |T| = T := abs_of_pos Tp
  have aA : |A| = A := abs_of_nonneg A0
  have aAT : |A + T| = A + T := abs_of_pos (by linarith)
  have last := hA'.add (E := (468/10/2^48 + 21/10*η)*A + (377/10/2^48 + 13/10*η)*w + 304/100/2^48*T) hS'
    (by rw [aA]; linarith) (by rw [aT]; linarith) (by rw [aA, aT, aAT]; linarith) (by rw [aA, aT]; linarith)
    (by rw [aA, aT, aAT]; linarith)
  refine ⟨last.1, ?_⟩
  have t := abs_add_le (dv (asif_df_add acc (AsIf.Trigamma.series X')) - (A+T)) (T - Q)
  rw [show dv (asif_df_add acc (AsIf.Trigamma.series X')) - (A+T) + (T - Q) =
    dv (asif_df_add acc (AsIf.Trigamma.series X')) - (A + Q) by ring] at t
  have l := last.2
  rw [sum]
  have Qw : η*w ≤ η*Q := mul_le_mul_of_nonneg_left c2 η0
  linarith

/-- The high part of a pair from 10 on is at least 10. -/
theorem high_ten {X : DF} (o : Ok X) (h : 10 ≤ dv X) : 10 ≤ real X.hi := by
  by_contra c
  have c := not_le.mp c
  have s := o.small
  have v : real X.hi + real X.lo = dv X := rfl
  have l := abs_le.mp s
  have p : 9 ≤ real X.hi := by
    by_contra n
    rcases le_or_gt 0 (real X.hi) with a | a
    · rw [abs_of_nonneg a] at l; norm_num at *; linarith
    · rw [abs_of_neg a] at l; norm_num at *; linarith
  have g : 2^(129+23) ≤ (val X.hi).natAbs := by
    have : ((2^152 : ℕ) : ℝ) ≤ (val X.hi).natAbs := by
      unfold real at p
      rw [le_div_iff₀ (by positivity)] at p
      have : (val X.hi : ℝ) ≤ |(val X.hi : ℝ)| := le_abs_self _
      rw [abs_int] at this
      push_cast; norm_num at *; linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.natCast_dvd.mpr (AsIf.Exp2.grain o.hi g)
  have e : real X.hi = m/2^20 := by
    unfold real
    rw [hm, div_eq_div_iff (by positivity) (by positivity)]
    push_cast; ring
  rw [e, div_lt_iff₀ (by positivity)] at c
  have : m ≤ 10*2^20 - 1 := by
    have : m < 10*2^20 := by exact_mod_cast c
    omega
  have : (m:ℝ) ≤ 10*2^20 - 1 := by exact_mod_cast this
  have : real X.hi ≤ 10 - 1/2^20 := by rw [e, div_le_iff₀ (by positivity)]; norm_num at *; linarith
  rw [abs_of_pos (show (0:ℝ) < real X.hi by linarith)] at s
  linarith [le_abs_self (real X.lo)]

/-- The same from 10 on, where only the series runs. -/
theorem ge1_far {X : DF} {x : ℝ} (h : Is X x 0) (x1 : 10 ≤ x) (x2 : x ≤ 2^34) :
    Is (asif_trigamma_ge1_df X) (trigamma x) ((181/10/2^48 + 803/10^12*(1/x)^4)*trigamma x) := by
  have v : dv X = x := by linarith [abs_nonpos_iff.mp h.2]
  have hi := high_ten h.1 (by rw [v]; exact x1)
  have stop : more (⟨0#32, 0#32⟩, X) = false := by
    rw [more_real (s := (⟨0#32, 0#32⟩, X)) h.1.hi]; exact decide_eq_false (not_lt.mpr hi)
  have e : whileLoop more step 64 (⟨0#32, 0#32⟩, X) = some (⟨0#32, 0#32⟩, X) := by
    unfold whileLoop; rw [stop]; rfl
  rw [ge1_eq, e]
  change Is (asif_df_add ⟨0#32, 0#32⟩ (AsIf.Trigamma.series X)) _ _
  have hS := series_near h (by linarith) x2 (le_refl 0) (by positivity) (by simp)
  obtain ⟨c1, c2, c3, c4⟩ := tail_close (y := x) (by linarith)
  have xp : 0 < x := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = 1/x := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 1/10 := by rw [hw]; gcongr
  rw [← hw] at hS c1 c2 c3 c4 ⊢
  generalize trigamma x = Q at *
  generalize tail w = T at *
  have w4 : w^4 ≤ 1/10^4 := by
    calc w^4 ≤ (1/10)^4 := by gcongr
      _ = _ := by norm_num
  have w5 : 0 ≤ w^4*w := by positivity
  have w6 : w^4*w ≤ 1/10^4*w := by gcongr
  have w7 : w^4*w ≤ w^4*Q := by gcongr
  have Tp : 0 < T := by linarith
  have c1' := abs_le.mp c1
  have eS : (147/10/2^48 + 13/10*0 + 802/10^12*w^4)*w = 147/10/2^48*w + 802/10^12*(w^4*w) := by ring
  rw [eS] at hS
  have aT : |T| = T := abs_of_pos Tp
  have a0T : |0 + T| = T := by rw [zero_add, aT]
  have last := pair_zero.add (E := 147/10/2^48*w + 802/10^12*(w^4*w) + 303/100/2^48*T) hS (by simp)
    (by rw [aT]; linarith) (by rw [abs_zero, aT, a0T]; linarith) (by rw [abs_zero, aT]; linarith)
    (by rw [abs_zero, aT, a0T]; linarith)
  rw [zero_add] at last
  refine ⟨last.1, ?_⟩
  have t := abs_add_le (dv (asif_df_add ⟨0#32, 0#32⟩ (AsIf.Trigamma.series X)) - T) (T - Q)
  rw [sub_add_sub_cancel] at t
  have l := last.2
  have e : (181/10/2^48 + 803/10^12*w^4)*Q = 181/10/2^48*Q + 803/10^12*(w^4*Q) := by ring
  rw [e]
  linarith

end AsIfReal.Trigamma
