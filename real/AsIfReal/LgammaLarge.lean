import AsIfReal.LgammaPos
import AsIfReal.DigammaAsym
import AsIfReal.DigammaLarge

/-! The error of `asif_lgamma_pos_df` from 10 to `2^70`: Stirling's series. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Lgamma AsIfReal.Softsign AsIfReal.Stirling
open AsIfReal.Digamma (Arg half_pair)
open AsIfReal.Trigamma (pair_const pair_one)
open Real (log)
open scoped Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {y : DF} {X W w : ℝ}

/-! ### The series -/

/-- The part of the series that the code evaluates with words. -/
noncomputable def tailR (W : ℝ) : ℝ := -1/1680 + W*(1/1188 + W*(-691/360360 + W*(1/156)))

theorem ser_eq (w : ℝ) : ser w = (1/12 + w^2*(-1/360 + w^2*(1/1260 + w^2*tailR (w^2))))*w := by unfold ser tailR; ring

theorem const_word {w : AsIf.MathCore.W} {q e : ℚ} (_ : finite w) (h : |(val w : ℚ)/2^149 - q| ≤ e) : |real w - q| ≤ e := by
  have := (Rat.cast_le (K := ℝ)).mpr h
  unfold real; push_cast at this ⊢; exact this

theorem tail_near {h : AsIf.MathCore.W} (fh : finite h) (W0 : 0 ≤ W) (W1 : W ≤ 10005/10^6) (hh : |real h - W| ≤ 1/2^19*W) :
    finite (fmaf (fmaf (fmaf 0x3bd20d21#32 h 0xbafb5587#32) h 0x3a5ca8f1#32) h 0xba1c09c1#32) ∧
      |real (fmaf (fmaf (fmaf 0x3bd20d21#32 h 0xbafb5587#32) h 0x3a5ca8f1#32) h 0xba1c09c1#32) - tailR W| ≤ 1/2^32 ∧
      -596/10^6 ≤ tailR W ∧ tailR W ≤ -586/10^6 := by
  have fin : finite 0x3bd20d21#32 ∧ finite 0xbafb5587#32 ∧ finite 0x3a5ca8f1#32 ∧ finite 0xba1c09c1#32 := by unfold finite; decide +kernel
  obtain ⟨f0, f1, f2, f3⟩ := fin
  have c0 := const_word (q := 1/156) (e := 1/2^30) f0 (by decide +kernel)
  have c1 := const_word (q := -691/360360) (e := 1/2^30) f1 (by decide +kernel)
  have c2 := const_word (q := 1/1188) (e := 1/2^34) f2 (by decide +kernel)
  have c3 := const_word (q := -1/1680) (e := 1/2^34) f3 (by decide +kernel)
  push_cast at c0 c1 c2 c3
  have hW : |real h| ≤ 10006/10^6 := by
    have := abs_near hh
    rw [abs_of_nonneg W0] at this
    norm_num at *; linarith
  have hd : |real h - W| ≤ 1/2^25 := hh.trans (by norm_num at *; linarith)
  -- One step: the last value is within `e` of `V`.
  have step {p c : AsIf.MathCore.W} {V C e v b E : ℝ} (fp : finite p) (fc : finite c) (hp : |real p - V| ≤ e) (hV : |V| ≤ v) (hc : |real c - C| ≤ b)
      (hC : |C| ≤ 2/1000) (v1 : v ≤ 1/100) (e1 : e ≤ 1/2^20) (b1 : b ≤ 1/2^20) (k : 10006/10^6*e + v/2^25 + b + 1/2^24*(1/10^6 + 101/100*(|C| + 10006/10^6*v)) ≤ E) :
      finite (fmaf p h c) ∧ |real (fmaf p h c) - (C + W*V)| ≤ E := by
    have e0 := (abs_nonneg _).trans hp
    have v0 := (abs_nonneg _).trans hV
    have b0 := (abs_nonneg _).trans hc
    have d : |real p*real h - W*V| ≤ 10006/10^6*e + v/2^25 := by
      have a := abs_add_le ((real p - V)*real h) ((real h - W)*V)
      rw [show (real p - V)*real h + (real h - W)*V = real p*real h - W*V by ring] at a
      have := Erf.mul_le_abs hp hW
      have := Erf.mul_le_abs hd hV
      linarith
    have u : |C + W*V| ≤ |C| + 10006/10^6*v := by
      have a := abs_add_le C (W*V)
      have := Erf.mul_le_abs (show |W| ≤ 10006/10^6 by rw [abs_of_nonneg W0]; linarith) hV
      linarith
    have s : |real p*real h + real c - (C + W*V)| ≤ 10006/10^6*e + v/2^25 + b := by
      have a := abs_add_le (real p*real h - W*V) (real c - C)
      rw [show real p*real h - W*V + (real c - C) = real p*real h + real c - (C + W*V) by ring] at a
      linarith
    have t := abs_near s
    have t' : |real p*real h + real c| ≤ 1/10^6 + (|C| + 10006/10^6*v) := by
      have a := abs_add_le (real p*real h + real c - (C + W*V)) (C + W*V)
      rw [sub_add_cancel] at a
      norm_num at *; linarith
    obtain ⟨f, g⟩ := fma_real fp fh fc (t'.trans (by norm_num at *; linarith))
    refine ⟨f, ?_⟩
    have a := abs_add_le (real (fmaf p h c) - (real p*real h + real c)) (real p*real h + real c - (C + W*V))
    rw [sub_add_sub_cancel] at a
    have C0 := abs_nonneg C
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨g1, e1⟩ := step (v := 65/10^4) (E := 3/2^30) f0 f1 c0 (by norm_num) c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m1 : W*(1/156) ≤ 65/10^6 := by norm_num at *; linarith
  have m1' : 0 ≤ W*(1/156) := by positivity
  obtain ⟨V1, hV1⟩ : ∃ V1, V1 = -691/360360 + W*(1/156) := ⟨_, rfl⟩
  have k1 : -192/10^5 ≤ V1 ∧ V1 ≤ -185/10^5 := by rw [hV1]; constructor <;> norm_num at * <;> linarith
  rw [← hV1] at e1
  obtain ⟨g2, e2⟩ := step (v := 192/10^5) (E := 4/2^34) g1 f2 e1 (by rw [abs_le]; constructor <;> linarith) c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨V2, hV2⟩ : ∃ V2, V2 = 1/1188 + W*V1 := ⟨_, rfl⟩
  have k2 : 82/10^5 ≤ V2 ∧ V2 ≤ 842/10^6 := by
    have a : W*(-192/10^5) ≤ W*V1 := mul_le_mul_of_nonneg_left k1.1 W0
    have b : W*V1 ≤ W*(-185/10^5) := mul_le_mul_of_nonneg_left k1.2 W0
    rw [hV2]; constructor <;> norm_num at * <;> linarith
  rw [← hV2] at e2
  obtain ⟨g3, e3⟩ := step (v := 842/10^6) (E := 1/2^32) g2 f3 e2 (by rw [abs_le]; constructor <;> linarith) c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : tailR W = -1/1680 + W*V2 := by unfold tailR; rw [hV2, hV1]
  rw [e]
  refine ⟨g3, e3, ?_, ?_⟩
  · have := mul_nonneg W0 (show 0 ≤ V2 by linarith); norm_num at *; linarith
  · have : W*V2 ≤ W*(842/10^6) := mul_le_mul_of_nonneg_left k2.2 W0
    norm_num at *; linarith

set_option maxHeartbeats 800000 in
theorem series_near {v u : DF} (hv : Is v w (706/100/2^48*w)) (hu : Is u (w^2) (203/10/2^48*w^2)) (w0 : 1/2^25 ≤ w) (w1 : w ≤ 10002/100000) :
    Is (AsIf.Lgamma.series v u) (ser w) (1/2^50) ∧ 0 ≤ ser w ∧ ser w ≤ 84/10^4 := by
  have wp : 0 < w := lt_of_lt_of_le (by positivity) w0
  have W0 : 1/2^50 ≤ w^2 := by calc _ = (1/2^25:ℝ)^2 := by norm_num
    _ ≤ _ := by gcongr
  have W1 : w^2 ≤ 10005/10^6 := by calc _ ≤ (10002/100000:ℝ)^2 := by gcongr
    _ ≤ _ := by norm_num
  rw [ser_eq]
  generalize w^2 = W at *
  have Wp : 0 < W := lt_of_lt_of_le (by positivity) W0
  have aW : |W| = W := abs_of_pos Wp
  have sW : 203/10/2^48*W ≤ |W|/2^20 := by rw [aW]; norm_num at *; linarith
  have hh := hu.high sW
  rw [aW] at hh
  obtain ⟨g, e, k0, k1⟩ := tail_near hu.1.hi Wp.le W1 hh
  unfold AsIf.Lgamma.series
  dsimp only
  generalize fmaf (fmaf (fmaf 0x3bd20d21#32 u.hi 0xbafb5587#32) u.hi 0x3a5ca8f1#32) u.hi 0xba1c09c1#32 = p at *
  generalize tailR W = q at *
  have c1 := pair_const (h := 0x3a500d01#32) (l := 0xad3fcbfd#32) (y := 1/1260) (e := 1/10^17) (by unfold finite; decide +kernel) (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c2 := pair_const (h := 0xbb360b61#32) (l := 0x2e93e93f#32) (y := -1/360) (e := 1/10^16) (by unfold finite; decide +kernel) (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c3 := pair_const (h := 0x3daaaaab#32) (l := 0xb12aaaab#32) (y := 1/12) (e := 1/10^15) (by unfold finite; decide +kernel) (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at c1 c2 c3
  have hp : Is ⟨p, 0x00000000#32⟩ q (1/2^32) := by
    have := is_word g
    refine ⟨this.1, ?_⟩
    have a := abs_add_le (dv ⟨p, 0#32⟩ - real p) (real p - q)
    rw [sub_add_sub_cancel] at a
    linarith [this.2]
  -- The products with the second and the third coefficient, and with 1/12.
  have aq : |q| = -q := abs_of_neg (by linarith)
  have b1 : -q*W ≤ 596/10^6*W := by gcongr; linarith
  have b2 : 586/10^6*W ≤ -q*W := by gcongr; linarith
  have m1 := hp.mul (E := 24/10^11*W) hu (by rw [aq]; norm_num at *; linarith) sW (by rw [aq, aW]; norm_num at *; linarith) (by rw [aq, aW]; norm_num at *; linarith)
    (by rw [aq, aW]; norm_num at *; linarith)
  have a1 : |q*W| = -q*W := by rw [abs_of_neg (by linarith)]; ring
  have k : 787/10^6 ≤ q*W + 1/1260 ∧ q*W + 1/1260 ≤ 794/10^6 := by constructor <;> norm_num at * <;> linarith
  have s1 := m1.add (E := 24/10^11*W + 3/10^17) c1 (by rw [a1]; norm_num at *; linarith) (by norm_num) (by rw [a1, abs_of_pos (by linarith : 0 < q*W + 1/1260)]; norm_num at *; linarith)
    (by rw [a1]; norm_num at *; linarith) (by rw [a1, abs_of_pos (by linarith : 0 < q*W + 1/1260)]; norm_num at *; linarith)
  have r1 : 1/1260 + W*q = q*W + 1/1260 := by ring
  rw [r1]
  generalize q*W + 1/1260 = S1 at *
  clear m1 hp a1 b1 b2 r1
  have aS : |S1| = S1 := abs_of_pos (by linarith)
  have b1 : S1*W ≤ 794/10^6*W := by gcongr; linarith
  have b2 : 787/10^6*W ≤ S1*W := by gcongr; linarith
  have WW : W*W ≤ 10005/10^6*W := by gcongr
  have WW0 : 0 ≤ W*W := by positivity
  have m2 := s1.mul (E := 26/10^13*W) hu (by rw [aS]; norm_num at *; linarith) sW (by rw [aS, aW]; norm_num at *; linarith) (by rw [aS, aW]; norm_num at *; linarith)
    (by rw [aS, aW]; norm_num at *; linarith)
  have a1 : |S1*W| = S1*W := abs_of_pos (by linarith)
  have k : -2778/10^6 ≤ S1*W + -1/360 ∧ S1*W + -1/360 ≤ -2769/10^6 := by constructor <;> norm_num at * <;> linarith
  have a2 : |S1*W + -1/360| = -(S1*W + -1/360) := abs_of_neg (by linarith)
  have s2 := m2.add (E := 26/10^13*W + 2/10^16) c2 (by rw [a1]; norm_num at *; linarith) (by norm_num) (by rw [a1, a2]; norm_num at *; linarith)
    (by rw [a1]; norm_num at *; linarith) (by rw [a1, a2]; norm_num at *; linarith)
  have r1 : -1/360 + W*S1 = S1*W + -1/360 := by ring
  rw [r1]
  generalize S1*W + -1/360 = S2 at *
  clear m2 s1 a1 b1 b2 r1
  have b1 : -S2*W ≤ 2778/10^6*W := by gcongr; linarith
  have b2 : 2769/10^6*W ≤ -S2*W := by gcongr; linarith
  have m3 := s2.mul (E := 27/10^15*W) hu (by rw [a2]; norm_num at *; linarith) sW (by rw [a2, aW]; norm_num at *; linarith) (by rw [a2, aW]; norm_num at *; linarith)
    (by rw [a2, aW]; norm_num at *; linarith)
  have a1 : |S2*W| = -S2*W := by rw [abs_of_neg (by linarith)]; ring
  have k : 833/10^4 ≤ S2*W + 1/12 ∧ S2*W + 1/12 ≤ 834/10^4 := by constructor <;> norm_num at * <;> linarith
  have a3 : |S2*W + 1/12| = S2*W + 1/12 := abs_of_pos (by linarith)
  have s3 := m3.add (E := 24/10^16) c3 (by rw [a1]; norm_num at *; linarith) (by norm_num) (by rw [a1, a3]; norm_num at *; linarith)
    (by rw [a1]; norm_num at *; linarith) (by rw [a1, a3]; norm_num at *; linarith)
  have r1 : 1/12 + W*S2 = S2*W + 1/12 := by ring
  rw [r1]
  generalize S2*W + 1/12 = S3 at *
  clear m3 s2 a1 b1 b2 r1
  have aw : |w| = w := abs_of_pos wp
  have b1 : S3*w ≤ 834/10^4*w := by gcongr; linarith
  have b2 : 833/10^4*w ≤ S3*w := by gcongr; linarith
  refine ⟨s3.mul hv (by rw [a3]; norm_num at *; linarith) (by rw [aw]; norm_num at *; linarith) (by rw [a3, aw]; norm_num at *; linarith)
    (by rw [a3, aw]; norm_num at *; linarith) (by rw [a3, aw]; norm_num at *; linarith), by linarith, by norm_num at *; linarith⟩

/-! ### All of it -/

theorem root_word : Is ⟨0x3f6b3f8e#32, 0x32864beb#32⟩ (log (2*π)/2) (1/2^48) := by
  have c := pair_const (h := 0x3f6b3f8e#32) (l := 0x32864beb#32) (y := AsIf.Lgamma.root/2^140) (e := 9/10/2^48) (by unfold finite; decide +kernel) (by unfold finite; decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine ⟨c.1, ?_⟩
  have a := c.2
  push_cast at a
  have b := abs_add_le (dv ⟨0x3f6b3f8e#32, 0x32864beb#32⟩ - AsIf.Lgamma.root/2^140) (-(log (2*π)/2 - AsIf.Lgamma.root/2^140))
  rw [show dv ⟨0x3f6b3f8e#32, 0x32864beb#32⟩ - AsIf.Lgamma.root/2^140 + -(log (2*π)/2 - AsIf.Lgamma.root/2^140) =
    dv ⟨0x3f6b3f8e#32, 0x32864beb#32⟩ - log (2*π)/2 by ring, abs_neg] at b
  have d := root_near
  norm_num [-abs_nonneg] at *; linarith

theorem root_size : 918/1000 ≤ log (2*π)/2 ∧ log (2*π)/2 ≤ 919/1000 := by
  have a := abs_le.mp root_near
  have b : (918:ℚ)/1000 + 1/2^139 ≤ AsIf.Lgamma.root/2^140 ∧ AsIf.Lgamma.root/2^140 + 1/2^139 ≤ (919:ℚ)/1000 := by decide +kernel
  have b1 := (Rat.cast_le (K := ℝ)).mpr b.1
  have b2 := (Rat.cast_le (K := ℝ)).mpr b.2
  push_cast at b1 b2
  constructor <;> linarith [a.1, a.2]

/-- The logarithms before the series. -/
theorem large_sum (h : Arg X y) (l : 10*2^149 ≤ val y.hi) (u : val y.hi < 2^70*2^149) :
    Is (large y) (X*log X - X - log X/2 + log (2*π)/2)
      ((2494/100*(X*log X) + 62/100*X + 341/100*log X + 107/10)/2^48) ∧ 9999/1000 ≤ X ∧ X ≤ 2^71 ∧ 23/10 ≤ log X ∧ log X ≤ 50 := by
  have S0 : (0:ℝ) < 2^149 := by positivity
  have rh : 10 ≤ real y.hi ∧ real y.hi < 2^70 := by
    unfold real; rw [le_div_iff₀ S0, div_lt_iff₀ S0]
    exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩
  have n := abs_le.mp h.near
  rw [abs_of_pos (by linarith : 0 < real y.hi)] at n
  have X0 : 9999/1000 ≤ X := by norm_num at *; linarith
  have X1 : X ≤ 2^71 := by norm_num at *; linarith
  have Xp : 0 < X := by linarith
  have big := AsIfReal.Digamma.log_large (X := X) (by linarith)
  have top : log X ≤ 50 := by
    have a := Real.log_le_log Xp X1
    rw [Real.log_pow] at a
    have := Real.log_two_lt_d9
    push_cast at a; linarith
  have i0 : Is y X 0 := ⟨h.ok, by rw [h.value, _root_.sub_self, abs_zero]⟩
  have R : Softplus.Rel y X 0 := ⟨h.ok, by rw [h.value]; simp⟩
  have iL := ln_large R le_rfl (by norm_num) (by norm_num at *; linarith) (X1.trans (by norm_num))
  refine ⟨?_, X0, X1, by linarith, top⟩
  have rs := root_size
  have ir := root_word
  have w1 : finite (fneg 0x3f800000#32) ∧ real (fneg 0x3f800000#32) = -1 := by
    have : finite (fneg 0x3f800000#32) ∧ val (fneg 0x3f800000#32) = -1*2^149 := by unfold finite; decide +kernel
    exact ⟨this.1, by simpa using real_int this.2⟩
  unfold large
  dsimp only
  generalize asif_lgamma_log_df_pos y = L at *
  generalize log (2*π)/2 = c at *
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X*log X := ⟨_, rfl⟩
  have Y1 : X*(23009/10000) ≤ Y := by rw [hY]; gcongr
  have Y2 : Y ≤ X*50 := by rw [hY]; gcongr
  have Y3 : 9999/1000*log X ≤ Y := by rw [hY]; gcongr
  rw [← hY]
  generalize hΛ : log X = Λ at *
  have aΛ : |Λ| = Λ := abs_of_pos (by linarith)
  have a1 : |Λ + -1| = Λ - 1 := by rw [abs_of_pos (by linarith)]; ring
  have aX : |X| = X := abs_of_pos Xp
  -- `log X - 1`, and its product with `X`.
  have i1 := iL.addf (E := (1286/100*Λ + 1267/100)/2^48) w1.1 (by rw [aΛ]; norm_num at *; linarith) (by rw [w1.2, a1, aΛ, abs_neg, abs_one]; linarith)
    (by rw [w1.2, aΛ, abs_neg, abs_one]; norm_num at *; linarith) (by rw [w1.2, a1, aΛ]; norm_num at *; linarith)
  rw [w1.2] at i1
  have pe : X*(Λ + -1) = Y - X := by rw [hY]; ring
  have i2 := i0.mul (E := (1888/100*Y + 667/100*X)/2^48) i1 (by positivity) (by rw [a1]; norm_num at *; linarith)
    (by rw [aX, a1, show X*(Λ-1) = Y - X by rw [hY]; ring]; norm_num at *; linarith)
    (by rw [aX, a1, show X*(Λ-1) = Y - X by rw [hY]; ring]; norm_num at *; linarith) (by
      rw [aX, a1, zero_mul, zero_add, show X*(Λ-1) = Y - X by rw [hY]; ring,
        show (1286/100*Λ + 1267/100)/2^48*X = (1286/100*Y + 1267/100*X)/2^48 by rw [hY]; ring]
      norm_num at *; linarith)
  rw [pe] at i2
  -- Half of the logarithm.
  have iH : Is ⟨fmul (fneg 0x3f000000#32) L.hi, fmul (fneg 0x3f000000#32) L.lo⟩ (-(Λ/2)) ((542/100*Λ + 684/100)/2^48) := by
    have hh := iL.high (by rw [aΛ]; norm_num at *; linarith)
    rw [aΛ] at hh
    have t := abs_sub_abs_le_abs_sub Λ (real L.hi)
    rw [abs_sub_comm, aΛ] at t
    obtain ⟨o, d⟩ := half_pair iL.1 (by norm_num [-abs_nonneg] at *; linarith)
    refine ⟨o, ?_⟩
    generalize dv ⟨fmul (fneg 0x3f000000#32) L.hi, fmul (fneg 0x3f000000#32) L.lo⟩ = z at *
    have a := abs_le.mp d
    have b := abs_le.mp iL.2
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [a.1, a.2, b.1, b.2]
  have aH : |-(Λ/2)| = Λ/2 := by rw [abs_neg, abs_of_pos (by linarith)]
  have aY : |Y - X| = Y - X := abs_of_pos (by linarith)
  have a3 : |Y - X + -(Λ/2)| = Y - X - Λ/2 := by rw [abs_of_pos (by linarith)]; ring
  have i3 := i2.add (E := (2191/100*Y + 364/100*X + 492/100*Λ + 685/100)/2^48) iH (by rw [aY]; norm_num at *; linarith) (by rw [aH]; norm_num at *; linarith)
    (by rw [aY, aH, a3]; linarith) (by rw [aY, aH]; norm_num at *; linarith) (by rw [aY, aH, a3]; norm_num at *; linarith)
  have ac : |c| = c := abs_of_pos (by linarith)
  have i4 := i3.add (E := (2494/100*Y + 62/100*X + 341/100*Λ + 107/10)/2^48) ir (by rw [a3]; norm_num at *; linarith) (by rw [ac]; norm_num at *; linarith)
    (by rw [a3, ac, abs_of_pos (by linarith : 0 < Y - X + -(Λ/2) + c)]; linarith) (by rw [a3, ac]; norm_num at *; linarith)
    (by rw [a3, ac, abs_of_pos (by linarith : 0 < Y - X + -(Λ/2) + c)]; norm_num at *; linarith)
  rw [show Y - X + -(Λ/2) + c = Y - X - Λ/2 + c by ring] at i4
  exact i4

set_option maxHeartbeats 600000 in
/-- **From 10 to `2^70`.** -/
theorem large_near (h : Arg X y) (l : 10*2^149 ≤ val y.hi) (u : val y.hi < 2^70*2^149) :
    Is (cond (flt y.hi 0x4b800000#32) (asif_df_add (large y) (rest y)) (large y)) (lgam X) ((28*lgam X + 30*X)/2^48) ∧ 12 ≤ lgam X := by
  have S0 : (0:ℝ) < 2^149 := by positivity
  obtain ⟨i, X0, X1, L0, L1⟩ := large_sum h l u
  have Xp : 0 < X := by linarith
  have rs := root_size
  have near := stirling_near Xp
  unfold approx at near
  obtain ⟨w, hw⟩ : ∃ w, w = 1/X := ⟨_, rfl⟩
  rw [← hw] at near
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 10002/100000 := by rw [hw, div_le_iff₀ Xp]; linarith
  have tiny : 3617/122400*w^15 ≤ 1/2^53 := by
    calc 3617/122400*w^15 ≤ 3617/122400*(10002/100000)^15 := by gcongr
      _ ≤ _ := by norm_num
  replace near := abs_le.mp (near.trans tiny)
  have sm : 0 ≤ ser w ∧ ser w ≤ 1/11*w := by
    rw [ser_eq]
    have W1 : w^2 ≤ 10005/10^6 := by calc _ ≤ (10002/100000:ℝ)^2 := by gcongr
      _ ≤ _ := by norm_num
    have W0 : 0 ≤ w^2 := by positivity
    have k : 1/13 ≤ 1/12 + w^2*(-1/360 + w^2*(1/1260 + w^2*tailR (w^2))) ∧ 1/12 + w^2*(-1/360 + w^2*(1/1260 + w^2*tailR (w^2))) ≤ 1/11 := by
      have z : finite (0#32 : AsIf.MathCore.W) := by unfold finite; decide +kernel
      generalize w^2 = W at *
      unfold tailR
      have b {x a : ℝ} (hx : |x| ≤ a) : |W*x| ≤ 10005/10^6*a := Erf.mul_le_abs (by rw [abs_of_nonneg W0]; exact W1) hx
      have s {x c a : ℝ} (hx : |x| ≤ a) (e : |c| ≤ a/2) : |c + W*x| ≤ a := by
        have := abs_add_le c (W*x); have := b hx; have := (abs_nonneg _).trans hx; linarith
      have e1 : |-691/360360 + W*(1/156)| ≤ 1/50 := s (by norm_num) (by norm_num)
      have e2 := s (c := 1/1188) e1 (by norm_num)
      have e3 := s (c := -1/1680) e2 (by norm_num)
      have e4 := s (c := 1/1260) e3 (by norm_num)
      have e5 := s (c := -1/360) e4 (by norm_num)
      have e6 := abs_le.mp (b e5)
      constructor <;> linarith [e6.1, e6.2]
    refine ⟨mul_nonneg (by linarith [k.1]) w0.le, ?_⟩
    exact mul_le_mul_of_nonneg_right k.2 w0.le
  have wt := sm.2
  have e2 : (X - 1/2)*log X = X*log X - log X/2 := by ring
  rw [e2] at near
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X*log X := ⟨_, rfl⟩
  have Y1 : X*(23/10) ≤ Y := by rw [hY]; gcongr
  have Y3 : 9999/1000*log X ≤ Y := by rw [hY]; gcongr
  have Y4 : Y ≤ X*50 := by rw [hY]; gcongr
  rw [← hY] at i near
  have low : 12 ≤ lgam X := by
    have q : 9999/1000*(log X - 1) ≤ X*(log X - 1) := by gcongr; linarith
    have := (AsIfReal.Digamma.log_large (X := X) (by linarith))
    have e : X*(log X - 1) = Y - X := by rw [hY]; ring
    linarith [near.1]
  refine ⟨?_, low⟩
  have q3 : log X ≤ 1/9*Y := by linarith
  have q4 : log X ≤ X/4 + 39/100 := by
    have a := Real.log_le_sub_one_of_pos (show 0 < X/4 by positivity)
    rw [Real.log_div Xp.ne' (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at a
    have := Real.log_two_lt_d9
    push_cast at a; linarith
  have fin : (finite 0x4b800000#32) ∧ val 0x4b800000#32 = 2^24*2^149 := by unfold finite; decide +kernel
  have rl := h.near
  rw [AsIf.MathCore.flt_eq h.ok.hi fin.1, fin.2]
  generalize log (2*π)/2 = c at *
  generalize log X = Λ at *
  by_cases k : val y.hi < 2^24*2^149
  · rw [decide_eq_true k, Bool.cond_true]
    have rh2 : real y.hi < 2^24 := by unfold real; rw [div_lt_iff₀ S0]; exact_mod_cast k
    have rh1 : 0 < real y.hi := by
      unfold real; rw [lt_div_iff₀ S0]
      have : (0:ℤ) < val y.hi := by omega
      rw [zero_mul]; exact_mod_cast this
    rw [abs_of_pos rh1] at rl
    have X2 : X ≤ 2^25 := by have := (abs_le.mp rl).2; norm_num at *; linarith
    have w3 : 1/2^25 ≤ w := by rw [hw]; gcongr
    have aw : |w| = w := abs_of_pos w0
    have i0 : Is y X 0 := ⟨h.ok, by rw [h.value, _root_.sub_self, abs_zero]⟩
    have i1 := pair_one.div (E := 706/100/2^48*w) i0 (by norm_num) (by positivity) Xp (by norm_num) (by norm_num)
      (by norm_num at *; linarith) (by norm_num at *; linarith) (by
        rw [abs_one, div_eq_mul_one_div _ X, ← hw]
        refine mul_le_mul_of_nonneg_right ?_ w0.le
        norm_num)
    rw [← hw] at i1
    have small : 706/100/2^48*w ≤ |w|/2^20 := by rw [aw]; norm_num at *; linarith
    have hs0 : 1/2^25*w ≤ w*w := by gcongr
    have hs1 : w*w ≤ 10002/100000*w := by gcongr
    have i3 := i1.mul (E := 203/10/2^48*(w^2)) i1 small small (by rw [aw]; norm_num at *; linarith)
      (by rw [aw]; norm_num at *; linarith) (by rw [aw, pow_two]; norm_num at *; linarith)
    rw [← pow_two] at i3
    obtain ⟨i4, s0, s1⟩ := series_near i1 i3 w3 w1
    unfold rest
    generalize ser w = s at *
    have e1 : |Y - X - Λ/2 + c| = Y - X - Λ/2 + c := abs_of_pos (by linarith)
    have e2 : |Y - X - Λ/2 + c + s| = Y - X - Λ/2 + c + s := abs_of_pos (by linarith)
    have e3 : |s| = s := abs_of_nonneg s0
    have i5 : Is _ _ ((2798/100*Y - 241/100*X + 190/100*Λ + 1385/100)/2^48) :=
      Loose.add (Loose.of i (by rw [e1]; norm_num at *; linarith)) (l := 1/2^24*(1+1/2^18) * |Y - X - Λ/2 + c|) (m := 1/2^24*(1/100)) ⟨i4.1.hi, i4.1.lo, i4.2, by
        refine i4.1.small.trans ?_
        have := (Rsqrt1p.ok_parts i4.1).1
        have t := abs_le.mp i4.2
        have : |dv (AsIf.Lgamma.series (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ y) (asif_df_mul (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ y)
          (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ y)))| ≤ 85/10^4 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith [t.1, t.2]
        gcongr; norm_num [-abs_nonneg] at *; linarith⟩
        (by rw [e1, e2]; norm_num at *; linarith) (by rw [e1, e3]; norm_num at *; linarith) (by rw [e1, e2]; norm_num at *; linarith)
    refine ⟨i5.1, ?_⟩
    have a := abs_le.mp i5.2
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [a.1, a.2, near.1, near.2]
  · rw [decide_eq_false k, Bool.cond_false]
    have rh2 : 2^24 ≤ real y.hi := by unfold real; rw [le_div_iff₀ S0]; exact_mod_cast (not_lt.mp k)
    rw [abs_of_pos (by linarith : 0 < real y.hi)] at rl
    have X2 : 2^23 ≤ X := by have := (abs_le.mp rl).1; norm_num at *; linarith
    have w3 : w ≤ 1/2^23 := by rw [hw]; gcongr
    refine ⟨i.1, ?_⟩
    have a := abs_le.mp i.2
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [a.1, a.2, near.1, near.2, sm.1]

end AsIfReal.Lgamma
