import AsIfReal.DigammaAsym

/-! The error of `asif_digamma_ge1_df` from 10 on, and for all arguments from 1 on. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Digamma (lossTop gapTop)
open AsIfReal.Trigamma (pair_const pair_one lit)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {r x : DF} {X w W0 τ γ e g E : ℝ} {a b t c : W}

/-! ### The logarithm and the sum -/

theorem log_large (h : 999/100 ≤ X) : 23009/10000 ≤ log X := by
  have a : Near 60 (AsIf.Digamma.ratio (2^60) 156 125) 0 (log ((156:ℕ)/(125:ℕ))) :=
    ratio_near (by norm_num) (by decide) (by decide) (by decide)
  have b := a.lower (by norm_num)
  have c : (22154:ℤ)*2^60 ≤ (AsIf.Digamma.ratio (2^60) 156 125).lo*100000 := by decide +kernel
  have c : (22154:ℝ)*2^60 ≤ (AsIf.Digamma.ratio (2^60) 156 125).lo*100000 := by exact_mod_cast c
  generalize (AsIf.Digamma.ratio (2^60) 156 125).lo = R at *
  have d : 22154/100000 ≤ log (156/125) := by push_cast at b; linarith
  have e : log (2^3*(156/125)) = 3*log 2 + log (156/125) := by
    rw [log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
  have g := log_le_log (by norm_num : (0:ℝ) < 2^3*(156/125)) (show (2^3*(156/125):ℝ) ≤ X by norm_num; linarith)
  have := Real.log_two_gt_d9
  rw [e] at g; norm_num at *; linarith

/-- The error of the logarithm in units of `2^-48`. -/
theorem loss_le {e : ℤ} (l : 3 ≤ e) : (lossTop e : ℝ)/2^160 + 53/10/2^48 ≤ (75/10*e + 1356/100)/2^48 := by
  have : ((e.toNat : ℕ) : ℝ) = e := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  unfold lossTop gapTop
  push_cast
  rw [this]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num
  linarith

theorem ln_near (h : Arg X x) (l : 10*2^149 ≤ val x.hi) (u : val x.hi < 2^48*2^149) :
    ∃ e : ℤ, 3 ≤ e ∧ e < 48 ∧ e*(6931/10000) ≤ log X ∧ Is (asif_lgamma_log_df_pos x) (log X) ((75/10*e + 1356/100)/2^48) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have rh : 10 ≤ real x.hi ∧ real x.hi < 2^48 := by
    unfold real; rw [le_div_iff₀ T, div_lt_iff₀ T]
    exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩
  have ah : |real x.hi| = real x.hi := abs_of_pos (by linarith)
  have n := abs_le.mp h.near
  rw [ah] at n
  obtain ⟨e, m, P, -, -, ok, near⟩ := log_real h.ok (by linarith) rh.2 (h.grid (by omega))
  rw [h.value] at near
  have big := log_large (X := X) (by norm_num at *; linarith)
  have near := near.trans (loss_le P.low)
  have e1 : (e:ℝ) ≤ 48 := by exact_mod_cast P.high.le
  have e0 : (3:ℝ) ≤ e := by exact_mod_cast P.low
  refine ⟨e, P.low, P.high, ?_, ok ?_, near⟩
  · have p0 : (0:ℝ) < 2^e := by positivity
    have a : (1 - 1/2^24)*2^e ≤ X := by
      have : (2:ℝ)^e ≤ real x.hi := by
        rw [P.head]; exact le_mul_of_one_le_left p0.le (by linarith [show (0:ℝ) ≤ (m:ℝ)/2^23 by positivity])
      calc (1 - 1/2^24)*(2:ℝ)^e ≤ (1 - 1/2^24)*real x.hi := by gcongr
        _ ≤ _ := by linarith [n.1]
    have b := log_le_log (by norm_num at *; positivity) a
    rw [log_mul (by norm_num) p0.ne', log_zpow] at b
    have c : -(1/2^23) ≤ log (1 - 1/2^24) := by
      refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num)); norm_num
    have d := Real.log_two_gt_d9
    have : (e:ℝ)*0.6931471803 ≤ e*log 2 := mul_le_mul_of_nonneg_left d.le (by linarith)
    norm_num at *; linarith
  · have t := abs_sub_abs_le_abs_sub (log X) (dv (asif_lgamma_log_df_pos x))
    rw [abs_sub_comm, abs_of_pos (by linarith : 0 < log X)] at t
    norm_num [-abs_nonneg] at *; linarith

theorem asym_row (w : ℝ) : asym w = w/2 - w^2*(-1/12 + w^2*(1/120 + w^2*rowOf (w^2))) := by
  unfold asym rowOf; ring

/-- The code from 10 on. -/
def large (x : DF) : DF :=
  let inv := asif_df_div ⟨0x3f800000#32, 0#32⟩ x
  let res := asif_df_add (asif_lgamma_log_df_pos x) ⟨fmul (fneg 0x3f000000#32) inv.hi, fmul (fneg 0x3f000000#32) inv.lo⟩
  cond (flt x.hi 0x4b800000#32) (asif_df_add res (series (asif_df_mul inv inv))) res

set_option maxHeartbeats 1000000 in
theorem seg_large (h : Arg X x) (l : 10*2^149 ≤ val x.hi) (u : val x.hi < 2^48*2^149) :
    Is (large x) (digamma X) (26/2^48 * |digamma X|) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have rh : 10 ≤ real x.hi ∧ real x.hi < 2^48 := by
    unfold real; rw [le_div_iff₀ T, div_lt_iff₀ T]
    exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩
  have ah : |real x.hi| = real x.hi := abs_of_pos (by linarith)
  have n := abs_le.mp h.near
  rw [ah] at n
  have X0 : 9999/1000 ≤ X := by norm_num at *; linarith
  have X1 : X ≤ 2^49 := by norm_num at *; linarith
  have Xp : 0 < X := by linarith
  obtain ⟨e, e3, e48, le, iL⟩ := ln_near h l u
  have big := log_large (X := X) (by linarith)
  have top : log X ≤ 35 := by
    have a := log_le_log Xp X1
    rw [log_pow] at a
    have := Real.log_two_lt_d9
    push_cast at a; linarith
  have near := digamma_near Xp
  rw [asym_row] at near
  obtain ⟨w, hw⟩ : ∃ w, w = 1/X := ⟨_, rfl⟩
  rw [← hw] at near
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 10002/100000 := by rw [hw, div_le_iff₀ Xp]; linarith
  have w2 : 1/2^49 ≤ w := by rw [hw]; gcongr
  have aw : |w| = w := abs_of_pos w0
  have hs : w*w ≤ 10002/100000*w := by gcongr
  -- The reciprocal and its half.
  have i0 : Is x X 0 := ⟨h.ok, by rw [h.value, _root_.sub_self, abs_zero]⟩
  have i1 := pair_one.div (E := 706/100/2^48*w) i0 (by norm_num) (by positivity) Xp (by norm_num) (by norm_num)
    (by norm_num at *; linarith) (by norm_num at *; linarith) (by
      rw [abs_one, div_eq_mul_one_div _ X, ← hw]
      refine mul_le_mul_of_nonneg_right ?_ w0.le
      norm_num)
  rw [← hw] at i1
  unfold large
  dsimp only
  generalize asif_df_div ⟨0x3f800000#32, 0#32⟩ x = I at *
  have small : 706/100/2^48*w ≤ |w|/2^20 := by rw [aw]; norm_num at *; linarith
  have iH : Is ⟨fmul (fneg 0x3f000000#32) I.hi, fmul (fneg 0x3f000000#32) I.lo⟩ (-(w/2)) (354/100/2^48*w) := by
    have hh := i1.high small
    rw [aw] at hh
    have t := abs_sub_abs_le_abs_sub w (real I.hi)
    rw [abs_sub_comm, aw] at t
    obtain ⟨o, d⟩ := half_pair i1.1 (by norm_num [-abs_nonneg] at *; linarith)
    refine ⟨o, ?_⟩
    generalize dv ⟨fmul (fneg 0x3f000000#32) I.hi, fmul (fneg 0x3f000000#32) I.lo⟩ = y at *
    have a := abs_le.mp d
    have b := abs_le.mp i1.2
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  -- The first sum.
  have ab : |log X| = log X := abs_of_pos (by linarith)
  have ah2 : |-(w/2)| = w/2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have e0 : (3:ℝ) ≤ e := by exact_mod_cast e3
  have e1 : (e:ℝ) ≤ 48 := by exact_mod_cast e48.le
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = log X := ⟨_, rfl⟩
  rw [← hΛ] at iL big top ab le near
  have a1 : |Λ + -(w/2)| = Λ - w/2 := by rw [abs_of_pos (by linarith)]; ring
  have i2 := iL.add (E := (75/10*e + 1356/100 + 354/100*w + 303/100*Λ)/2^48) iH (by rw [ab]; norm_num at *; linarith)
    (by rw [ah2]; norm_num at *; linarith) (by rw [a1, ab, ah2]; linarith) (by rw [ab, ah2]; norm_num at *; linarith) (by
      rw [a1, ab, ah2]; norm_num at *; linarith)
  generalize asif_df_add (asif_lgamma_log_df_pos x) ⟨fmul (fneg 0x3f000000#32) I.hi, fmul (fneg 0x3f000000#32) I.lo⟩ = R at *
  -- What the logarithm gives.
  have key : 75/10*e + 1356/100 + 606/100*Λ + 871/100 ≤ 26*Λ := by
    by_cases c : e = 3
    · subst c; push_cast; linarith
    · have : (4:ℝ) ≤ e := by exact_mod_cast (by omega : 4 ≤ e)
      linarith
  have bern : 3617/8160*w^16 ≤ 1/2^53 := by
    calc 3617/8160*w^16 ≤ 3617/8160*(10002/100000)^16 := by gcongr
      _ ≤ _ := by norm_num
  have fin : (finite 0x4b800000#32) ∧ val 0x4b800000#32 = 2^24*2^149 := by unfold finite; decide +kernel
  rw [AsIf.MathCore.flt_eq h.ok.hi fin.1, fin.2]
  have vs := rowOf_size (W0 := w^2) (by positivity) (by rw [pow_two]; linarith)
  have ws : w^2 ≤ 10005/10^6 := by rw [pow_two]; linarith
  have ws0 : 0 < w^2 := by positivity
  have ws2 : w^2*w^2 ≤ 10005/10^6*(10005/10^6) := by gcongr
  have ws4 : w^2*w^2 ≤ 10005/10^6*w^2 := by gcongr
  have ws3 : 0 < w^2*w^2 := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = -1/12 + w^2*(1/120 + w^2*rowOf (w^2)) := ⟨_, rfl⟩
  have Q1 : -1/12 ≤ Q ∧ Q ≤ -83/1000 := by
    have v2 : w^2*(-4/1000) ≤ w^2*rowOf (w^2) := mul_le_mul_of_nonneg_left vs.1 ws0.le
    have v1 : w^2*rowOf (w^2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ws0.le (by linarith [vs.2])
    have u1 : 0 ≤ w^2*(1/120 + w^2*rowOf (w^2)) := mul_nonneg ws0.le (by linarith)
    have u2 : w^2*(1/120 + w^2*rowOf (w^2)) ≤ w^2*(1/120) := mul_le_mul_of_nonneg_left (by linarith) ws0.le
    rw [hQ]; constructor <;> linarith
  rw [← hQ] at near
  have q1 : w^2*(-1/12) ≤ w^2*Q := mul_le_mul_of_nonneg_left Q1.1 ws0.le
  have q2 : w^2*Q ≤ w^2*(-83/1000) := mul_le_mul_of_nonneg_left Q1.2 ws0.le
  have near := abs_le.mp near
  have ψ0 : 0 < digamma X := by norm_num at *; linarith
  have aψ : |digamma X| = digamma X := abs_of_pos ψ0
  by_cases c : val x.hi < 2^24*2^149
  · rw [decide_eq_true c, Bool.cond_true]
    have rh2 : real x.hi < 2^24 := by unfold real; rw [div_lt_iff₀ T]; exact_mod_cast c
    have w3 : 1/2^25 ≤ w := by rw [hw]; gcongr; norm_num at *; linarith
    have hs0 : 1/2^25*w ≤ w*w := by gcongr
    have i3 := i1.mul (E := 203/10/2^48*(w^2)) i1 small small (by rw [aw]; norm_num at *; linarith)
      (by rw [aw]; norm_num at *; linarith) (by rw [aw, pow_two]; norm_num at *; linarith)
    rw [← pow_two] at i3
    have i4 := series_near i3 (by rw [pow_two]; norm_num at *; linarith) (by linarith)
    rw [← hQ] at i4
    have a2 : |w^2*Q| = -(w^2*Q) := abs_of_neg (by linarith)
    have a3 : |Λ + -(w/2)| = Λ - w/2 := a1
    have a4 : |Λ + -(w/2) + w^2*Q| = Λ - w/2 + w^2*Q := by rw [abs_of_pos (by linarith)]; ring
    have i5 := i2.add (E := (75/10*e + 1356/100 + 606/100*Λ + 127/100)/2^48 + 193/10^12*(w^2*w^2)) i4 (by rw [a3]; norm_num at *; linarith)
      (by rw [a2]; norm_num at *; linarith) (by rw [a4, a3, a2]; linarith) (by rw [a3, a2]; norm_num at *; linarith) (by
        rw [a4, a3, a2]; norm_num at *; linarith)
    refine ⟨i5.1, ?_⟩
    have := abs_le.mp i5.2
    rw [aψ, abs_le]
    constructor <;> norm_num at * <;> linarith
  · rw [decide_eq_false c, Bool.cond_false]
    have rh2 : 2^24 ≤ real x.hi := by
      unfold real; rw [le_div_iff₀ T]; exact_mod_cast (not_lt.mp c)
    have w3 : w ≤ 1/2^23 := by rw [hw, div_le_iff₀ Xp]; norm_num at *; linarith
    have hs1 : w^2 ≤ 1/2^46 := by
      calc w^2 ≤ (1/2^23)^2 := by gcongr
        _ = _ := by norm_num
    refine ⟨i2.1, ?_⟩
    have := abs_le.mp i2.2
    rw [aψ, abs_le]
    constructor <;> norm_num at * <;> linarith

/-! ### All arguments from 1 on -/

theorem flt_int {a b : W} {n : ℤ} (fa : finite a) (fb : finite b) (h : val b = n*2^149) : flt a b = decide (val a < n*2^149) := by
  rw [AsIf.MathCore.flt_eq fa fb, h]

/-- **`asif_digamma_ge1_df`**: the error is at most `26*2^-48` relative to the result, and `23*2^-48` below 10. -/
theorem ge1_both (h : Arg X x) (X1 : 1 ≤ X) (u : val x.hi < 2^48*2^149) (far : 1/2^27 ≤ |X - root|) :
    Is (asif_digamma_ge1_df x) (digamma X) (26/2^48 * |digamma X|) ∧
      (val x.hi < 10*2^149 → Is (asif_digamma_ge1_df x) (digamma X) (23/2^48 * |digamma X|)) := by
  have w : (finite 0x40000000#32 ∧ val 0x40000000#32 = 2*2^149) ∧ (finite 0x40800000#32 ∧ val 0x40800000#32 = 4*2^149) ∧
      (finite 0x40c00000#32 ∧ val 0x40c00000#32 = 6*2^149) ∧ (finite 0x41200000#32 ∧ val 0x41200000#32 = 10*2^149) ∧
      (finite 0x57800000#32 ∧ val 0x57800000#32 = 2^48*2^149) := by unfold finite; decide +kernel
  obtain ⟨w2, w4, w6, w10, w48⟩ := w
  have f := h.ok.hi
  have low := hi_ge h.ok 125 (h.ge _ (by push_cast; linarith))
  have t12 := (AsIf.Digamma.eval_eq (asif_df_add_f (asif_df_mul_f x 0x40000000#32) (fneg 0x40400000#32))).1
  have t24 := (AsIf.Digamma.eval_eq (asif_df_add_f x (fneg 0x40400000#32))).2.1
  have t46 := (AsIf.Digamma.eval_eq (asif_df_add_f x (fneg 0x40a00000#32))).2.2.1
  have t610 := (AsIf.Digamma.eval_eq (asif_df_add_f (asif_df_mul_f x 0x3f000000#32) (fneg 0x40800000#32))).2.2.2
  have weak {r : DF} (i : Is r (digamma X) (22/2^48 * |digamma X|)) : Is r (digamma X) (23/2^48 * |digamma X|) :=
    i.mono (by gcongr; norm_num)
  have both {r : DF} (i : Is r (digamma X) (23/2^48 * |digamma X|)) :
      Is r (digamma X) (26/2^48 * |digamma X|) ∧ (val x.hi < 10*2^149 → Is r (digamma X) (23/2^48 * |digamma X|)) :=
    ⟨i.mono (by gcongr; norm_num), fun _ => i⟩
  unfold asif_digamma_ge1_df
  dsimp only
  rw [flt_int f w2.1 w2.2, flt_int f w4.1 w4.2, flt_int f w6.1 w6.2, flt_int f w10.1 w10.2, t12, t24, t46, t610]
  by_cases c1 : val x.hi < 2*2^149
  · rw [decide_eq_true c1, Bool.cond_true]; exact both (seg_12 h (by norm_num at *; omega) c1 X1 far)
  rw [decide_eq_false c1, Bool.cond_false]
  by_cases c2 : val x.hi < 4*2^149
  · rw [decide_eq_true c2, Bool.cond_true]; exact both (weak (seg_24 h (by omega) c2))
  rw [decide_eq_false c2, Bool.cond_false]
  by_cases c3 : val x.hi < 6*2^149
  · rw [decide_eq_true c3, Bool.cond_true]; exact both (weak (seg_46 h (by omega) c3))
  rw [decide_eq_false c3, Bool.cond_false]
  by_cases c4 : val x.hi < 10*2^149
  · rw [decide_eq_true c4, Bool.cond_true]; exact both (weak (seg_610 h (by omega) c4))
  rw [decide_eq_false c4, Bool.cond_false]
  have n : fle 0x57800000#32 x.hi = false := by
    rw [Bool.eq_false_iff, ne_eq, AsIf.MathCore.fle_iff w48.1 f, w48.2]; exact not_le.mpr u
  rw [n, Bool.cond_false]
  exact ⟨seg_large h (by omega) u, fun c => absurd c c4⟩

theorem ge1_near (h : Arg X x) (X1 : 1 ≤ X) (u : val x.hi < 2^48*2^149) (far : 1/2^27 ≤ |X - root|) :
    Is (asif_digamma_ge1_df x) (digamma X) (26/2^48 * |digamma X|) := (ge1_both h X1 u far).1

theorem ge1_low (h : Arg X x) (X1 : 1 ≤ X) (u : val x.hi < 10*2^149) (far : 1/2^27 ≤ |X - root|) :
    Is (asif_digamma_ge1_df x) (digamma X) (23/2^48 * |digamma X|) :=
  (ge1_both h X1 (u.trans (by norm_num)) far).2 u

end AsIfReal.Digamma
