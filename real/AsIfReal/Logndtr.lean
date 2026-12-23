import AsIfReal.LogndtrNear
import AsIf.MathCore.LogndtrAll
import AsIf.MathCore.LogndtrCover

/-! `as_if_logndtrf_cr` is correctly rounded: the logarithm of the normal distribution function. -/

set_option autoImplicit false

namespace AsIfReal.Logndtr
open AsIf AsIf.Logndtr AsIf.MathCore AsIf.EFT.Lane Real Softsign AsIfReal.Erf
open AsIf.Grid hiding root
open AsIf.Ncdf (arg)
open AsIf.Erfcx (negPair)
open AsIf.Logerfc (erfPair ratioPair onePair word ln2Pair Job fallAt lossAt farAt backOf)
open AsIfReal.Normcdf (root root_near root_pos root_two tail_half tail_pos tail_anti normcdf_side side two_pos' two_sq two_low two_high arg_near inv2_near)
open AsIfReal.Erf (tailAt)
open AsIfReal.Logerfc (erfcx_between factor_sharp rel_of log_floor low_code high_low log_low_real valid_of erf_in erfIn withSign with_sign real_sign
  code_low code_high nearest_beside no_mid fused_code ln2_rel rel_abs log1p_small slopeGap)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### From 2.2 on -/

section High
open Softplus (Rel)
open AsIfReal.Logerfc (signedBy word_near one_pair xor_and exp_low)
variable {a : W}

theorem word_neg {r : DF} (h : finite r.hi) (l : finite r.lo) (n : dv r < 0) : Nearest (-dv r) (word r ^^^ 0x80000000#32) := by
  rcases Softsign.nearest_sum h l (show real r.hi + real r.lo ≠ 0 from n.ne) with N | N
  · exact absurd N.1 (not_lt.mpr n.le)
  · unfold word; rw [xor_and N.2.1]; exact N.2.2

theorem lossLn2_near : Fit 0.6933 lossLn2 ∧ |dv lossLn2 + log 2| ≤ 0.07/2^48 := by
  have R := ln2_rel.neg
  change Rel (negPair ln2Pair) (-log 2) 0.1 at R
  rw [show negPair ln2Pair = lossLn2 by decide +kernel] at R
  have l0 := log_two_gt_d9
  have l1 := log_two_lt_d9
  have e := R.err
  rw [abs_neg, abs_of_pos (a := log 2) (by linarith), sub_neg_eq_add] at e
  have b := abs_le.mp e
  refine ⟨Fit.of_ok R.ok (B := 0.69315) ?_ (by norm_num) (by norm_num), e.trans (by norm_num at l1 ⊢; linarith)⟩
  rw [abs_le]; constructor <;> norm_num at b l0 l1 ⊢ <;> linarith [b.1, b.2]

/-- The two sums of the lower tail. -/
theorem fall_sum {p l : DF} {P U A : ℝ} (op : Ok p) (dp : dv p = -P) (P0 : 2 ≤ P) (P1 : P ≤ 2^46) (ol : Ok l) (near : |dv l + U| ≤ A/2^48)
    (U0 : 0 ≤ U) (U1 : U ≤ 2^10) (A1 : A ≤ 2^48) :
    finite (asif_df_add p (asif_df_add lossLn2 l)).hi ∧ finite (asif_df_add p (asif_df_add lossLn2 l)).lo ∧
    |dv (asif_df_add p (asif_df_add lossLn2 l)) + (P + log 2 + U)| ≤ (6.04*(P + log 2 + U) + 1.0001*A + 0.09)/2^48 := by
  have A0 : 0 ≤ A := by
    by_contra c
    have : A/2^48 < 0 := div_neg_of_neg_of_pos (not_le.mp c) (by positivity)
    linarith [abs_nonneg (dv l + U)]
  have a1 : A/2^48 ≤ 1 := by rw [div_le_one (by positivity)]; exact A1
  have a0 : 0 ≤ A/2^48 := by positivity
  have F1 : Fit (P*(1+1/2^22)) p := Fit.of_ok op (B := P) (by rw [dp, abs_neg, abs_of_pos (by linarith)]) le_rfl (by linarith)
  have F2 : Fit ((U + A/2^48)*(1+1/2^22)) l := Fit.of_ok ol (B := U + A/2^48) (by
    have b := abs_le.mp near
    rw [abs_le]; constructor <;> linarith [b.1, b.2]) le_rfl (by linarith)
  obtain ⟨F3, n3⟩ := lossLn2_near
  have l0 := log_two_gt_d9
  obtain ⟨g1, e1⟩ := add_fit F3 F2 (by norm_num; linarith) (by norm_num at U1 a1 ⊢; linarith)
  obtain ⟨g2, e2⟩ := add_fit F1 g1 (by norm_num; linarith) (by norm_num at U1 a1 P1 ⊢; linarith)
  refine ⟨g2.hi, g2.lo, ?_⟩
  generalize dv (asif_df_add p (asif_df_add lossLn2 l)) = d2 at *
  generalize dv (asif_df_add lossLn2 l) = d1 at *
  generalize dv lossLn2 = d3 at *
  rw [dp] at e2
  obtain ⟨k1, k2⟩ := abs_le.mp e1
  obtain ⟨k3, k4⟩ := abs_le.mp e2
  obtain ⟨k5, k6⟩ := abs_le.mp n3
  obtain ⟨k7, k8⟩ := abs_le.mp near
  clear F1 F2 F3 g1 g2 op ol e1 e2 n3 near
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem ratio_floor {t : ℝ} (h0 : 3/2 ≤ t) (h1 : t ≤ 2^25) : -log (erfcx t) ≤ 2^10 := by
  have tp : 0 < t := by linarith
  obtain ⟨b0, -, -⟩ := erfcx_between h0
  have l1 := log_le_log (by positivity) b0
  have l2 : -(26:ℝ) ≤ log (0.458/t) := by
    have : exp (-26) ≤ 0.458/t := by
      rw [le_div_iff₀ tp]
      have e1 : exp (-26:ℝ) = (exp (-1))^26 := by rw [← exp_natCast_mul]; norm_num
      have e2 : exp (-1:ℝ) ≤ 0.3679 := exp_neg_one_lt_d9.le.trans (by norm_num)
      have e3 : (exp (-1:ℝ))^26 ≤ 0.3679^26 := pow_le_pow_left₀ (exp_pos _).le e2 26
      rw [e1]
      exact le_trans (b := 0.3679^26*2^25) (by gcongr) (by norm_num)
    have := log_le_log (exp_pos _) this
    rwa [log_exp] at this
  norm_num at l1 l2 ⊢; linarith

/-- The lower tail as an exponential. -/
theorem tail_split (x : ℝ) : tailAt 1 root x = 1/2*(exp (-(x^2/2))*erfcx (x/√2)) := by
  rw [tail_half, erfc_eq_erfcx, div_pow, two_sq]

theorem size_split (x : ℝ) : sizeF true x = x^2/2 + log 2 + -log (erfcx (x/√2)) := by
  have E := erfcx_pos (x/√2)
  have X := exp_pos (-(x^2/2))
  simp only [sizeF, side, Bool.cond_true]
  rw [tail_split, log_mul (by norm_num) (by positivity), log_mul X.ne' E.ne', log_exp, one_div, log_inv]; ring

/-- The conditions of `fall_zone`. -/
def fallOk (x0 x1 l rate : ℚ) (N : ℕ) : Bool :=
  decide (22/10 ≤ x0) && (decide (x1 ≤ 2^23) && (Nat.ble N 26 && (decide (0 ≤ l) && (decide (l ≤ 64) &&
    (decide (79789/100000/x0 ≤ (1 - l/64)^64) &&
      (cond (decide (x1 ≤ 14)) (decide (1001/1000*x1 ≤ 6477/10000*2^N) &&
          decide (607/100 + (1001/1000*((15*(N+1) + 114/10)/2 + 10002/10000*(38 + 192/100*x1^2)) + 1/10)/(x0^2/2 + 693/1000 + l) ≤ rate))
        (decide (201/100*x1 ≤ 6477/10000*2^N) &&
          decide (13758/1000 + (1001/1000*((15*(N+1) + 114/10)/2 + 76) + 1/10)/(x0^2/2) ≤ rate))))))))

theorem fall_core {A rate : ℝ} (fa : finite a) (a0 : 2.2 ≤ real a) (a1 : real a ≤ 2^23) (ol : Ok (asif_log_df (ratioSum a) 0#32))
    (near : |dv (asif_log_df (ratioSum a) 0#32) + -log (erfcx (real a/√2))| ≤ A/2^48) (A1 : A ≤ 2^20 + 7.7*(real a^2/2))
    (hr : 6.04*sizeF true (real a) + 1.0001*A + 0.09 ≤ rate*sizeF true (real a)) :
    ∃ V, Nearest V (word (fallLog a) ^^^ 0x80000000#32) ∧ |V - sizeF true (real a)| ≤ rate/2^48*sizeF true (real a) := by
  have ap : 0 < real a := by linarith
  have s2 := two_pos'
  have t0 : 3/2 ≤ real a/√2 := by rw [le_div_iff₀ s2]; have := two_high; norm_num at this a0 ⊢; linarith
  have t1 : real a/√2 ≤ 2^25 := by rw [div_le_iff₀ s2]; have := two_low; norm_num at this a1 ⊢; linarith
  obtain ⟨-, -, b2⟩ := erfcx_between t0
  have U0 : 0 ≤ -log (erfcx (real a/√2)) := neg_nonneg.mpr (log_nonpos (erfcx_pos _).le (b2.trans (by norm_num)))
  have U1 := ratio_floor t0 t1
  obtain ⟨oq, dq⟩ := square_half fa (le_trans (by norm_num) a0) (a1.trans (by norm_num))
  have P0 : 2 ≤ real a^2/2 := by have : 2.2^2 ≤ real a^2 := by gcongr
                                 norm_num at this ⊢; linarith
  have P1 : real a^2/2 ≤ 2^45 := by have : real a^2 ≤ (2^23)^2 := by gcongr
                                    norm_num at this ⊢; linarith
  have h := fall_sum oq dq P0 (P1.trans (by norm_num)) ol near U0 U1 (by norm_num at A1 P1 ⊢; linarith)
  rw [size_split] at *
  change finite (fallLog a).hi ∧ finite (fallLog a).lo ∧ |dv (fallLog a) + _| ≤ _ at h
  obtain ⟨f1, f2, near⟩ := h
  have l0 := log_two_gt_d9
  have l1 := log_two_lt_d9
  generalize -log (erfcx (real a/√2)) = U at *
  generalize real a^2/2 = P at *
  obtain ⟨d, hd⟩ : ∃ d, d = dv (fallLog a) := ⟨_, rfl⟩
  rw [← hd] at near
  obtain ⟨M, hM⟩ : ∃ M, M = P + log 2 + U := ⟨_, rfl⟩
  rw [← hM] at near hr ⊢
  have M0 : P ≤ M := by linarith
  have n : d < 0 := by
    have b := (abs_le.mp near).2
    have : (6.04*M + 1.0001*A + 0.09)/2^48 < M := by rw [div_lt_iff₀ (by positivity)]; norm_num at A1 ⊢; linarith
    linarith
  refine ⟨-dv (fallLog a), word_neg f1 f2 (hd ▸ n), ?_⟩
  rw [← hd, show -d - M = -(d + M) by ring, abs_neg]
  refine near.trans ?_
  rw [div_mul_eq_mul_div]
  gcongr

theorem fall_zone {x0 x1 l rate : ℚ} {N : ℕ} (ok : fallOk x0 x1 l rate N = true) (fa : finite a) (h1 : (x0:ℝ) ≤ real a) (h2 : real a < x1) :
    ∃ V, Nearest V (word (fallLog a) ^^^ 0x80000000#32) ∧ |V - sizeF true (real a)| ≤ rate/2^48*sizeF true (real a) := by
  unfold fallOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨a0, a1, N26, l0, l1, hl, side⟩ := ok
  have a0 := (Rat.cast_le (K := ℝ)).mpr a0
  have a1 := (Rat.cast_le (K := ℝ)).mpr a1
  have l0 := (Rat.cast_le (K := ℝ)).mpr l0
  have l1 := (Rat.cast_le (K := ℝ)).mpr l1
  have hl := (Rat.cast_le (K := ℝ)).mpr hl
  push_cast at a0 a1 l0 l1 hl
  have x0p : (0:ℝ) < x0 := by linarith
  have ap : 0 < real a := by linarith
  have a22 : 2.2 ≤ real a := by norm_num at a0 ⊢; linarith
  have a23 : real a ≤ 2^23 := h2.le.trans a1
  have s2 := two_pos'
  have t0 : 3/2 ≤ real a/√2 := by rw [le_div_iff₀ s2]; have := two_high; norm_num at this a22 ⊢; linarith
  obtain ⟨os, near⟩ := sum_rel fa a22 a23
  obtain ⟨b0, b1, b2⟩ := erfcx_between t0
  have W0 := erfcx_pos (real a/√2)
  have eM := size_split (real a)
  have low : 0.6477/real a ≤ erfcx (real a/√2) := by
    refine le_trans ?_ b0
    rw [div_div_eq_mul_div]
    gcongr
    have := two_low; norm_num at this ⊢; linarith
  have Ul : (l:ℝ) ≤ -log (erfcx (real a/√2)) := by
    refine log_floor W0 l1 (b1.trans (le_trans ?_ hl))
    rw [div_div_eq_mul_div]
    have := two_high
    calc 0.56419*√2/real a ≤ 79789/100000/real a := by gcongr; norm_num at this ⊢; linarith
      _ ≤ _ := by gcongr
  have ln0 := log_two_gt_d9
  have Z : (x0:ℝ)^2 ≤ real a^2 := by gcongr
  have T : (0:ℝ) < 2^N := by positivity
  have x1p : (0:ℝ) < x1 := ap.trans h2
  have low1 : 0.6477/(x1:ℝ) ≤ erfcx (real a/√2) := le_trans (by gcongr) low
  have eA (B : ℝ) : (15*((N:ℝ)+1)+11.4)/2^49 + B/2^48 = ((15*(N+1)+114/10)/2 + B)/2^48 := by ring
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have N1 : (N:ℝ) ≤ 26 := by exact_mod_cast N26
  by_cases c : x1 ≤ 14
  · rw [decide_eq_true c, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at side
    have c := (Rat.cast_le (K := ℝ)).mpr c
    have hN := (Rat.cast_le (K := ℝ)).mpr side.1
    have hr := (Rat.cast_le (K := ℝ)).mpr side.2
    push_cast at c hN hr
    have q1 : (x1:ℝ)^2 ≤ 14^2 := by gcongr
    have q : real a^2 ≤ (x1:ℝ)^2 := by gcongr
    have e0 : (38 + 1.92*real a^2)/2^48 ≤ (38 + 192/100*(x1:ℝ)^2)/2^48 := by gcongr; norm_num
    have e1 : (38 + 192/100*(x1:ℝ)^2)/2^48 ≤ 1/2^39 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at q1 ⊢; linarith
    have e2 : 0 ≤ (38 + 192/100*(x1:ℝ)^2)/2^48 := by positivity
    obtain ⟨ol, nl⟩ := log_wide (N := N) (ε := (38 + 192/100*(x1:ℝ)^2)/2^48) os (near.trans (by gcongr)) e2 (e1.trans (by norm_num)) N26 (by
      calc (1.0009:ℝ)/2^N ≤ (1-1/2^39)*(1.001/2^N) := by rw [← mul_div_assoc]; gcongr; norm_num
        _ ≤ (1-1/2^39)*(0.6477/x1) :=
          mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ T x1p]; norm_num at hN ⊢; linarith) (by norm_num)
        _ ≤ _ := mul_le_mul (by linarith) low1 (by positivity) (by linarith)) (by
      exact le_trans (b := (1+1/2^39)*0.4) (by gcongr) (by norm_num))
    obtain ⟨E, hE⟩ : ∃ E, E = 38 + 192/100*(x1:ℝ)^2 := ⟨_, rfl⟩
    rw [← hE] at nl e1 e2 hr
    have nl : |dv (asif_log_df (ratioSum a) 0#32) + -log (erfcx (real a/√2))| ≤ ((15*((N:ℝ)+1)+114/10)/2 + 10002/10000*E)/2^48 := by
      rw [← sub_eq_add_neg, ← eA]
      refine nl.trans (add_le_add le_rfl ?_)
      rw [mul_div_assoc]
      generalize E/2^48 = r at *
      rw [div_le_iff₀ (by linarith), mul_assoc, ← sub_nonneg]
      have : 0 ≤ r*(1-r-10000/10002) := mul_nonneg e2 (by norm_num at e1 ⊢; linarith)
      linarith
    obtain ⟨A, hA⟩ : ∃ A, A = (15*((N:ℝ)+1)+114/10)/2 + 10002/10000*E := ⟨_, rfl⟩
    rw [← hA] at nl hr
    have A0 : 0 ≤ A := by rw [hA, hE]; positivity
    refine fall_core fa a22 a23 ol nl (by rw [hA, hE]; norm_num at q1 ⊢; linarith [show 0 ≤ real a^2 by positivity]) ?_
    rw [eM]
    generalize -log (erfcx (real a/√2)) = U at *
    have D0 : 0 < (x0:ℝ)^2/2 + 693/1000 + l := by positivity
    obtain ⟨M, hM⟩ : ∃ M, M = real a^2/2 + log 2 + U := ⟨_, rfl⟩
    rw [← hM]
    have DM : (x0:ℝ)^2/2 + 693/1000 + l ≤ M := by rw [hM]; norm_num at ln0 ⊢; linarith
    generalize (x0:ℝ)^2/2 + 693/1000 + l = D at *
    have k : 1001/1000*A + 1/10 ≤ (1001/1000*A + 1/10)/D*M :=
      (div_mul_cancel₀ _ D0.ne').symm.le.trans (mul_le_mul_of_nonneg_left DM (by positivity))
    have k2 := mul_le_mul_of_nonneg_right hr (D0.le.trans DM)
    rw [add_mul] at k2
    norm_num at k k2 ⊢; linarith
  · rw [decide_eq_false c, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at side
    have hN := (Rat.cast_le (K := ℝ)).mpr side.1
    have hr := (Rat.cast_le (K := ℝ)).mpr side.2
    push_cast at hN hr
    have q : real a^2 ≤ (2^23)^2 := by gcongr
    have e2 : 0 ≤ (38 + 1.92*real a^2)/2^48 := by positivity
    have e1 : (38 + 1.92*real a^2)/2^48 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; norm_num at q ⊢; linarith
    obtain ⟨ol, nl⟩ := log_wide (N := N) os near e2 e1 N26 (by
      calc (1.0009:ℝ)/2^N ≤ (1/2)*(2.01/2^N) := by rw [← mul_div_assoc]; gcongr; norm_num
        _ ≤ (1/2)*(0.6477/x1) :=
          mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ T x1p]; norm_num at hN ⊢; linarith) (by norm_num)
        _ ≤ _ := mul_le_mul (by linarith) low1 (by positivity) (by linarith)) (by
      exact le_trans (b := (1+1/2)*0.4) (by gcongr) (by norm_num))
    have nl : |dv (asif_log_df (ratioSum a) 0#32) + -log (erfcx (real a/√2))| ≤
        ((15*((N:ℝ)+1)+114/10)/2 + (76 + 3.84*real a^2))/2^48 := by
      rw [← sub_eq_add_neg, ← eA]
      refine nl.trans (add_le_add le_rfl ?_)
      rw [show (76 + 3.84*real a^2)/2^48 = 2*((38 + 1.92*real a^2)/2^48) by ring]
      generalize (38 + 1.92*real a^2)/2^48 = r at *
      rw [div_le_iff₀ (by linarith), mul_assoc, ← sub_nonneg]
      have : 0 ≤ r*(1-2*r) := mul_nonneg e2 (by linarith)
      linarith
    obtain ⟨A, hA⟩ : ∃ A, A = (15*((N:ℝ)+1)+114/10)/2 + 76 := ⟨_, rfl⟩
    rw [← add_assoc, ← hA] at nl
    rw [← hA] at hr
    have A0 : 0 ≤ A := by rw [hA]; positivity
    refine fall_core fa a22 a23 ol nl (by rw [hA]; norm_num; linarith [show 0 ≤ real a^2 by positivity]) ?_
    rw [eM]
    generalize -log (erfcx (real a/√2)) = U at *
    have D0 : 0 < (x0:ℝ)^2/2 := by positivity
    obtain ⟨M, hM⟩ : ∃ M, M = real a^2/2 + log 2 + U := ⟨_, rfl⟩
    rw [← hM]
    have PM : real a^2/2 ≤ M := by rw [hM]; linarith
    have DM : (x0:ℝ)^2/2 ≤ M := by linarith
    generalize (x0:ℝ)^2/2 = D at *
    have k : 1001/1000*A + 1/10 ≤ (1001/1000*A + 1/10)/D*M :=
      (div_mul_cancel₀ _ D0.ne').symm.le.trans (mul_le_mul_of_nonneg_left DM (by positivity))
    have k2 := mul_le_mul_of_nonneg_right hr (D0.le.trans DM)
    rw [add_mul] at k2
    norm_num at k k2 PM ⊢; linarith

/-! ### The upper tail -/

/-- Half of the product, before its power of two. -/
theorem rest_half {e : ℕ} (fa : finite a) (a0 : 2.2 ≤ real a) (a1 : real a ≤ 14.4) (he : e ≤ 7) (h : real a^2/2 ≤ 2^e*(1-1/2^24)) :
    ∃ G, G = exp (-(real a^2/2))*(2:ℝ)^(-(asif_exp_df_scaled (sqProd a)).2.toInt) ∧ 0.98 ≤ G ∧ G ≤ 2.02 ∧
      (asif_exp_df_scaled (sqProd a)).2.toInt.natAbs ≤ 512 ∧ Exp.Pair (restPair a).hi (restPair a).lo ∧
      Rel (restPair a) (erfcx (real a/√2)*G*(1/2)) (38 + 1.92*real a^2 + 25.01 + 5*2^e) ∧
      0.02 ≤ erfcx (real a/√2)*G*(1/2) ∧ erfcx (real a/√2)*G*(1/2) ≤ 1/2 := by
  obtain ⟨p, k1, near, g0, g1⟩ := half_exp fa (le_trans (by norm_num) a0) (a1.trans (by norm_num)) he h
  obtain ⟨os, ns⟩ := sum_rel fa a0 (a1.trans (by norm_num))
  have s2 := two_pos'
  have ap : 0 < real a := by linarith
  have t0 : 3/2 ≤ real a/√2 := by rw [le_div_iff₀ s2]; have := two_high; norm_num at this a0 ⊢; linarith
  obtain ⟨b0, -, b2⟩ := erfcx_between t0
  have W0 := erfcx_pos (real a/√2)
  have W1 : 0.0445 ≤ erfcx (real a/√2) := by
    refine le_trans ?_ b0
    rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ s2]
    have := two_low; norm_num at this a1 ⊢; linarith
  have sq : real a^2 ≤ 14.4^2 := by gcongr
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  refine ⟨_, rfl, g0, g1, k1, ?_⟩
  unfold restPair
  generalize exp (-(real a^2/2))*(2:ℝ)^(-(asif_exp_df_scaled (sqProd a)).2.toInt) = G at *
  generalize asif_exp_df_scaled (sqProd a) = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  have G0 : 0 < G := by linarith
  generalize erfcx (real a/√2) = W at *
  have RW : Rel (ratioSum a) W (38 + 1.92*real a^2) := ⟨os, by rwa [abs_of_pos W0]⟩
  have Rv : Rel v G (17+5*2^e) := ⟨ok_norm p, by rwa [abs_of_pos G0]⟩
  have Z1 : 0.04 ≤ W*G := by
    calc (0.04:ℝ) ≤ 0.0445*0.98 := by norm_num
      _ ≤ W*G := by gcongr
  have Z2 : W*G ≤ 0.81 := by
    calc W*G ≤ 0.4*2.02 := by gcongr
      _ ≤ _ := by norm_num
  have aZ : |W*G| = W*G := abs_of_pos (by linarith)
  have sq0 : 0 ≤ real a^2 := by positivity
  have M := RW.mul (τ := 38 + 1.92*real a^2 + 23.002 + 5*2^e) Rv (by norm_num at sq ⊢; linarith) (by norm_num at t7 ⊢; linarith) (by
      calc (38 + 1.92*real a^2)*(17+5*2^e) ≤ (38 + 1.92*14.4^2)*(17+5*2^7) := by gcongr
        _ ≤ _ := by norm_num)
    (by rw [aZ]; exact le_trans (by norm_num) Z1) (by rw [aZ]; exact Z2.trans (by norm_num)) (by norm_num; linarith)
  obtain ⟨fh, rh⟩ := half_word
  have aH : |W*G*(1/2)| = W*G*(1/2) := abs_of_pos (by positivity)
  have δ1 : 38 + 1.92*real a^2 + 23.002 + 5*(2:ℝ)^e ≤ 2^12 := by norm_num at sq t7 ⊢; linarith
  have R := M.mulf (q := 0x3f000000#32) (Q := 1/2) (ε := 0) (τ := 38 + 1.92*real a^2 + 25.01 + 5*2^e) fh (by rw [rh]; simp) (by norm_num)
    (δ1.trans (by norm_num)) (by norm_num) (by rw [aH]; norm_num at Z1 ⊢; linarith) (by rw [aH]; norm_num at Z2 ⊢; linarith) (by norm_num; linarith)
  have hiM := M.hi (δ1.trans (by norm_num))
  rw [aZ] at hiM
  have pr := (mulf_real M.ok fh (by rw [rh, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num [-abs_nonneg] at hiM Z2 ⊢; linarith [hiM.2])
    (by rw [rh, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num [-abs_nonneg] at hiM Z1 ⊢; linarith [hiM.1])).1
  generalize asif_df_mul_f (asif_df_mul (ratioSum a) v) 0x3f000000#32 = y at *
  obtain ⟨z, pz⟩ := pr
  have e1 := R.err
  rw [aH] at e1
  have pos : 0 < dv y := by
    have b := (abs_le.mp e1).1
    have : (38 + 1.92*real a^2 + 25.01 + 5*(2:ℝ)^e)/2^48 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; norm_num at δ1 ⊢; linarith
    have : (38 + 1.92*real a^2 + 25.01 + 5*(2:ℝ)^e)/2^48*(W*G*(1/2)) ≤ 1/2*(W*G*(1/2)) := by gcongr
    linarith
  exact ⟨AsIfReal.Erf.pair_word pz pos, R, by norm_num at Z1 ⊢; linarith, by norm_num at Z2 ⊢; linarith⟩

/-- The tail with its power of two. -/
theorem tail_scaled {x G : ℝ} {k : ℤ} (hG : G = exp (-(x^2/2))*(2:ℝ)^(-k)) : tailAt 1 root x = erfcx (x/√2)*G*(1/2)*2^k := by
  rw [tail_split, hG]
  have : (2:ℝ)^(-k)*2^k = 1 := by rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  linear_combination (-(1/2)*exp (-(x^2/2))*erfcx (x/√2))*this

theorem tail_seven : tailAt 1 root 7.5 ≤ 10.5/2^48 := by
  have s2 := two_pos'
  have t0 : 3/2 ≤ 7.5/√2 := by rw [le_div_iff₀ s2]; have := two_high; norm_num at this ⊢; linarith
  obtain ⟨-, b1, -⟩ := erfcx_between t0
  have W : erfcx (7.5/√2) ≤ 0.1064 := by
    refine b1.trans ?_
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]; have := two_high; norm_num at this ⊢; linarith
  have E : exp (-(7.5^2/2)) ≤ 6.2/10^13 := by
    have e1 : exp (-1:ℝ) ≤ 0.36788 := exp_neg_one_lt_d9.le.trans (by norm_num)
    have e2 : exp (-(1/8):ℝ) ≤ 8/9 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := add_one_le_exp (1/8:ℝ); norm_num at this ⊢; linarith
    have e : exp (-(7.5^2/2):ℝ) = exp (-1)^28*exp (-(1/8)) := by rw [← exp_natCast_mul, ← exp_add]; norm_num
    rw [e]
    exact le_trans (b := (0.36788:ℝ)^28*(8/9)) (by gcongr) (by norm_num)
  rw [tail_split]
  exact le_trans (b := 1/2*(6.2/10^13*0.1064)) (by gcongr; exact (erfcx_pos _).le) (by norm_num)

theorem tail_start : tailAt 1 root 2.2 ≤ 0.0143 := by
  have s2 := two_pos'
  have t1 : 1.5556 ≤ 2.2/√2 := by rw [le_div_iff₀ s2]; have := two_high; norm_num at this ⊢; linarith
  have tp : 0 < 2.2/√2 := by positivity
  have t2 : (2.2/√2)^2 = 2.42 := by rw [div_pow, two_sq]; norm_num
  have W : erfcx (2.2/√2) ≤ 0.3165 := by
    refine (erfcx_cap tp).trans ?_
    have q := factor_sharp.2
    have d : 2*(2.2/√2)^3 + 3*(2.2/√2) = 7.84*(2.2/√2) := by
      rw [show (2.2/√2)^3 = (2.2/√2)^2*(2.2/√2) by ring, t2]; ring
    rw [d, t2]
    calc 2/√π*((2.42+1)/(7.84*(2.2/√2))) ≤ 1.12838*((2.42+1)/(7.84*1.5556)) := by gcongr
      _ ≤ _ := by norm_num
  have E : exp (-(2.2^2/2)) ≤ 0.08975 := by
    have e1 : exp (-1:ℝ) ≤ 0.36788 := exp_neg_one_lt_d9.le.trans (by norm_num)
    have e2 : exp (-0.42:ℝ) ≤ 1/1.5082 := by
      rw [exp_neg, ← one_div]
      have := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.42 by norm_num)
      gcongr
      norm_num at this ⊢; linarith
    have e : exp (-(2.2^2/2):ℝ) = exp (-1)^2*exp (-0.42) := by rw [← exp_natCast_mul, ← exp_add]; norm_num
    rw [e]
    exact le_trans (b := (0.36788:ℝ)^2*(1/1.5082)) (by gcongr) (by norm_num)
  rw [tail_split]
  exact le_trans (b := 1/2*(0.08975*0.3165)) (by gcongr; exact (erfcx_pos _).le) (by norm_num)

theorem small_log {T : ℝ} (T0 : 0 < T) (T1 : T ≤ 1/102) : T ≤ -log (1-T) ∧ -log (1-T) ≤ T + 1.01*T^2 := by
  have p : 0 < 1-T := by linarith
  have a := log_le_sub_one_of_pos p
  have b := one_sub_inv_le_log_of_pos p
  refine ⟨by linarith, ?_⟩
  have c : (1-T)⁻¹ ≤ 1 + T + 1.01*T^2 := by
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith [mul_nonneg (sq_nonneg T) (show 0 ≤ 0.01-1.01*T by norm_num at T1 ⊢; linarith)]
  linarith

/-- The conditions of `gone_zone` and `loss_zone`. -/
def goneOk (x0 x1 rate : ℚ) (e : ℕ) : Bool :=
  decide (75/10 ≤ x0) && (decide (x1 ≤ 144/10) && (Nat.ble e 7 && (decide (x1^2/2*(2^24/(2^24-1)) ≤ 2^e) &&
    decide (38 + 192/100*x1^2 + 2501/100 + 5*2^e + 11 ≤ rate))))
def lossOk (x0 x1 rate : ℚ) (e : ℕ) : Bool :=
  decide (22/10 ≤ x0) && (decide (x1 ≤ 75/10) && (Nat.ble e 5 && (decide (x1^2/2*(2^24/(2^24-1)) ≤ 2^e) &&
    (decide (38 + 192/100*x1^2 + 2501/100 + 5*2^e + 102/100 ≤ 600) &&
      decide (103/100*(38 + 192/100*x1^2 + 2501/100 + 5*2^e + 102/100) + 1734/100 ≤ rate)))))

theorem square_room {x1 : ℚ} {e : ℕ} (h : x1^2/2*(2^24/(2^24-1)) ≤ 2^e) (a0 : 0 ≤ real a) (a1 : real a ≤ x1) :
    real a^2/2 ≤ 2^e*(1-1/2^24) := by
  have h := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h
  have s : real a^2 ≤ (x1:ℝ)^2 := by gcongr
  rw [show (1:ℝ)-1/2^24 = (2^24-1)/2^24 by norm_num, ← mul_div_assoc, le_div_iff₀ (by norm_num)]
  have := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2^24-1 by norm_num)
  calc real a^2/2*2^24 ≤ (x1:ℝ)^2/2*2^24 := by gcongr
    _ = (x1:ℝ)^2/2*(2^24/(2^24-1))*(2^24-1) := by norm_num; ring
    _ ≤ _ := this

theorem gone_zone {x0 x1 rate : ℚ} {e : ℕ} (ok : goneOk x0 x1 rate e = true) (fa : finite a) (h1 : (x0:ℝ) ≤ real a) (h2 : real a < x1) :
    ∃ V, Nearest V (goneOut a ^^^ 0x80000000#32) ∧ |V - sizeF false (real a)| ≤ rate/2^48*sizeF false (real a) := by
  unfold goneOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨a0, a1, he, sq, hr⟩ := ok
  have a0 := (Rat.cast_le (K := ℝ)).mpr a0
  have a1 := (Rat.cast_le (K := ℝ)).mpr a1
  have hr := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at a0 a1 hr
  have a75 : 7.5 ≤ real a := by norm_num at a0 ⊢; linarith
  have sq := square_room sq (by linarith) h2.le
  obtain ⟨G, hG, g0, g1, k1, p, R, z0, z1⟩ := rest_half (e := e) fa (le_trans (by norm_num) a75) (by norm_num at a1 ⊢; linarith) he sq
  have T := tail_scaled hG
  have T1 : tailAt 1 root (real a) ≤ 10.5/2^48 := (tail_anti a75).trans tail_seven
  have T0 := tail_pos (real a)
  unfold goneOut
  generalize (asif_exp_df_scaled (sqProd a)).2 = k at *
  generalize erfcx (real a/√2)*G*(1/2) = Z at *
  have q1 : real a^2 ≤ (x1:ℝ)^2 := by gcongr
  have err := R.err
  rw [abs_of_pos (show 0 < Z by linarith)] at err
  obtain ⟨d, hd⟩ : ∃ d, d = 38 + 192/100*(x1:ℝ)^2 + 2501/100 + 5*2^e := ⟨_, rfl⟩
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  have x144 : (x1:ℝ)^2 ≤ (144/10)^2 := by gcongr; linarith
  have d1 : d ≤ 2^11 := by rw [hd]; norm_num at t7 x144 ⊢; linarith
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have err : |dv (restPair a) - Z| ≤ d/2^48*Z := err.trans (by rw [hd]; gcongr ?_/2^48*Z; norm_num at q1 ⊢; linarith)
  have b := abs_le.mp err
  have small : d/2^48*Z ≤ 1/2^37*Z :=
    mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at d1 ⊢; linarith) (by linarith)
  have O := AsIfReal.Gelu.scaled_out (k := k) p (by norm_num at b small z0 ⊢; linarith [b.1]) (by norm_num at b small z1 ⊢; linarith [b.2]) k1
  change AsIfReal.Gelu.Out true _ (asif_mc_scale_df_pow2 (negPair (restPair a)) k) at O
  refine ⟨_, by rw [xor_and (O.sign.mpr rfl)]; exact O.near, ?_⟩
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  have nV : |dv (restPair a)*(2:ℝ)^k.toInt - tailAt 1 root (real a)| ≤ d/2^48*tailAt 1 root (real a) := by
    rw [T, ← sub_mul, abs_mul, abs_of_pos K0, ← mul_assoc]; gcongr
  simp only [sizeF, side, Bool.cond_false]
  generalize dv (restPair a)*(2:ℝ)^k.toInt = V at *
  generalize tailAt 1 root (real a) = t at *
  obtain ⟨s0, s1⟩ := small_log T0 (T1.trans (by norm_num))
  have s2 : 1.01*t^2 ≤ 10.7/2^48*t := by
    calc 1.01*t^2 = 1.01*t*t := by ring
      _ ≤ 1.01*(10.5/2^48)*t := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have d2 : d + 11 ≤ rate := by rw [hd]; linarith
  have nV := abs_le.mp nV
  have r0 : 0 ≤ (rate:ℝ) := by linarith
  calc |V - -log (1-t)| ≤ (d + 10.7)/2^48*t := by
        have e : (d + 10.7)/2^48*t = d/2^48*t + 10.7/2^48*t := by ring
        rw [e, abs_le]; constructor <;> linarith [nV.1, nV.2]
    _ ≤ rate/2^48*(-log (1-t)) := by gcongr; linarith

/-- The powers of two that the code writes down. -/
theorem power_word : ∀ n : ℕ, n < 45 → ((BitVec.ofInt 32 (-(n:ℤ)) + 127#32) <<< 23).toNat % 2^31 < 0x7f800000 ∧
    val ((BitVec.ofInt 32 (-(n:ℤ)) + 127#32) <<< 23) = 2^(149-n) := by decide +kernel

/-- A product with `2^-n` is exact unless the factor is tiny. -/
theorem mul_down {w p : W} {n : ℕ} (fw : finite w) (fp : finite p) (vp : val p = 2^(149-n)) (n45 : n < 45) (hi : |real w| ≤ 2^20) :
    finite (fmul w p) ∧ |real (fmul w p) - real w/2^n| ≤ 1/2^148 ∧ (real (fmul w p) = real w/2^n ∨ |real w| ≤ 1/2^75) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have r : |real w| = ((val w).natAbs : ℝ)/2^149 := by unfold real; rw [abs_div, abs_of_pos T, Softsign.abs_int]
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fw
  by_cases h : n ≤ s
  · have s3 : s ≤ 146 := by
      apply Nat.le_of_not_lt
      intro lt
      have : 2^23*2^147 ≤ m*2^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [r, div_le_iff₀ T] at hi
      have : ((val w).natAbs : ℝ) ≤ ((2^169 : ℕ) : ℝ) := hi.trans (by norm_num)
      have : (val w).natAbs ≤ 2^169 := by exact_mod_cast this
      omega
    obtain ⟨c, hc, cm⟩ : ∃ c : ℤ, val w = c*2^s ∧ c.natAbs = m := by
      have e' : ((m*2^s : ℕ) : ℤ) = (m:ℤ)*2^s := by push_cast; rfl
      rcases Int.natAbs_eq (val w) with h | h
      · exact ⟨m, by rw [h, e, e'], Int.natAbs_natCast m⟩
      · exact ⟨-m, by rw [h, e, e']; ring, by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
    have split : (2:ℤ)^s*2^(149-n) = 2^(s-n)*2^149 := by rw [← pow_add, ← pow_add]; congr 1; omega
    obtain ⟨f, v⟩ := mul_exact (y := c*2^(s-n)) fw fp (by rw [hc, vp, mul_assoc, split]; ring)
      (fits_of m (s-n) (by rw [Int.natAbs_mul, cm, Int.natAbs_pow]; rfl) (by omega) (by omega))
    have g : real (fmul w p) = real w/2^n := by
      change real (mul w p) = _
      unfold real
      rw [v, hc]
      push_cast
      have z : (2:ℝ)^s = 2^(s-n)*2^n := by rw [← pow_add]; congr 1; omega
      rw [z]; field_simp
    exact ⟨f, by rw [g, _root_.sub_self, abs_zero]; positivity, .inl g⟩
  · have small : (val w).natAbs ≤ 2^24*2^s := by rw [e]; exact Nat.mul_le_mul m1.le le_rfl
    have small : |real w| ≤ 2^24*2^s/2^149 := by
      rw [r]; gcongr; exact_mod_cast small
    have rp : real p = 1/2^n := by
      unfold real
      rw [vp, div_eq_div_iff T.ne' (by positivity)]
      push_cast; rw [one_mul, ← pow_add]; congr 1; omega
    have prod : |real w*real p| ≤ 1/2^126 := by
      have half : (2:ℝ)*2^s ≤ 2^n := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [rp, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/2^n), mul_one_div, div_le_iff₀ (by positivity)]
      norm_num [-abs_nonneg] at small ⊢; linarith
    obtain ⟨f, g⟩ := mul_real fw fp (prod.trans (by norm_num))
    refine ⟨f, ?_, .inr (small.trans ?_)⟩
    · rw [rp, mul_one_div] at g prod
      norm_num [-abs_nonneg] at g prod ⊢; linarith
    · have : (2:ℝ)^s ≤ 2^44 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢; linarith

/-- The scaled pair of the code. -/
theorem loss_scaled {r : DF} {k : W} {n : ℕ} {Z d : ℝ} (R : Rel r Z d) (hk : k.toInt = -(n:ℤ)) (n45 : n < 45) (z0 : 0.02 ≤ Z) (z1 : Z ≤ 1/2)
    (d1 : d ≤ 2^12) :
    Rel (DF.mk (fmul r.hi ((k + 127#32) <<< 23)) (fmul r.lo ((k + 127#32) <<< 23))) (Z*(1/2^n)) (d + 1.01) := by
  obtain ⟨fw, vw⟩ := power_word n n45
  rw [show BitVec.ofInt 32 (-(n:ℤ)) = k by rw [← hk, BitVec.ofInt_toInt]] at fw vw
  have fw : finite ((k + 127#32) <<< 23) := by unfold finite; rw [F_sign, F_inf]; exact fw
  generalize (k + 127#32) <<< 23 = w at *
  have Zp : 0 < Z := by linarith
  have h := R.hi (d1.trans (by norm_num))
  have l := R.lo (d1.trans (by norm_num))
  rw [abs_of_pos Zp] at h l
  have o := R.ok.small
  obtain ⟨f1, -, e1⟩ := mul_down R.ok.hi fw vw n45 (by norm_num [-abs_nonneg] at h z1 ⊢; linarith [h.2])
  obtain ⟨f2, e2, e3⟩ := mul_down R.ok.lo fw vw n45 (by norm_num [-abs_nonneg] at l z1 ⊢; linarith)
  have e1 : real (fmul r.hi w) = real r.hi/2^n := e1.resolve_right fun c => by norm_num [-abs_nonneg] at c h z0; linarith [h.1]
  have N0 : (0:ℝ) < 2^n := by positivity
  have N1 : (2:ℝ)^n ≤ 2^44 := pow_le_pow_right₀ (by norm_num) (by omega)
  have Q : (1:ℝ)/2^44 ≤ 1/2^n := by gcongr
  constructor
  · refine ⟨f1, f2, ?_⟩
    change |real (fmul r.lo w)| ≤ 1/2^24 * |real (fmul r.hi w)|
    rw [e1, abs_div, abs_of_pos N0]
    rcases e3 with e3 | c
    · rw [e3, abs_div, abs_of_pos N0, ← mul_div_assoc]; gcongr
    · have a1 : |real r.lo/2^n| ≤ 1/2^75 := by
        rw [abs_div, abs_of_pos N0]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans c
      have a2 : 0.019*(1/2^44) ≤ |real r.hi| /2^n := by
        rw [div_eq_mul_one_div |real r.hi|]
        exact mul_le_mul (by norm_num [-abs_nonneg] at h z0 ⊢; linarith [h.1]) Q (by positivity) (abs_nonneg _)
      have := abs_near e2
      norm_num [-abs_nonneg] at this a1 a2 ⊢; linarith
  · change |real (fmul r.hi w) + real (fmul r.lo w) - Z*(1/2^n)| ≤ _
    have t := abs_add_le (real (fmul r.lo w) - real r.lo/2^n) ((dv r - Z)*(1/2^n))
    rw [show real (fmul r.lo w) - real r.lo/2^n + (dv r - Z)*(1/2^n) = real (fmul r.hi w) + real (fmul r.lo w) - Z*(1/2^n) by
      rw [e1]; unfold dv; ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/2^n)] at t
    have e := R.err
    rw [abs_of_pos Zp] at e
    have P : |Z*(1/2^n)| = Z*(1/2^n) := abs_of_pos (by positivity)
    have q : 0.02*(1/2^44) ≤ Z*(1/2^n) := by gcongr
    have s : |dv r - Z| *(1/2^n) ≤ d/2^48*Z*(1/2^n) := by gcongr
    rw [P]
    have x : d/2^48*Z*(1/2^n) = d/2^48*(Z*(1/2^n)) := by ring
    have y : (d + 1.01)/2^48*(Z*(1/2^n)) = d/2^48*(Z*(1/2^n)) + 1.01/2^48*(Z*(1/2^n)) := by ring
    rw [x] at s; rw [y]
    norm_num [-abs_nonneg] at *; linarith

theorem loss_zone {x0 x1 rate : ℚ} {e : ℕ} (ok : lossOk x0 x1 rate e = true) (fa : finite a) (h1 : (x0:ℝ) ≤ real a) (h2 : real a < x1) :
    ∃ V, Nearest V (word (lossLog a) ^^^ 0x80000000#32) ∧ |V - sizeF false (real a)| ≤ rate/2^48*sizeF false (real a) := by
  unfold lossOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨a0, a1, he, sq, hd, hr⟩ := ok
  have a0 := (Rat.cast_le (K := ℝ)).mpr a0
  have a1 := (Rat.cast_le (K := ℝ)).mpr a1
  have hd := (Rat.cast_le (K := ℝ)).mpr hd
  have hr := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at a0 a1 hd hr
  have a22 : 2.2 ≤ real a := by norm_num at a0 ⊢; linarith
  have a75 : real a ≤ 7.5 := by norm_num at a1 ⊢; linarith
  have ap : 0 < real a := by linarith
  have sq := square_room sq ap.le h2.le
  obtain ⟨G, hG, g0, g1, k1, -, R, z0, z1⟩ := rest_half (e := e) fa a22 (a75.trans (by norm_num)) (by omega) sq
  have T := tail_scaled hG
  have T1 : tailAt 1 root (real a) ≤ 0.0143 := (tail_anti a22).trans tail_start
  have T0 := tail_pos (real a)
  have q1 : real a^2 ≤ (x1:ℝ)^2 := by gcongr
  have q2 : real a^2 ≤ 7.5^2 := by gcongr
  have R := R.mono (ε := 38 + 192/100*(x1:ℝ)^2 + 2501/100 + 5*2^e) (by norm_num at q1 ⊢; linarith)
  -- The exponent.
  have X1 : exp (-(real a^2/2)) ≤ 1 := exp_le_one_iff.mpr (by linarith [show 0 ≤ real a^2 by positivity])
  have X0 : (1:ℝ)/2^42 ≤ exp (-(real a^2/2)) := by
    have h : (0.36787944 : ℝ) ≤ exp (-1) := le_trans (by norm_num) exp_neg_one_gt_d9.le
    have e : exp (-29:ℝ) = (exp (-1))^29 := by rw [← exp_natCast_mul]; norm_num
    refine le_trans ?_ (exp_le_exp.mpr (show (-29:ℝ) ≤ _ by norm_num at q2 ⊢; linarith))
    rw [e]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 29)
  unfold lossLog lossPair
  generalize exp (-(real a^2/2)) = X at *
  generalize (asif_exp_df_scaled (sqProd a)).2 = k at *
  obtain ⟨n, hn, kn⟩ : ∃ n < 45, k.toInt = -((n:ℕ):ℤ) := by
    have up : k.toInt ≤ 0 := by
      by_contra c
      have p : (2:ℝ)^(-k.toInt) ≤ 2^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have : X*(2:ℝ)^(-k.toInt) ≤ 1*2^(-1:ℤ) := by gcongr
      rw [← hG] at this; norm_num at g0 this; linarith
    have low : -44 ≤ k.toInt := by
      by_contra c
      have p : (2:ℝ)^(45:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have : (1:ℝ)/2^42*2^(45:ℤ) ≤ X*(2:ℝ)^(-k.toInt) := by gcongr
      rw [← hG] at this; norm_num at g1 this; linarith
    exact ⟨(-k.toInt).toNat, by omega, by omega⟩
  have t5 : (2:ℝ)^e ≤ 2^5 := pow_le_pow_right₀ (by norm_num) he
  have S := loss_scaled R kn hn z0 z1 (by norm_num at hd ⊢; linarith)
  rw [show erfcx (real a/√2)*G*(1/2)*(1/2^n) = tailAt 1 root (real a) by rw [T, kn, zpow_neg, zpow_natCast]; ring] at S
  generalize DF.mk (fmul (restPair a).hi ((k + 127#32) <<< 23)) (fmul (restPair a).lo ((k + 127#32) <<< 23)) = y at *
  have T55 : 1/2^55 ≤ tailAt 1 root (real a) := by
    rw [T, kn, zpow_neg, zpow_natCast]
    have : (1:ℝ)/2^44 ≤ (2^n)⁻¹ := by
      rw [← one_div]
      gcongr
      · norm_num
      · omega
    calc (1:ℝ)/2^55 ≤ 0.02*(1/2^44) := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨d, hd'⟩ : ∃ d, d = 38 + 192/100*(x1:ℝ)^2 + 2501/100 + 5*2^e := ⟨_, rfl⟩
  rw [← hd'] at S hd hr
  have d0 : 0 ≤ d := by rw [hd']; positivity
  have N := S.neg
  change Rel (negPair y) (-tailAt 1 root (real a)) _ at N
  have aT : |-tailAt 1 root (real a)| = tailAt 1 root (real a) := by rw [abs_neg, abs_of_pos T0]
  have H := (N.hi (by norm_num at hd ⊢; linarith)).2
  rw [aT] at H
  have L := AsIfReal.Logerfc.log1p_small N (by rw [aT]; exact T55) (by linarith) (by norm_num at hd ⊢; linarith) (by norm_num at H T1 ⊢; linarith)
  have pos := size_pos false ap.le
  have sg : signedBy false (sizeF false (real a)) = log (1 + -tailAt 1 root (real a)) := by
    rw [size_signed]; simp only [side, Bool.cond_false]; rw [sub_eq_add_neg]
  rw [← sg] at L
  have r1 : 1.03*(d + 1.01) + slopeGap + 6.4 ≤ 2^20 := by unfold slopeGap; norm_num at hd ⊢; linarith
  obtain ⟨V, NV, near⟩ := word_near L pos r1
  refine ⟨V, NV, near.trans ?_⟩
  gcongr
  unfold slopeGap; norm_num at hr ⊢; linarith

end High

/-! ### Large arguments -/

section Tops
variable {a x : W}

/-- A midpoint above half of the square of a word from `2^23` on: twice the distance is a multiple of the grid of the square. -/
theorem mid_over {M e i : ℕ} (m1 : 2^23 ≤ M) (hi : i < 0x7f800000) (h : ((M:ℝ)*2^e)^2/2 < cut i) :
    ∃ K : ℤ, 2*cut i = ((M:ℝ)*2^e)^2 + 4^e*K ∧ (e = 0 → K ≠ 34 ∧ K ≠ 35) ∧ (e = 1 → K ≠ 9) := by
  have big : (2:ℝ)^45*4^e ≤ ((M:ℝ)*2^e)^2/2 := by
    have : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
    rw [le_div_iff₀ (by norm_num), mul_pow, ← pow_mul, mul_comm e 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    calc (2:ℝ)^45*4^e*2 = (2^23)^2*4^e := by norm_num; ring
      _ ≤ _ := by gcongr
  have i23 : 2^23 ≤ i := by
    by_contra c
    have m : mid i ≤ mid (2^23) := mid_mono (by omega)
    rw [show mid (2^23) = 2^24+1 by decide +kernel] at m
    have m : (mid i : ℝ) ≤ 2^24+1 := by exact_mod_cast m
    have p : (1:ℝ) ≤ 4^e := one_le_pow₀ (by norm_num)
    have : cut i ≤ 1 := by unfold cut; rw [div_le_one (by positivity)]; exact m.trans (by norm_num)
    have : (2:ℝ)^45*1 ≤ 2^45*4^e := by gcongr
    norm_num at this; linarith
  -- The midpoint is an odd multiple of a power of two.
  obtain ⟨m, f, m24, f0, mi⟩ : ∃ m f, m < 2^23 ∧ f < 254 ∧ mid i = (2*(2^23+m)+1)*2^f := by
    refine ⟨i % 2^23, i/2^23 - 1, by omega, by omega, ?_⟩
    unfold mid
    rw [value_fields (by omega)]
    by_cases l : i % 2^23 = 2^23 - 1
    · rw [value_fields (by omega), show (i+1)/2^23 - 1 = i/2^23 - 1 + 1 by omega, show (i+1) % 2^23 = 0 by omega, l, pow_succ]
      ring
    · rw [value_fields (by omega), show (i+1)/2^23 - 1 = i/2^23 - 1 by omega, show (i+1) % 2^23 = i % 2^23 + 1 by omega]
      ring
  have f1 : 171 + 2*e ≤ f := by
    by_contra c
    have h1 := big.trans h.le
    unfold cut at h1
    rw [mi, le_div_iff₀ (by positivity)] at h1
    push_cast at h1
    have m' : (m:ℝ) + 1 ≤ 2^23 := by exact_mod_cast m24
    have p : (2:ℝ)^f ≤ 2^(170+2*e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have q : (2*(2^23+(m:ℝ))+1)*2^f < 2^25*2^(170+2*e) := by
      have : (2*(2^23+(m:ℝ))+1) < 2^25 := by norm_num at m' ⊢; linarith
      exact lt_of_lt_of_le (b := 2^25*(2:ℝ)^f) (by gcongr) (by gcongr)
    rw [show (2:ℝ)^25*2^(170+2*e) = 2^45*4^e*2^150 by rw [pow_add, pow_mul]; norm_num; ring] at q
    linarith
  obtain ⟨t, ht⟩ : ∃ t, f = 171 + 2*e + t := ⟨f - (171+2*e), by omega⟩
  have sq : M*M % 8 = 0 ∨ M*M % 8 = 1 ∨ M*M % 8 = 4 := by
    rw [Nat.mul_mod]
    have := Nat.mod_lt M (show 0 < 8 by decide)
    generalize M % 8 = r at *
    interval_cases r <;> decide
  have z : (2*(2^23+m)+1)*2^t*2^22 % 8 = 0 := by
    rw [show (2*(2^23+m)+1)*2^t*2^22 = 8*((2*(2^23+m)+1)*2^t*2^19) by ring]; exact Nat.mul_mod_right 8 _
  refine ⟨((2*(2^23+m)+1)*2^t*2^22 : ℕ) - ((M*M : ℕ) : ℤ), ?_, fun _ => ⟨fun k => ?_, fun k => ?_⟩, fun _ k => ?_⟩
  · unfold cut
    rw [mi, ht, mul_div_assoc', div_eq_iff (by positivity)]
    push_cast
    have p1 : (2:ℝ)^(171+2*e+t) = 2^171*4^e*2^t := by rw [pow_add, pow_add, pow_mul]; norm_num
    have p2 : ((2:ℝ)^e)^2 = 4^e := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, p1, p2]
    ring
  all_goals generalize (2*(2^23+m)+1)*2^t*2^22 = A at *; generalize M*M = B at *; omega

/-- No midpoint lies between half of the square plus `r` and plus `s`. -/
theorem no_mid_half {M e i : ℕ} (m1 : 2^23 ≤ M) (hi : i < 0x7f800000) {r s : ℝ} (r0 : 33/2 < r) (r1 : r < 18+3/4*e) (s0 : 33/2 < s) (s1 : s < 18+3/4*e) :
    (cut i < ((M:ℝ)*2^e)^2/2 + r ∧ cut i < ((M:ℝ)*2^e)^2/2 + s) ∨ (((M:ℝ)*2^e)^2/2 + r < cut i ∧ ((M:ℝ)*2^e)^2/2 + s < cut i) := by
  by_cases lo : cut i ≤ ((M:ℝ)*2^e)^2/2 + 33/2
  · left; constructor <;> linarith
  by_cases up : ((M:ℝ)*2^e)^2/2 + (18+3/4*e) ≤ cut i
  · right; constructor <;> linarith
  exfalso
  have lo := not_le.mp lo
  have up := not_le.mp up
  obtain ⟨K, eq, ne⟩ := mid_over (e := e) m1 hi (by linarith)
  have lo : (33:ℝ) < 4^e*K := by linarith
  have up : 2*((4:ℝ)^e*K) < 72 + 3*e := by linarith
  have lo : (33:ℤ) < 4^e*K := by exact_mod_cast lo
  have up : 2*((4:ℤ)^e*K) < 72 + 3*e := by exact_mod_cast up
  have K0 : 1 ≤ K := by
    by_contra c
    have : (4:ℤ)^e*K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    omega
  rcases e with _ | _ | _ | e
  · have := ne.1 rfl; norm_num at lo up; omega
  · have := ne.2 rfl; norm_num at lo up; omega
  · norm_num at lo up; omega
  · have g : 2*(4:ℤ)^(e+3) ≥ 81 + 3*e := by
      have : e + 1 ≤ 4^e := Nat.lt_pow_self (by norm_num)
      have : (e:ℤ) + 1 ≤ 4^e := by exact_mod_cast this
      rw [pow_add]; norm_num; linarith
    have : (4:ℤ)^(e+3)*1 ≤ 4^(e+3)*K := by gcongr
    push_cast at up
    linarith

/-- The logarithm without half of the square, for a word from `2^23` on. -/
theorem rest_between {M e : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) :
    33/2 < log 2 + -log (erfcx ((M:ℝ)*2^e/√2)) ∧ log 2 + -log (erfcx ((M:ℝ)*2^e/√2)) < 18 + 3/4*e := by
  have M1 : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have M2 : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have p : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have s2 := two_pos'
  obtain ⟨x, hx⟩ : ∃ x, x = (M:ℝ)*2^e := ⟨_, rfl⟩
  have x1 : (2:ℝ)^23 ≤ x := by rw [hx]; nlinarith
  have x2 : x ≤ 2^(24+e) := by rw [hx, pow_add]; gcongr
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x1
  rw [← hx]
  have t0 : 3/2 ≤ x/√2 := by rw [le_div_iff₀ s2]; have := two_high; norm_num at this x1 ⊢; linarith
  obtain ⟨b0, b1, -⟩ := erfcx_between t0
  have l0 := log_two_gt_d9
  have l1 := log_two_lt_d9
  have E := erfcx_pos (x/√2)
  have tp : 0 < x/√2 := by positivity
  have lt : log (x/√2) = log x - log 2/2 := by rw [log_div xp.ne' s2.ne', log_sqrt (by norm_num)]
  constructor
  · have h := log_le_log E b1
    rw [log_div (by norm_num) tp.ne', lt] at h
    have a := log_le_log (by positivity) x1
    rw [log_pow] at a
    have b := log_floor (u := 0.56419) (q := 0.5) (by norm_num) (by norm_num) (by norm_num)
    push_cast at a; norm_num at a b h l0 l1 ⊢; linarith
  · have h := log_le_log (by positivity) b0
    rw [log_div (by norm_num) tp.ne', lt] at h
    have a := log_le_log xp x2
    rw [log_pow] at a
    have b : -1 ≤ log 0.458 := by
      have : exp (-1) ≤ 0.458 := exp_neg_one_lt_d9.le.trans (by norm_num)
      have := log_le_log (exp_pos _) this
      rwa [log_exp] at this
    have c : (e:ℝ)*log 2 ≤ e*(3/4) := by gcongr; linarith
    push_cast at a; norm_num at a b h l0 l1 ⊢; linarith

theorem log_side (neg : Bool) (x : ℝ) : log (normcdf (cond neg (-x) x)) = -sizeF neg x := by
  rw [normcdf_side, sizeF, neg_neg]

/-- **From `-2^23` down** the C function rounds `-x^2/2 - 17`. -/
theorem big_rounds (s : 2^31 ≤ x.toNat) (lo : 0x4b000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    Rounds (log (normcdf (real x))) (fmaf (fmul (fneg 0x3f000000#32) x) x (fneg 0x41880000#32)) := by
  have lt := x.isLt
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; exact hi
  have vx := val_signed x
  rw [ite_eq_left s] at vx
  obtain ⟨M, e, m1, m2, r, va⟩ : ∃ M e : ℕ, 2^23 ≤ M ∧ M < 2^24 ∧ real x = -((M:ℝ)*2^e) ∧ 2^24 ≤ value F.n (x.toNat % 2^31) := by
    refine ⟨2^23 + x.toNat % 2^31 % 2^23, x.toNat % 2^31/2^23 - 150, by omega, by omega, ?_, ?_⟩
    · unfold real
      rw [vx, value_fields (by omega), show x.toNat % 2^31/2^23 - 1 = (x.toNat % 2^31/2^23 - 150) + 149 by omega, pow_add]
      generalize x.toNat % 2^31/2^23 - 150 = e
      generalize x.toNat % 2^31 % 2^23 = m
      push_cast; field_simp; norm_num
    · rw [value_fields (by omega)]
      calc 2^24 = 2^23*2^1 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨fb, eb⟩ := AsIfReal.Normcdf.half_exact true fx (AsIfReal.Normcdf.even_big fx (by rw [vx, Int.natAbs_neg, Int.natAbs_natCast]; exact va))
  simp only [Bool.cond_true, AsIfReal.Normcdf.half] at fb eb
  have twice : 2*val (fmul (fneg 0x3f000000#32) x) = -val x := by
    unfold real at eb
    have : 2*(val (fmul (fneg 0x3f000000#32) x) : ℝ) = -(val x : ℝ) := by
      field_simp at eb; linarith
    exact_mod_cast this
  generalize fmul (fneg 0x3f000000#32) x = b at *
  have v17 : val (fneg 0x41880000#32) = -(17*2^149) := by decide +kernel
  have sc : (EFT.Product.scale F : ℤ) = 2^149 := by decide +kernel
  have N : val b*val x + val (fneg 0x41880000#32)*(EFT.Product.scale F : ℤ) = -(2*val b*val b + 17*2^149*2^149) := by
    rw [v17, sc, show val x = -(2*val b) by omega]; ring
  have pos : 0 < 2*val b*val b + 17*2^149*2^149 := by
    have : 0 ≤ val b*val b := mul_self_nonneg _
    have : 2*val b*val b = 2*(val b*val b) := by ring
    omega
  have code := fused_code fb fx (show finite (fneg 0x41880000#32) by unfold finite; decide +kernel) (by rw [N]; exact neg_neg_of_pos pos)
  rw [N, Int.natAbs_neg] at code
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (2*val b*val b + 17*2^149*2^149).natAbs := ⟨_, rfl⟩
  have hn' : ((n:ℕ):ℤ) = 2*val b*val b + 17*2^149*2^149 := by rw [hn]; exact Int.natAbs_of_nonneg pos.le
  rw [← hn] at code
  have bound := (round_correct F (Nat.pow_pos (by decide)) (d := EFT.Product.scale F) n).1
  rw [F_inf] at bound
  have near := AsIfReal.Logerfc.nearest_quotient (d := EFT.Product.scale F) (Nat.pow_pos (by decide)) n
    (w := fmaf b x (fneg 0x41880000#32) &&& 0x7fffffff#32) (by rw [mag_eq, code]; omega)
  have sq : ((n:ℕ):ℝ)/((EFT.Product.scale F : ℕ) : ℝ)/2^149 = ((M:ℝ)*2^e)^2/2 + 17 := by
    have a1 : ((n:ℕ):ℝ) = 2*(val b:ℝ)*val b + 17*2^149*2^149 := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hn'
    have a2 : ((EFT.Product.scale F : ℕ) : ℝ) = 2^149 := by exact_mod_cast congrArg (Int.cast (R := ℝ)) sc
    have a3 : (val b:ℝ) = (M:ℝ)*2^e/2*2^149 := by
      rw [r] at eb; unfold real at eb
      rw [div_eq_iff (by positivity)] at eb
      rw [eb]; ring
    rw [a1, a2, a3]; field_simp
  rw [sq] at near
  obtain ⟨r0, r1⟩ := rest_between (e := e) m1 m2
  have v : -log (normcdf (real x)) = ((M:ℝ)*2^e)^2/2 + (log 2 + -log (erfcx ((M:ℝ)*2^e/√2))) := by
    have k := log_side true ((M:ℝ)*2^e)
    rw [Bool.cond_true] at k
    rw [r, k, neg_neg, size_split]; ring
  have p : (0:ℝ) ≤ e := Nat.cast_nonneg e
  refine .inr ⟨?_, by rw [code]; omega, ?_⟩
  · have : 0 < -log (normcdf (real x)) := by rw [v]; positivity
    linarith
  · rw [v]
    exact nearest_beside near fun i hi => no_mid_half m1 hi (by norm_num) (by linarith) r0 r1

/-- **From 14.3 on** the result is `-0`. -/
theorem gone_rounds {t : ℝ} (h : 14.3 ≤ t) : Rounds (log (normcdf t)) 0x80000000#32 := by
  have s2 := two_pos'
  have t0 : 3/2 ≤ 14.3/√2 := by rw [le_div_iff₀ s2]; have := two_high; norm_num at this ⊢; linarith
  obtain ⟨-, b1, -⟩ := erfcx_between t0
  have W : erfcx (14.3/√2) ≤ 0.0559 := by
    refine b1.trans ?_
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]; have := two_high; norm_num at this ⊢; linarith
  have E : exp (-(14.3^2/2)) ≤ 1/2^146 := by
    have e1 : exp (-1:ℝ) ≤ 0.36788 := exp_neg_one_lt_d9.le.trans (by norm_num)
    have e : exp (-102:ℝ) = exp (-1)^102 := by rw [← exp_natCast_mul]; norm_num
    calc exp (-(14.3^2/2):ℝ) ≤ exp (-102) := exp_le_exp.mpr (by norm_num)
      _ ≤ (0.36788:ℝ)^102 := by rw [e]; gcongr
      _ ≤ _ := by norm_num
  have T1 : tailAt 1 root t ≤ 1/2^151 := by
    refine (tail_anti h).trans ?_
    rw [tail_split]
    exact le_trans (b := 1/2*(1/2^146*0.0559)) (by gcongr; exact (erfcx_pos _).le) (by norm_num)
  have T0 := tail_pos t
  have k := log_side false t
  rw [Bool.cond_false] at k
  have m0 := size_pos false (x := t) (by linarith)
  rw [k]
  refine .inr ⟨neg_neg_of_pos m0, by decide, ?_⟩
  rw [neg_neg, show 0x80000000#32 &&& 0x7fffffff#32 = 0#32 by decide]
  refine AsIfReal.Erf.nearest_nil ?_
  simp only [sizeF, side, Bool.cond_false]
  generalize tailAt 1 root t = T at *
  obtain ⟨-, s1⟩ := small_log T0 (T1.trans (by norm_num))
  have : T^2 ≤ 1/2^10*T := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (T1.trans (by norm_num)) T0.le
  norm_num at T1 s1 this ⊢; linarith

end Tops

/-! ### Small arguments: the result is the word next to `ln 2` -/

section Tiny
open AsIf.Erf (headSum headT reach horner)
open AsIfReal.Logerfc (erf_upper one_pair)
variable {a : W}

theorem tiny_reach : (reach (1/2^30) (97/16) headT).1 = true ∧ (reach (1/2^30) (97/16) headT).2.1 ≤ 113/100 := by decide +kernel

theorem head_tiny {h : W} (fh : finite h) (h1 : |real h| ≤ 0.7073/2^25) :
    finite (headSum h).hi ∧ finite (headSum h).lo ∧ |real (headSum h).hi| ≤ 0.8/2^25 ∧ |real (headSum h).lo| ≤ 1/2^48 := by
  have sq : |real h*real h| ≤ 1/2^50 := by
    rw [abs_mul]
    calc |real h| * |real h| ≤ (0.7073/2^25)*(0.7073/2^25) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨f1, f2, s, p1, p2⟩ := prod_real fh fh (sq.trans (by norm_num))
  have n := abs_near p1
  have q : Fit (1/2^30) (asif_df_2prod h h) :=
    ⟨f1, f2, by norm_num [-abs_nonneg, -abs_mul] at *; linarith, by norm_num [-abs_nonneg, -abs_mul] at *; linarith⟩
  have qs : |dv (asif_df_2prod h h)| ≤ 1/2^30*(1+1/2^20) := by
    have := abs_near s
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  unfold headSum
  generalize asif_df_2prod h h = w at *
  obtain ⟨r1, r2⟩ := tiny_reach
  have H := horner_near (f := fun p => asif_df_mul p w) (x := dv w) (Q := 1/2^30) (m := 97/16) (l := headT)
    (by push_cast; exact qs) (fun {r A} F l u => by
      push_cast at l u ⊢
      obtain ⟨G, e⟩ := mul_fit F q l u
      refine ⟨G, e.trans (le_of_eq ?_)⟩
      norm_num) (by decide) r1
  have r2 := (Rat.cast_le (K := ℝ)).mpr r2
  push_cast at r2
  have R : Fit 1.13 (horner (fun p => asif_df_mul p w) headT) := by
    have r2 : ((reach (1/2^30) (97/16) headT).2.1 : ℝ) ≤ 1.13 := r2.trans (by norm_num)
    exact ⟨H.1.hi, H.1.lo, H.1.big.trans r2, H.1.small.trans (by gcongr)⟩
  obtain ⟨G, -⟩ := mulf_fit R fh h1 (by norm_num) (by norm_num)
  exact ⟨G.hi, G.lo, G.big.trans (by norm_num), G.small.trans (by norm_num)⟩

theorem root_fit : Fit 0.70711 (DF.mk 0x3f3504f3#32 0x324fe77a#32) := by
  refine ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_, ?_⟩
  · have v : real 0x3f3504f3#32 = 11863283/2^24 := by
      unfold real; rw [show val 0x3f3504f3#32 = 11863283*2^125 by decide +kernel]; push_cast; norm_num
    rw [v, abs_of_pos (by norm_num)]; norm_num
  · have v : real 0x324fe77a#32 = 6812605/2^49 := by
      unfold real; rw [show val 0x324fe77a#32 = 6812605*2^100 by decide +kernel]; push_cast; norm_num
    rw [v, abs_of_pos (by norm_num)]; norm_num

/-- The rounded exponential of a small pair. -/
theorem exp_word {q : DF} (o : Ok q) (h : |dv q| ≤ 1/2^20) :
    finite (asif_mc_scale_df_pow2 (asif_exp_df_scaled q).1 (asif_exp_df_scaled q).2) ∧
    |real (asif_mc_scale_df_pow2 (asif_exp_df_scaled q).1 (asif_exp_df_scaled q).2)| ≤ 1.01 := by
  have core := exp_parts (valid_of (e := 0) o (by norm_num) (h.trans (by norm_num))) rfl
  obtain ⟨p, k1, near, g0, g1⟩ := core
  have b := abs_le.mp h
  have X1 : exp (dv q) ≤ 1.001 := by
    refine (exp_le_exp.mpr b.2).trans ?_
    have := abs_le.mp (abs_exp_sub_one_sub_id_le (x := 1/2^20) (by rw [abs_of_pos (by norm_num)]; norm_num))
    norm_num at this ⊢; linarith [this.2]
  have X2 : 0.99 ≤ exp (dv q) := by have := add_one_le_exp (dv q); norm_num at b ⊢; linarith [b.1]
  generalize exp (dv q) = X at *
  generalize asif_exp_df_scaled q = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  have n := abs_le.mp near
  have e40 : (17+5*(2:ℝ)^0)/2^48*(X*(2:ℝ)^(-k.toInt)) ≤ 1/2^40*2.02 := mul_le_mul (by norm_num) g1 (by positivity) (by norm_num)
  have v1 : 1/2 ≤ dv v := by norm_num at n g0 e40 ⊢; linarith [n.1]
  have v2 : dv v ≤ 4 := by norm_num at n g1 e40 ⊢; linarith [n.2]
  have N := AsIfReal.Erf.scaled_nearest (k := k) p (le_trans (by norm_num) v1) v2 (by omega) (by omega)
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  have near : |dv v*(2:ℝ)^k.toInt - X| ≤ 22/2^48*X := by
    have e : dv v*(2:ℝ)^k.toInt - X = (dv v - X*(2:ℝ)^(-k.toInt))*2^k.toInt := by
      rw [sub_mul, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
    rw [e, abs_mul, abs_of_pos K0]
    calc _ ≤ (17+5*2^0)/2^48*(X*(2:ℝ)^(-k.toInt))*2^k.toInt := mul_le_mul_of_nonneg_right near K0.le
      _ = 22/2^48*(X*((2:ℝ)^(-k.toInt)*2^k.toInt)) := by norm_num; ring
      _ = _ := by rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  generalize dv v*(2:ℝ)^k.toInt = D at *
  have nb := abs_le.mp near
  obtain ⟨fy, ey⟩ := nearest_error N (by norm_num at X2 nb ⊢; linarith [nb.1]) (by norm_num at X1 nb ⊢; linarith [nb.2])
  refine ⟨fy, ?_⟩
  have t := abs_near ey
  rw [abs_of_pos (a := D) (by norm_num at X2 nb ⊢; linarith [nb.1])] at t
  norm_num [-abs_nonneg] at t X1 nb ⊢; linarith [nb.2]

/-- The value of `erf` that the code uses for a small argument is small. -/
theorem erf_tiny (fa : finite a) (h : |real a| ≤ 1/2^25) :
    finite (erfSum a).hi ∧ finite (erfSum a).lo ∧ |real (erfSum a).hi| ≤ 0.8001/2^25 ∧ |real (erfSum a).lo| ≤ 1/2^45 := by
  obtain ⟨G, -⟩ := mulf_fit (Q := 1/2^25) root_fit fa h (by norm_num) (by norm_num)
  change Fit _ (arg a) at G
  have g1 : |real (arg a).hi| ≤ 0.7073/2^25 := G.big.trans (by norm_num)
  have g2 : |real (arg a).lo| ≤ 1/2^48 := G.small.trans (by norm_num)
  have flo := G.lo
  obtain ⟨h1, h2, h3, h4⟩ := head_tiny G.hi g1
  have branch : erfPair (arg a).hi = headSum (arg a).hi := by
    have t : flt (arg a).hi 0x3f000000#32 = true := by
      rw [AsIf.Exp.flt_iff G.hi (by unfold finite; decide +kernel), show val 0x3f000000#32 = 2^148 by decide +kernel]
      have b := (abs_le.mp g1).2
      unfold real at b
      rw [div_le_iff₀ (by positivity)] at b
      have : (val (arg a).hi : ℝ) < ((2^148 : ℤ) : ℝ) := by push_cast; exact lt_of_le_of_lt b (by norm_num)
      exact_mod_cast this
    unfold erfPair; rw [t, Bool.cond_true]
  -- The factor of the correction.
  have b1 : |real (fneg 0x3f000000#32)*real a| ≤ 1/2^20 := by
    rw [real_neg, half_word.2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num [-abs_nonneg] at h ⊢; linarith
  obtain ⟨fb, eb⟩ := mul_real (show finite (fneg 0x3f000000#32) from finite_neg half_word.1) fa (b1.trans (by norm_num))
  have b2 : |real (fmul (fneg 0x3f000000#32) a)| ≤ 1/2^19 := by
    have := abs_near eb; norm_num [-abs_nonneg, -abs_mul] at this b1 ⊢; linarith
  have b3 : |real (fmul (fneg 0x3f000000#32) a)*real a| ≤ 1/2^40 := by
    rw [abs_mul]
    exact le_trans (b := (1/2^19)*(1/2^25 : ℝ)) (by gcongr) (by norm_num)
  obtain ⟨p1, p2, p3, -, -⟩ := prod_real fb fa (b3.trans (by norm_num))
  have sm := product_small fb fa p1
  have oq : Ok (sqProd a) := ⟨p1, p2, by unfold real; exact natAbs_real sm⟩
  obtain ⟨fE, bE⟩ := exp_word oq (by
    have := abs_near p3
    change |dv (sqProd a)| ≤ _ at this
    norm_num [-abs_nonneg, -abs_mul] at this b3 ⊢; linarith)
  unfold erfSum
  rw [branch]
  unfold corr
  generalize asif_mc_scale_df_pow2 (asif_exp_df_scaled (sqProd a)).1 (asif_exp_df_scaled (sqProd a)).2 = E at *
  generalize headSum (arg a).hi = r at *
  generalize (arg a).lo = l at *
  obtain ⟨fc, ec⟩ := slope_word
  have cb : |real 0x3f906eba#32| ≤ 1.2 := by
    have := abs_near ec; rw [abs_of_pos factor_pos] at this
    have := factor_le; norm_num [-abs_nonneg] at *; linarith
  have t1 : |real 0x3f906eba#32*real E| ≤ 1.3 := by
    rw [abs_mul]; exact le_trans (b := (1.2:ℝ)*1.01) (by gcongr) (by norm_num)
  obtain ⟨ft, et⟩ := mul_real fc fE (t1.trans (by norm_num))
  generalize fmul 0x3f906eba#32 E = t at *
  have tb : |real t| ≤ 1.4 := by have := abs_near et; norm_num [-abs_nonneg, -abs_mul] at this t1 ⊢; linarith
  have t2 : |real t*real l| ≤ 1.4/2^48 := by
    rw [abs_mul]; exact le_trans (b := (1.4:ℝ)*(1/2^48)) (by gcongr) (le_of_eq (by ring))
  obtain ⟨fs, es⟩ := mul_real ft flo (t2.trans (by norm_num))
  generalize fmul t l = s at *
  have sb : |real s| ≤ 1/2^47 := by have := abs_near es; norm_num [-abs_nonneg, -abs_mul] at this t2 ⊢; linarith
  -- The sum.
  obtain ⟨os, ds⟩ := two_real h1 fs (by norm_num [-abs_nonneg] at h3 sb ⊢; linarith)
  change finite (asif_df_fast2sum (asif_df_2sum r.hi s).hi (fadd (asif_df_2sum r.hi s).lo r.lo)).hi ∧
    finite (asif_df_fast2sum (asif_df_2sum r.hi s).hi (fadd (asif_df_2sum r.hi s).lo r.lo)).lo ∧
    |real (asif_df_fast2sum (asif_df_2sum r.hi s).hi (fadd (asif_df_2sum r.hi s).lo r.lo)).hi| ≤ _ ∧
    |real (asif_df_fast2sum (asif_df_2sum r.hi s).hi (fadd (asif_df_2sum r.hi s).lo r.lo)).lo| ≤ _
  generalize asif_df_2sum r.hi s = u at *
  have u0 := parts_of os
  have ub : |dv u| ≤ 0.80001/2^25 := by
    rw [ds]; exact (abs_add_le _ _).trans (by norm_num [-abs_nonneg] at h3 sb ⊢; linarith)
  have u1 : |real u.hi| ≤ 0.80002/2^25 := by norm_num [-abs_nonneg] at u0 ub ⊢; linarith [u0.1]
  have u2 : |real u.lo| ≤ 1/2^48 := by norm_num [-abs_nonneg] at u0 ub ⊢; linarith [u0.2]
  have w0 : |real u.lo + real r.lo| ≤ 1/2^47 := (abs_add_le _ _).trans (by norm_num [-abs_nonneg] at h4 u2 ⊢; linarith)
  obtain ⟨fw, ew⟩ := add_real os.lo h2 (w0.trans (by norm_num))
  generalize fadd u.lo r.lo = w at *
  have wb : |real w| ≤ 1/2^46 := by have := abs_near ew; norm_num [-abs_nonneg] at this w0 ⊢; linarith
  obtain ⟨z1, z2, -, z3, z4⟩ := fast_any os.hi fw (by norm_num [-abs_nonneg] at u1 wb ⊢; linarith)
  refine ⟨z1, z2, z3.trans ?_, z4.trans ?_⟩ <;> norm_num [-abs_nonneg] at u1 wb ⊢ <;> linarith

theorem one_word : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  unfold real; rw [show val 0x3f800000#32 = 2^149 by decide +kernel]; push_cast; norm_num

/-- The end of both sums: `s` is near 1. -/
theorem near_one {s : DF} {c : W} {T : ℝ} (o : Ok s) (ds : dv s = 1 + T) (hT : |T| ≤ 1/2^20) (fc : finite c) (hc : |real c| ≤ 1/2^30) :
    Ok (asif_df_fast2sum s.hi (fadd s.lo c)) ∧ |dv (asif_df_fast2sum s.hi (fadd s.lo c)) - (1 + T + real c)| ≤ 1/2^46 := by
  have p := parts_of o
  have b := abs_le.mp hT
  have d : |dv s| ≤ 1.1 := by rw [ds, abs_le]; constructor <;> norm_num at b ⊢ <;> linarith [b.1, b.2]
  have l1 : |real s.lo| ≤ 1.1/2^23 := by norm_num [-abs_nonneg] at p d ⊢; linarith [p.2]
  have hi : 0.9 ≤ |real s.hi| := by
    have : real s.hi = 1 + T - real s.lo := by unfold dv at ds; linarith
    rw [this]
    refine le_trans ?_ (le_abs_self _)
    have := abs_le.mp l1; norm_num at b this ⊢; linarith [b.1, this.2]
  have w0 : |real s.lo + real c| ≤ 1.2/2^23 := (abs_add_le _ _).trans (by norm_num [-abs_nonneg] at l1 hc ⊢; linarith)
  obtain ⟨fw, ew⟩ := add_real o.lo fc (w0.trans (by norm_num))
  generalize fadd s.lo c = w at *
  have wb : |real w| ≤ 1.3/2^23 := by have := abs_near ew; norm_num [-abs_nonneg] at this w0 ⊢; linarith
  have hb : |real s.hi| ≤ 2 := by norm_num [-abs_nonneg] at p d ⊢; linarith [p.1]
  obtain ⟨ok, e⟩ := fast_real o.hi fw ((abs_add_le _ _).trans (by norm_num [-abs_nonneg] at hb wb ⊢; linarith)) (by norm_num [-abs_nonneg] at wb hi ⊢; linarith)
  refine ⟨ok, ?_⟩
  rw [e, show real s.hi + real w - (1 + T + real c) = real w - (real s.lo + real c) by unfold dv at ds; linarith]
  norm_num [-abs_nonneg] at ew wb ⊢; linarith

theorem one_plus {e : DF} (f1 : finite e.hi) (f2 : finite e.lo) (h1 : |real e.hi| ≤ 1/2^24) (h2 : |real e.lo| ≤ 1/2^40) :
    Ok (asif_df_add onePair e) ∧ |dv (asif_df_add onePair e) - (1 + dv e)| ≤ 1/2^44 := by
  obtain ⟨o1, r1⟩ := one_word
  have z0 : finite 0x00000000#32 ∧ real 0x00000000#32 = 0 := by
    refine ⟨by unfold finite; decide +kernel, ?_⟩
    unfold real; rw [show val 0x00000000#32 = 0 by decide +kernel]; simp
  obtain ⟨os, ds⟩ := two_real o1 f1 (by rw [r1, abs_one]; norm_num [-abs_nonneg] at h1 ⊢; linarith)
  obtain ⟨ot, dt⟩ := two_real z0.1 f2 (by rw [z0.2, abs_zero]; norm_num [-abs_nonneg] at h2 ⊢; linarith)
  rw [r1] at ds
  rw [z0.2, zero_add] at dt
  change Ok (asif_df_fast2sum (asif_df_fast2sum (asif_df_2sum 0x3f800000#32 e.hi).hi (fadd (asif_df_2sum 0x3f800000#32 e.hi).lo (asif_df_2sum 0x00000000#32 e.lo).hi)).hi
      (fadd (asif_df_fast2sum (asif_df_2sum 0x3f800000#32 e.hi).hi (fadd (asif_df_2sum 0x3f800000#32 e.hi).lo (asif_df_2sum 0x00000000#32 e.lo).hi)).lo
        (asif_df_2sum 0x00000000#32 e.lo).lo)) ∧
    |dv (asif_df_fast2sum (asif_df_fast2sum (asif_df_2sum 0x3f800000#32 e.hi).hi (fadd (asif_df_2sum 0x3f800000#32 e.hi).lo (asif_df_2sum 0x00000000#32 e.lo).hi)).hi
      (fadd (asif_df_fast2sum (asif_df_2sum 0x3f800000#32 e.hi).hi (fadd (asif_df_2sum 0x3f800000#32 e.hi).lo (asif_df_2sum 0x00000000#32 e.lo).hi)).lo
        (asif_df_2sum 0x00000000#32 e.lo).lo)) - _| ≤ _
  generalize asif_df_2sum 0x3f800000#32 e.hi = s at *
  generalize asif_df_2sum 0x00000000#32 e.lo = t at *
  have pt := parts_of ot
  rw [dt] at pt
  have t1 : |real t.hi| ≤ 1/2^39 := by norm_num [-abs_nonneg] at pt h2 ⊢; linarith [pt.1]
  have t2 : |real t.lo| ≤ 1/2^60 := by norm_num [-abs_nonneg] at pt h2 ⊢; linarith [pt.2]
  obtain ⟨o3, e3⟩ := near_one os ds (h1.trans (by norm_num)) ot.hi (t1.trans (by norm_num))
  generalize asif_df_fast2sum s.hi (fadd s.lo t.hi) = v at *
  obtain ⟨T, hT⟩ : ∃ T, T = dv v - 1 := ⟨_, rfl⟩
  have e3 := abs_le.mp e3
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp t1
  have a3 := abs_le.mp t2
  obtain ⟨o4, e4⟩ := near_one o3 (T := T) (by rw [hT]; ring) (by rw [hT, abs_le]; constructor <;> norm_num at * <;> linarith) ot.lo (t2.trans (by norm_num))
  refine ⟨o4, ?_⟩
  have e4 := abs_le.mp e4
  generalize dv (asif_df_fast2sum v.hi (fadd v.lo t.lo)) = y at *
  have de : dv e = real e.hi + (real t.hi + real t.lo) := by unfold dv at dt ⊢; rw [dt]
  rw [de, abs_le]
  constructor <;> norm_num at * <;> linarith

theorem plus_one {e : DF} (f1 : finite e.hi) (f2 : finite e.lo) (h1 : |real e.hi| ≤ 1/2^24) (h2 : |real e.lo| ≤ 1/2^40) :
    Ok (asif_df_add_f e 0x3f800000#32) ∧ |dv (asif_df_add_f e 0x3f800000#32) - (1 + dv e)| ≤ 1/2^44 := by
  obtain ⟨o1, r1⟩ := one_word
  obtain ⟨os, ds⟩ := two_real f1 o1 (by rw [r1, abs_one]; norm_num [-abs_nonneg] at h1 ⊢; linarith)
  rw [r1, add_comm] at ds
  obtain ⟨o3, e3⟩ := near_one os ds (h1.trans (by norm_num)) f2 (h2.trans (by norm_num))
  refine ⟨o3, ?_⟩
  change |dv (asif_df_fast2sum (asif_df_2sum e.hi 0x3f800000#32).hi (fadd (asif_df_2sum e.hi 0x3f800000#32).lo e.lo)) - _| ≤ _
  rw [show 1 + dv e = 1 + real e.hi + real e.lo by unfold dv; ring]
  exact e3.trans (by norm_num)

theorem log_small {d : ℝ} (h : |d| ≤ 0.801/2^25) : |log (1+d)| ≤ 0.8011/2^25 := by
  have b := abs_le.mp h
  have p : 0 < 1 + d := by norm_num at b ⊢; linarith [b.1]
  have u := log_le_sub_one_of_pos p
  have l := one_sub_inv_le_log_of_pos p
  have k : (1+d)⁻¹ ≤ 1 + 0.8011/2^25 := by
    rw [inv_le_iff_one_le_mul₀ p]
    norm_num at b ⊢; linarith [b.1]
  rw [abs_le]; constructor <;> norm_num at * <;> linarith [b.1, b.2]

/-- No midpoint is near `ln 2`. -/
theorem beside_ln2 {V Y : ℝ} {w : W} (N : Nearest V w) (hV : |V - log 2| ≤ 0.85/2^25) (hY : |Y - log 2| ≤ 0.85/2^25) : Nearest Y w := by
  have l0 := log_two_gt_d9
  have l1 := log_two_lt_d9
  have b1 := abs_le.mp hV
  have b2 := abs_le.mp hY
  refine nearest_beside N fun i _ => ?_
  by_cases h : i ≤ 0x3f317217
  · left
    have c : cut i ≤ 23258159/2^25 := by
      have m := mid_mono h
      rw [show mid 0x3f317217 = 23258159*2^125 by decide +kernel] at m
      unfold cut
      rw [div_le_iff₀ (by positivity)]
      calc (mid i : ℝ) ≤ ((23258159*2^125 : ℕ) : ℝ) := by exact_mod_cast m
        _ = _ := by push_cast; norm_num
    constructor <;> norm_num at * <;> linarith [b1.1, b2.1]
  · right
    have c : 23258161/2^25 ≤ cut i := by
      have m := mid_mono (show 0x3f317218 ≤ i by omega)
      rw [show mid 0x3f317218 = 23258161*2^125 by decide +kernel] at m
      unfold cut
      rw [le_div_iff₀ (by positivity)]
      exact le_trans (le_of_eq (b := ((23258161*2^125 : ℕ) : ℝ)) (by push_cast; norm_num)) (by exact_mod_cast m)
    constructor <;> norm_num at * <;> linarith [b1.2, b2.2]

theorem size_tiny (neg : Bool) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/2^25) : |sizeF neg x - log 2| ≤ 0.85/2^25 := by
  have s2 := two_pos'
  have u := erf_upper (a := x/√2) (by positivity)
  have l : 0 ≤ erf (x/√2) := by rw [← erf_zero]; exact erf_strictMono.monotone (by positivity)
  have q : x/√2 ≤ 0.7072/2^25 := by rw [div_le_iff₀ s2]; have := two_low; norm_num at this x1 ⊢; linarith
  have b : |2*AsIfReal.Normcdf.half neg*erf (x/√2)| ≤ 0.801/2^25 := by
    rw [abs_mul, abs_mul, AsIfReal.Normcdf.half_abs, abs_of_nonneg l, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num at u q ⊢; linarith
  have k := log_small b
  have p : 0 < 1 + 2*AsIfReal.Normcdf.half neg*erf (x/√2) := by have := (abs_le.mp b).1; norm_num at this ⊢; linarith
  have e : sizeF neg x - log 2 = -log (1 + 2*AsIfReal.Normcdf.half neg*erf (x/√2)) := by
    rw [sizeF, AsIfReal.Normcdf.side_erf, show 1/2 + AsIfReal.Normcdf.half neg*erf (x/√2) = 1/2*(1 + 2*AsIfReal.Normcdf.half neg*erf (x/√2)) by ring,
      log_mul (by norm_num) p.ne', one_div, log_inv]; ring
  rw [e, abs_neg]; exact k.trans (by norm_num)

/-- **Below `2^-25`**, with the subnormal numbers. -/
theorem tiny_rounds (neg : Bool) (fa : finite a) (x0 : 0 ≤ real a) (x1 : real a ≤ 1/2^25) :
    Nearest (sizeF neg (real a)) (word (midLog neg a) ^^^ 0x80000000#32) := by
  obtain ⟨f1, f2, h1, h2⟩ := erf_tiny fa (by rwa [abs_of_nonneg x0])
  obtain ⟨T, y, eq, ok, near, hT⟩ : ∃ T : ℝ, ∃ y : DF, probPair neg a = asif_df_mul_f y 0x3f000000#32 ∧ Ok y ∧ |dv y - (1 + T)| ≤ 1/2^44 ∧
      |T| ≤ 0.8005/2^25 := by
    have d : |dv (erfSum a)| ≤ 0.8005/2^25 := (abs_add_le _ _).trans (by norm_num [-abs_nonneg] at h1 h2 ⊢; linarith)
    cases neg with
    | true =>
      have k := one_plus (e := negPair (erfSum a)) (finite_neg f1) (finite_neg f2)
        (by change |real (fneg _)| ≤ _; rw [real_neg, abs_neg]; exact h1.trans (by norm_num))
        (by change |real (fneg _)| ≤ _; rw [real_neg, abs_neg]; exact h2.trans (by norm_num))
      have e : dv (negPair (erfSum a)) = -dv (erfSum a) := by
        change real (fneg _) + real (fneg _) = _; rw [real_neg, real_neg]; unfold dv; ring
      rw [e] at k
      exact ⟨-dv (erfSum a), _, by unfold probPair; rw [Bool.cond_true], k.1, k.2, by rwa [abs_neg]⟩
    | false =>
      have k := plus_one (e := erfSum a) f1 f2 (h1.trans (by norm_num)) (h2.trans (by norm_num))
      exact ⟨dv (erfSum a), _, by unfold probPair; rw [Bool.cond_false], k.1, k.2, d⟩
  unfold midLog
  rw [eq]
  have b := abs_le.mp near
  have t := abs_le.mp hT
  have P := parts_of ok
  have dy : |dv y| ≤ 1.1 := by rw [abs_le]; constructor <;> norm_num at b t ⊢ <;> linarith [b.1, b.2, t.1, t.2]
  have hb : |real y.hi| ≤ 1.2 := by norm_num [-abs_nonneg] at P dy ⊢; linarith [P.1]
  have hl : 0.8 ≤ |real y.hi| := by
    refine le_trans ?_ (le_abs_self _)
    have := abs_le.mp P.2
    unfold dv at b this dy
    norm_num [-abs_nonneg] at b t this dy ⊢; linarith [b.1, t.1, this.2]
  obtain ⟨fh, rh⟩ := half_word
  have s : |real y.hi*real 0x3f000000#32| = |real y.hi| *(1/2) := by rw [rh, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  obtain ⟨⟨z, pz⟩, -, e⟩ := mulf_real ok fh (by rw [s]; norm_num [-abs_nonneg] at hb ⊢; linarith) (by rw [s]; norm_num [-abs_nonneg] at hl ⊢; linarith)
  rw [s, rh] at e
  generalize asif_df_mul_f y 0x3f000000#32 = p at *
  have op := (ok_of_pair pz).1
  have near : |dv p - (1+T)/2| ≤ 1/2^38*((1+T)/2) := by
    have k := abs_add_le (dv p - dv y*(1/2)) ((dv y - (1+T))*(1/2))
    rw [show dv p - dv y*(1/2) + (dv y - (1+T))*(1/2) = dv p - (1+T)/2 by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at k
    norm_num [-abs_nonneg] at k e hb near t ⊢; linarith [t.1]
  obtain ⟨ol, el⟩ := log_wide (N := 2) op near (by norm_num) (by norm_num) (by norm_num) (by norm_num at t ⊢; linarith [t.1]) (by norm_num at t ⊢; linarith [t.2])
  have L := log_small (hT.trans (by norm_num))
  have e2 : log ((1+T)/2) = log (1+T) - log 2 := log_div (by norm_num at t ⊢; linarith [t.1]) (by norm_num)
  rw [e2] at el
  have L := abs_le.mp L
  have el := abs_le.mp el
  have l0 := log_two_gt_d9
  have n : dv (asif_log_df p 0#32) < 0 := by norm_num at el L l0 ⊢; linarith [el.2, L.2]
  refine beside_ln2 (word_neg ol.hi ol.lo n) ?_ (size_tiny neg x0 x1)
  generalize dv (asif_log_df p 0#32) = D at *
  rw [abs_le]; constructor <;> norm_num at el L ⊢ <;> linarith [el.1, el.2, L.1, L.2]

end Tiny

/-! ### The assembly -/

section Assembly
open Softplus (Rel)
open AsIf.Logndtr (rootInv invRoot)
open AsIf.Sigmoid1 (of_pointRange)
open AsIfReal.Sigmoid1 (Makes span_far point_nearest nearest_of_far)
open AsIfReal.Logerfc (far_makes fall_makes loss_makes)
open AsIfReal.Logerfc (atQ back atQ_mono atQ_strict input_real erf_upper)
variable {a x : W}

/-- The shape of a job. -/
def shaped (u : Job) : Bool := Nat.ble 1 u.r.g && Nat.ble u.r.g 60 && decide (u.r.rel ≤ 2^52) && decide (2^23 ≤ u.r.lo) && decide (u.r.hi ≤ 2^24) &&
  cond (Nat.beq u.kind 3) (u.neg && Nat.beq u.r.g 23 && Nat.ble u.j 60) (Nat.beq u.kind (cond u.neg 1 2))

/-- The separation of a job is above the error of the C function. `t` tells the branch, and the rest are bounds of `erf` at `m/2^20`, of a
logarithm, and of an exponent for it. -/
def fit (u : Job) (t : ℕ) (p q : ℤ) (L N m0 m1 : ℕ) : Bool :=
  let x0 := atQ u u.r.lo
  let x1 := atQ u u.r.hi
  let rate : ℚ := u.r.rel/2^32
  match t with
  | 0 => decide (1/2^25 ≤ x0) && (decide (x1 ≤ 1/4) && (decide (7979/10000*x1 ≤ q/10^6) && midOk u.neg 0 (q/10^6) (L/2^14) rate N))
  | 1 => decide (1/2^25 ≤ x0) && (decide (x1 ≤ 9227469/2^22) && (decide (2*(m0:ℚ)^2 ≤ (x0*2^20)^2) && (decide ((x1*2^20)^2 ≤ 2*(m1:ℚ)^2) &&
      (erfIn 20 m0 p 1000000 && (erfIn 20 m1 0 q && midOk u.neg (p/10^6) (q/10^6) (L/2^14) rate N)))))
  | 2 => u.neg && (decide (9227469/2^22 ≤ x0) && fallOk x0 x1 (L/2^14) rate N)
  | 3 => u.neg && (decide (9227469/2^22 ≤ x0) && fallOk x0 x1 (L/2^14) rate N)
  | 4 => !u.neg && (decide (9227469/2^22 ≤ x0) && lossOk x0 x1 rate N)
  | 5 => !u.neg && goneOk x0 x1 rate N
  | _ => false

def fitAll : List Job → List (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | u::us, c::cs => shaped u && (fit u c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 && fitAll us cs)

theorem fitAll_sound : ∀ {us : List Job} {cs : List (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ)}, fitAll us cs = true →
    ∀ u ∈ us, shaped u = true ∧ ∃ t p q L N m0 m1, fit u t p q L N m0 m1 = true
  | [], _, _, _, m => absurd m List.not_mem_nil
  | v::us, [], h, _, _ => absurd h (by unfold fitAll; decide)
  | v::us, c::cs, h, u, m => by
    rw [fitAll, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨h.1, _, _, _, _, _, _, _, h.2.1⟩
    · exact fitAll_sound h.2.2 u m

theorem jobs_fit : fitAll jobs certs = true := by decide +kernel

/-! What the C function computes in its branches. -/

theorem split_word : finite 0x400ccccd#32 ∧ real 0x400ccccd#32 = 9227469/2^22 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  unfold real; rw [show val 0x400ccccd#32 = 9227469*2^127 by decide +kernel]; push_cast; norm_num

theorem out_mid (neg : Bool) (fa : finite a) (h : real a < 9227469/2^22) : outcome neg a = word (midLog neg a) ^^^ 0x80000000#32 := by
  unfold outcome main
  rw [AsIfReal.Exprel.flt_real fa split_word.1, split_word.2, decide_eq_true h, Bool.cond_true]

theorem out_fall (fa : finite a) (h : 9227469/2^22 ≤ real a) : outcome true a = word (fallLog a) ^^^ 0x80000000#32 := by
  unfold outcome main
  rw [AsIfReal.Exprel.flt_real fa split_word.1, split_word.2, decide_eq_false (not_lt.mpr h), Bool.cond_false, Bool.cond_true]

theorem out_loss (fa : finite a) (s31 : a.toNat < 2^31) (h : 9227469/2^22 ≤ real a) (h1 : real a < 7.5) :
    outcome false a = word (lossLog a) ^^^ 0x80000000#32 := by
  have hi : a.toNat < 0x7f800000 := by unfold finite at fa; rwa [F_sign, F_inf, Nat.mod_eq_of_lt s31] at fa
  have c : ¬ 0x40f00000 ≤ a.toNat := fun c => by
    have := code_low (c := 0x40f00000) (n := 15*2^148) (by decide +kernel) c s31
    norm_num at this h1; linarith
  unfold outcome main
  rw [AsIfReal.Exprel.flt_real fa split_word.1, split_word.2, decide_eq_false (not_lt.mpr h), Bool.cond_false, Bool.cond_false, Bool.cond_false, BitVec.or_zero,
    AsIf.Logndtr.fle_code (c := 0x40f00000#32) (by decide) s31 hi, show (0x40f00000#32).toNat = 0x40f00000 from rfl, decide_eq_false c, Bool.cond_false]

theorem out_gone (fa : finite a) (s31 : a.toNat < 2^31) (h1 : 7.5 ≤ real a) : outcome false a = goneOut a ^^^ 0x80000000#32 := by
  have hi : a.toNat < 0x7f800000 := by unfold finite at fa; rwa [F_sign, F_inf, Nat.mod_eq_of_lt s31] at fa
  have c : 0x40f00000 ≤ a.toNat := by
    by_contra c
    have := code_high (c := 0x40f00000) (n := 15*2^148) (by decide +kernel) (not_le.mp c) s31
    norm_num at this h1; linarith
  unfold outcome main
  rw [AsIfReal.Exprel.flt_real fa split_word.1, split_word.2, decide_eq_false (not_lt.mpr (le_trans (by norm_num) h1)), Bool.cond_false, Bool.cond_false,
    Bool.cond_false, BitVec.or_zero, AsIf.Logndtr.fle_code (c := 0x40f00000#32) (by decide) s31 hi, show (0x40f00000#32).toNat = 0x40f00000 from rfl, decide_eq_true c, Bool.cond_true]

theorem erf_at {m : ℕ} {x0 y : ℝ} (y0 : 0 ≤ y) (h : 2*(m:ℝ)^2 ≤ (x0*2^20)^2) (x00 : 0 ≤ x0) (hy : x0 ≤ y) : (m:ℝ)/2^20 ≤ y/√2 := by
  have s2 := two_pos'
  rw [div_le_div_iff₀ (by positivity) s2]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, two_sq]
  calc (m:ℝ)^2*2 = 2*(m:ℝ)^2 := by ring
    _ ≤ (x0*2^20)^2 := h
    _ ≤ _ := by gcongr

theorem erf_at' {m : ℕ} {x1 y : ℝ} (y0 : 0 ≤ y) (h : (x1*2^20)^2 ≤ 2*(m:ℝ)^2) (hy : y ≤ x1) : y/√2 ≤ (m:ℝ)/2^20 := by
  have s2 := two_pos'
  rw [div_le_div_iff₀ s2 (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow _ (√2), two_sq]
  calc (y*2^20)^2 ≤ (x1*2^20)^2 := by gcongr
    _ ≤ 2*(m:ℝ)^2 := h
    _ = _ := by ring

/-- An input of a job, with the rate of the job. -/
structure Place (u : Job) (rate : ℚ) (a : W) : Prop where
  s31 : a.toNat < 2^31
  fa : finite a
  a25 : 1/2^25 ≤ real a
  g1 : ((atQ u u.r.lo : ℚ) : ℝ) ≤ real a
  g2 : real a < (atQ u u.r.hi : ℚ)
  hr : rate = u.r.rel/2^32
  r20 : (rate:ℝ) ≤ 2^20

/-- The error of the C function at `a`. -/
def Near1 (u : Job) (rate : ℚ) (a : W) : Prop :=
  ∃ V, Nearest V (outcome u.neg a) ∧ |V - sizeF u.neg (real a)| ≤ (rate:ℝ)/2^48*sizeF u.neg (real a)

section Branches
variable {u : Job} {rate : ℚ} {p q : ℤ} {L N m0 m1 : ℕ}

theorem Place.pos (P : Place u rate a) : 0 < real a := lt_of_lt_of_le (by positivity) P.a25
theorem Place.rp (P : Place u rate a) : 0 ≤ rate := by rw [P.hr]; positivity

theorem Place.split {x0 : ℚ} (P : Place u rate a) (h0 : x0 = atQ u u.r.lo) (h : 9227469/2^22 ≤ x0) : (9227469:ℝ)/2^22 ≤ real a := by
  have h := (Rat.cast_le (K := ℝ)).mpr h
  have g1 := P.g1
  rw [← h0] at g1
  push_cast at h
  exact h.trans g1

theorem near_0 {x0 x1 : ℚ} (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (decide (1/2^25 ≤ x0) && (decide (x1 ≤ 1/4) && (decide (7979/10000*x1 ≤ q/10^6) && midOk u.neg 0 (q/10^6) (L/2^14) rate N))) = true) :
    Near1 u rate a := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨-, b1, hq, ok⟩ := ok
  have b1 := (Rat.cast_le (K := ℝ)).mpr b1
  have hq := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at b1 hq
  have g2 := P.g2
  rw [← h1] at g2
  have pos := P.pos
  unfold Near1
  rw [out_mid u.neg P.fa (by norm_num at b1 ⊢; linarith)]
  have s2 := two_pos'
  have e0 : (0:ℝ) ≤ erf (real a/√2) := (erf_pos (by positivity)).le
  have e1 : erf (real a/√2) ≤ (((q:ℚ)/10^6 : ℚ) : ℝ) := by
    refine (erf_upper (by positivity)).trans ?_
    push_cast
    refine le_trans ?_ hq
    have k : 1.12838/√2 ≤ 7979/10000 := by rw [div_le_iff₀ s2]; have := two_low; norm_num at this ⊢; linarith
    calc 1.12838*(real a/√2) = 1.12838/√2*real a := by ring
      _ ≤ 7979/10000*x1 := by gcongr
  exact AsIfReal.Logerfc.word_near (neg := false) (mid_rel ok P.rp P.fa P.a25 (by norm_num at b1 ⊢; linarith) (by push_cast; exact e0) e1)
    (size_pos u.neg pos.le) P.r20

theorem near_1 {x0 x1 : ℚ} (h0 : x0 = atQ u u.r.lo) (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (decide (1/2^25 ≤ x0) && (decide (x1 ≤ 9227469/2^22) && (decide (2*(m0:ℚ)^2 ≤ (x0*2^20)^2) && (decide ((x1*2^20)^2 ≤ 2*(m1:ℚ)^2) &&
      (erfIn 20 m0 p 1000000 && (erfIn 20 m1 0 q && midOk u.neg (p/10^6) (q/10^6) (L/2^14) rate N)))))) = true) : Near1 u rate a := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨b0, b1, hm0, hm1, e0, e1, ok⟩ := ok
  have b0 := (Rat.cast_le (K := ℝ)).mpr b0
  have b1 := (Rat.cast_le (K := ℝ)).mpr b1
  have hm0 := (Rat.cast_le (K := ℝ)).mpr hm0
  have hm1 := (Rat.cast_le (K := ℝ)).mpr hm1
  push_cast at b0 b1 hm0 hm1
  have g1 := P.g1
  have g2 := P.g2
  rw [← h0] at g1
  rw [← h1] at g2
  have pos := P.pos
  unfold Near1
  rw [out_mid u.neg P.fa (g2.trans_le b1)]
  have x0p : (0:ℝ) ≤ x0 := le_trans (by positivity) b0
  have e0 : (((p:ℚ)/10^6 : ℚ) : ℝ) ≤ erf (real a/√2) := by
    push_cast; exact (erf_in e0).1.trans (erf_strictMono.monotone (erf_at pos.le hm0 x0p g1))
  have e1 : erf (real a/√2) ≤ (((q:ℚ)/10^6 : ℚ) : ℝ) := by
    push_cast; exact (erf_strictMono.monotone (erf_at' pos.le hm1 g2.le)).trans (erf_in e1).2
  exact AsIfReal.Logerfc.word_near (neg := false) (mid_rel ok P.rp P.fa P.a25 (by norm_num at b1 ⊢; linarith) e0 e1) (size_pos u.neg pos.le) P.r20

theorem near_2 {x0 x1 : ℚ} (h0 : x0 = atQ u u.r.lo) (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (u.neg && (decide (9227469/2^22 ≤ x0) && fallOk x0 x1 (L/2^14) rate N)) = true) : Near1 u rate a := by
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨n, b0, ok⟩ := ok
  have g1 := P.g1
  have g2 := P.g2
  rw [← h0] at g1
  rw [← h1] at g2
  unfold Near1
  rw [n, out_fall P.fa (P.split h0 b0)]
  exact fall_zone ok P.fa g1 g2

theorem near_4 {x0 x1 : ℚ} (h0 : x0 = atQ u u.r.lo) (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (!u.neg && (decide (9227469/2^22 ≤ x0) && lossOk x0 x1 rate N)) = true) : Near1 u rate a := by
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨n, b0, ok⟩ := ok
  have b1 : (x1:ℝ) ≤ 7.5 := by
    simp only [lossOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ((Rat.cast_le (K := ℝ)).mpr ok.2.1).trans_eq (by norm_num)
  have g1 := P.g1
  have g2 := P.g2
  rw [← h0] at g1
  rw [← h1] at g2
  unfold Near1
  rw [n, out_loss P.fa P.s31 (P.split h0 b0) (g2.trans_le b1)]
  exact loss_zone ok P.fa g1 g2

theorem near_5 {x0 x1 : ℚ} (h0 : x0 = atQ u u.r.lo) (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (!u.neg && goneOk x0 x1 rate N) = true) : Near1 u rate a := by
  rw [Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨n, ok⟩ := ok
  have b0 : 7.5 ≤ (x0:ℝ) := by
    simp only [goneOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).mpr ok.1)
  have g1 := P.g1
  have g2 := P.g2
  rw [← h0] at g1
  rw [← h1] at g2
  unfold Near1
  rw [n, out_gone P.fa P.s31 (b0.trans g1)]
  exact gone_zone ok P.fa g1 g2

theorem near_job {t : ℕ} (P : Place u rate a) (ok : fit u t p q L N m0 m1 = true) : Near1 u rate a := by
  have hr := P.hr
  unfold fit at ok
  match t with
  | 0 => exact near_0 (x0 := atQ u u.r.lo) (q := q) (L := L) (N := N) rfl P (by rw [hr]; exact ok)
  | 1 => exact near_1 (p := p) (q := q) (L := L) (N := N) (m0 := m0) (m1 := m1) rfl rfl P (by rw [hr]; exact ok)
  | 2 => exact near_2 (L := L) (N := N) rfl rfl P (by rw [hr]; exact ok)
  | 3 => exact near_2 (L := L) (N := N) rfl rfl P (by rw [hr]; exact ok)
  | 4 => exact near_4 (N := N) rfl rfl P (by rw [hr]; exact ok)
  | 5 => exact near_5 (N := N) rfl rfl P (by rw [hr]; exact ok)
  | t+6 => exact absurd (show false = true from ok) Bool.false_ne_true

end Branches

/-- **The error of the C function** in a job. -/
theorem job_near {u : Job} {t : ℕ} {p q : ℤ} {L N m0 m1 : ℕ} (sh : shaped u = true) (ok : fit u t p q L N m0 m1 = true) {s : ℤ} (h1 : u.r.lo ≤ s)
    (h2 : s < u.r.hi) (s31 : a.toNat < 2^31) (fa : finite a) (ha : real a = (atQ u s : ℚ)) (low : 0x33000000 ≤ a.toNat) :
    ∃ V, Nearest V (outcome u.neg a) ∧ |V - sizeF u.neg (real a)| ≤ (u.r.rel:ℝ)/2^80*sizeF u.neg (real a) := by
  have a25 : 1/2^25 ≤ real a := le_trans (by norm_num) (code_low (c := 0x33000000) (n := 2^124) (by decide +kernel) low s31)
  obtain ⟨rate, hr⟩ : ∃ rate : ℚ, rate = u.r.rel/2^32 := ⟨_, rfl⟩
  have er : (u.r.rel:ℝ)/2^80 = (rate:ℝ)/2^48 := by rw [hr]; push_cast; rw [div_div]; norm_num
  simp only [shaped, Bool.and_eq_true, decide_eq_true_eq] at sh
  obtain ⟨⟨⟨-, rel⟩, -⟩, -⟩ := sh.1
  have r20 : (rate:ℝ) ≤ 2^20 := by
    rw [hr]; push_cast; rw [div_le_iff₀ (by positivity)]
    have : (u.r.rel:ℝ) ≤ 2^52 := by exact_mod_cast rel
    exact this.trans (by norm_num)
  rw [er]
  exact near_job ⟨s31, fa, a25, by rw [ha]; exact atQ_mono u h1, by rw [ha]; exact atQ_strict u h2, hr, r20⟩ ok

/-- The stored `√(2π)`. -/
theorem root_inv_near : |((1:ℕ):ℝ)/root - (invRoot:ℝ)/2^100| ≤ 1/2^98 := by
  have p := abs_le.mp pi_near
  have s0 : 0 < √(2*π) := sqrt_pos.mpr (by positivity)
  have sq : √(2*π)^2 = 2*π := sq_sqrt (by positivity)
  rw [show ((1:ℕ):ℝ)/root = √(2*π) by unfold root; push_cast; field_simp]
  have lo : ((invRoot:ℤ) - 4)^2 ≤ 2*((AsIf.Sincos.pi100:ℤ) - 1)*2^100 := by decide +kernel
  have hi : 2*((AsIf.Sincos.pi100:ℤ) + 1)*2^100 ≤ ((invRoot:ℤ) + 4)^2 := by decide +kernel
  have pq : (piQ:ℝ) = (AsIf.Sincos.pi100:ℝ)/2^100 := by unfold piQ; push_cast; rfl
  have lo : (((invRoot:ℝ) - 4)/2^100)^2 ≤ 2*((piQ:ℝ) - 1/2^100) := by
    have := (Int.cast_le (R := ℝ)).mpr lo; push_cast at this
    rw [pq, div_pow, div_le_iff₀ (by positivity)]
    exact this.trans (le_of_eq (by field_simp; ring))
  have hi : 2*((piQ:ℝ) + 1/2^100) ≤ (((invRoot:ℝ) + 4)/2^100)^2 := by
    have := (Int.cast_le (R := ℝ)).mpr hi; push_cast at this
    rw [pq, div_pow, le_div_iff₀ (by positivity)]
    exact (le_of_eq (by field_simp; ring)).trans this
  have l : ((invRoot:ℝ) - 4)/2^100 ≤ √(2*π) := le_of_sq_le_sq (by rw [sq]; linarith) s0.le
  have u : √(2*π) ≤ ((invRoot:ℝ) + 4)/2^100 := le_of_sq_le_sq (by rw [sq]; linarith) (by positivity)
  rw [abs_le]
  constructor
  · have := sub_div (invRoot:ℝ) 4 (2^100); norm_num at this l ⊢; linarith
  · have := add_div (invRoot:ℝ) 4 (2^100); norm_num at this u ⊢; linarith

theorem root_zero : 0 < root := by unfold root; have := pi_pos; positivity

theorem root_near' : |root - (rootInv:ℝ)/2^98| ≤ 1/2^97 := by
  rw [show rootInv = AsIf.Ncdf.rootInv by decide +kernel]; exact root_near

/-- The function of a maker in terms of its argument. -/
theorem job_makes {u : Job} (sh : shaped u = true) (n l : ℕ) :
    Makes (makeOf u.kind u.j n l) (fun X => 1/2^60 ≤ X ∧ (u.kind = 3 → 1 ≤ X ∧ X ≤ 2)) (fun X => sizeF u.neg (back u.kind u.j X)) := by
  obtain ⟨kind, neg, j, r⟩ := u
  simp only [shaped, Bool.and_eq_true] at sh
  obtain ⟨-, sh⟩ := sh
  dsimp only at sh ⊢
  cases k3 : Nat.beq kind 3 with
  | true =>
    rw [k3, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at sh
    obtain ⟨⟨rfl, -⟩, -⟩ := sh
    have e := Nat.eq_of_beq_eq_true k3
    subst e
    intro R z f hR ok y hy d
    exact far_makes (c := 1) (Q := invRoot) (e := 2^48) (q := root) (.inl rfl) root_inv_near root_zero j n l R z f hR ok y hy (d.2 rfl)
  | false =>
    rw [k3, Bool.cond_false] at sh
    cases neg with
    | true =>
      have e := Nat.eq_of_beq_eq_true sh
      rw [Bool.cond_true] at e
      subst e
      intro R z f hR ok y hy d
      exact fall_makes (.inl rfl) root_near' root_zero root_two n l R z f hR ok y hy (le_trans (by positivity) d.1)
    | false =>
      have e := Nat.eq_of_beq_eq_true sh
      rw [Bool.cond_false] at e
      subst e
      intro R z f hR ok y hy d
      exact loss_makes root_near' root_zero root_two n (l+4) R z f hR ok y hy (le_trans (by positivity) d.1)

theorem job_shape {u : Job} (sh : shaped u = true) : 1 ≤ u.r.g ∧ u.r.g ≤ 60 ∧ u.kind ≠ 0 ∧ (u.kind = 3 → u.r.g = 23) := by
  simp only [shaped, Bool.and_eq_true, Nat.ble_eq] at sh
  obtain ⟨⟨⟨⟨⟨g1, g60⟩, -⟩, -⟩, -⟩, kinds⟩ := sh
  refine ⟨g1, g60, fun z => ?_, fun z => ?_⟩
  · rw [z, show Nat.beq 0 3 = false from rfl, Bool.cond_false] at kinds
    cases h : u.neg <;> rw [h] at kinds <;> exact absurd kinds (by decide)
  · rw [z, show Nat.beq 3 3 = true from rfl, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at kinds
    exact kinds.1.2

/-- **`2^-25 ≤ a` up to the ends of the range**, without the table. -/
theorem ordinary_rounds (neg : Bool) (low : 0x33000000 ≤ a.toNat) (high : a.toNat < cond neg 0x4b000000 0x4164cccd) (soft : a ∉ hardAbs neg) :
    Nearest (sizeF neg (real a)) (outcome neg a) := by
  have hi : a.toNat < 0x4b000000 := by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at high <;> omega
  have s31 : a.toNat < 2^31 := by omega
  have fa : finite a := by unfold finite; rw [F_sign, F_inf, Nat.mod_eq_of_lt s31]; omega
  obtain ⟨u, mem, un, uf, lo, up⟩ : ∃ u ∈ jobs, u.neg = neg ∧ u.field = a.toNat/2^23 ∧ u.r.lo ≤ ((2^23 + a.toNat%2^23 : ℕ) : ℤ) ∧
      ((2^23 + a.toNat%2^23 : ℕ) : ℤ) < u.r.hi := by
    cases neg
    · exact AsIf.Logerfc.coverAll_sound covers_pos low high
    · exact AsIf.Logerfc.coverAll_sound covers_neg low high
  clear high
  obtain ⟨m, hm⟩ : ∃ m, m = a.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = a.toNat/2^23 := ⟨_, rfl⟩
  have m23 : m < 2^23 := by omega
  have code : a.toNat = f*2^23 + m := by omega
  rw [← hf] at uf
  rw [← hm] at lo up
  have fr : 102 ≤ f ∧ f ≤ 149 := by omega
  have grid := uf.symm.trans (AsIfReal.Logerfc.job_grid u)
  clear uf
  obtain ⟨swept, points⟩ := all_jobs u mem
  have sound := List.all_eq_true.mp jobs_sound u mem
  obtain ⟨sh, t, p, q, L, N, m0, m1, ok⟩ := fitAll_sound jobs_fit u mem
  obtain ⟨g1, g60, k0, g3⟩ := job_shape sh
  have value := input_real grid (by omega) g1 g60 (fun z => absurd z k0) code m23 s31
  obtain ⟨X, hX⟩ : ∃ X, X = ((2^23 + m : ℕ) : ℝ)/2^u.r.g := ⟨_, rfl⟩
  rw [← hX] at value
  have hXs : X*2^u.r.g = (((2^23 + m : ℕ) : ℤ) : ℝ) := by rw [hX]; push_cast; field_simp
  have Xb : (2:ℝ)^23 ≤ ((2^23 + m : ℕ) : ℝ) ∧ ((2^23 + m : ℕ) : ℝ) ≤ 2^24 := ⟨by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)], by
    exact_mod_cast (show 2^23 + m ≤ 2^24 by omega)⟩
  have dom : 1/2^60 ≤ X ∧ (u.kind = 3 → 1 ≤ X ∧ X ≤ 2) := by
    constructor
    · rw [hX, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (2:ℝ)^u.r.g ≤ 2^60 := pow_le_pow_right₀ (by norm_num) g60
        _ ≤ 2^23*2^60 := by norm_num
        _ ≤ _ := by gcongr; exact Xb.1
    · intro z
      rw [hX, g3 z]
      exact ⟨by rw [le_div_iff₀ (by positivity), one_mul]; exact Xb.1, by rw [div_le_iff₀ (by positivity)]; exact Xb.2.trans (by norm_num)⟩
  subst un
  by_cases sk : (((2^23 + m : ℕ) : ℤ) - u.r.lo).toNat ∈ u.r.skip
  · have k := of_pointRange points sk lo up
    rw [AsIf.Sigmoid1.pointOk, forceWord_eq, List.contains_nil, Bool.false_or] at k
    have w : (AsIf.Exp.wordOf u.r.g ((2^23 + m : ℕ) : ℤ)).toNat = (150-u.r.g)*2^23 + m := by
      unfold AsIf.Exp.wordOf
      rw [decide_eq_false (by omega), Bool.cond_false, BitVec.toNat_ofNat, Int.natAbs_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have k := (codeF_sound k (a := a) (by rw [w, AsIfReal.Logerfc.job_code u m (fun z => absurd z k0), ← grid, code])).resolve_left soft
    rw [value]
    exact point_nearest (job_makes sh 1 14) k hXs dom
  · obtain ⟨F0, far⟩ := span_far (job_makes sh u.r.n 8) sound swept lo up sk hXs dom
    have q1 : real a = (atQ u ((2^23 + m : ℕ) : ℤ) : ℚ) := by
      rw [value, hX]; unfold atQ back
      cases Nat.beq u.kind 0 <;> cases Nat.beq u.kind 3 <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;>
        first | rw [div_div, ← pow_add] | field_simp
    obtain ⟨V, N, near⟩ := job_near sh ok lo up s31 fa q1 low
    rw [← value] at far
    exact nearest_of_far N near far

/-- The entries of the table. -/
theorem entry_rounds {neg : Bool} {y : W} (ok : AsIf.Logndtr.entryOk neg a y = true) (s31 : a.toNat < 2^31) : Nearest (sizeF neg (real a)) y := by
  unfold AsIf.Logndtr.entryOk at ok
  extract_lets k at ok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨lo, hi⟩, g1⟩, g60⟩, ok⟩ := ok
  obtain ⟨m, hm⟩ : ∃ m, m = a.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = a.toNat/2^23 := ⟨_, rfl⟩
  have m23 : m < 2^23 := by omega
  have code : a.toNat = f*2^23 + m := by omega
  rw [← hm] at ok
  have sh : shaped ⟨k.1, neg, k.2.1, ⟨k.2.2, 2^23, 2^24, 0, 0, 0, 0, 0, 0, 0, false, []⟩⟩ = true ∧
      f = cond (Nat.beq k.1 0) (150-k.2.2-k.2.1) (cond (Nat.beq k.1 3) (150-k.2.2+k.2.1) (150-k.2.2)) ∧ (k.1 = 3 → k.2.2 = 23) ∧
      (k.1 = 0 → k.2.2 + k.2.1 ≤ 149) := by
    have e1 : k = kindOf neg a.toNat := rfl
    clear_value k
    unfold kindOf at e1
    rw [← hf] at e1
    unfold shaped
    cases neg with
    | false =>
      rw [Bool.cond_false] at e1
      subst e1
      dsimp only at g1 g60 ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 3 = false from rfl, Bool.cond_false]
      exact ⟨⟨⟨⟨⟨⟨g1, g60⟩, by norm_num⟩, by norm_num⟩, by norm_num⟩, rfl⟩, by omega, by omega, by omega⟩
    | true =>
      rw [Bool.cond_true] at e1
      cases c2 : Nat.blt a.toNat 0x41600000 with
      | true =>
        rw [c2, Bool.cond_true] at e1
        subst e1
        dsimp only at g1 g60 ⊢
        simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 3 = false from rfl, Bool.cond_false,
          Bool.cond_true]
        exact ⟨⟨⟨⟨⟨⟨g1, g60⟩, by norm_num⟩, by norm_num⟩, by norm_num⟩, rfl⟩, by omega, by omega, by omega⟩
      | false =>
        rw [c2, Bool.cond_false] at e1
        have c2 : ¬ a.toNat < 0x41600000 := fun h => by rw [Nat.blt_eq.mpr h] at c2; exact absurd c2 (by decide)
        subst e1
        dsimp only at g1 g60 ⊢
        simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, show Nat.beq 3 0 = false from rfl, show Nat.beq 3 3 = true from rfl, Bool.cond_false,
          Bool.cond_true, Nat.beq_eq]
        exact ⟨⟨⟨⟨⟨⟨g1, g60⟩, by norm_num⟩, by norm_num⟩, by norm_num⟩, ⟨trivial, trivial⟩, by omega⟩, by omega, fun _ => trivial, by omega⟩
  obtain ⟨sh, grid, g3, low⟩ := sh
  clear_value k
  obtain ⟨kind, j, g⟩ := k
  dsimp only at *
  have value := input_real grid (by omega) g1 g60 low code m23 s31
  obtain ⟨X, hX⟩ : ∃ X, X = ((2^23 + m : ℕ) : ℝ)/2^g := ⟨_, rfl⟩
  rw [← hX] at value
  have hXs : X*2^g = (((2^23 + m : ℕ) : ℤ) : ℝ) := by rw [hX]; push_cast; field_simp
  have Xb : (2:ℝ)^23 ≤ ((2^23 + m : ℕ) : ℝ) ∧ ((2^23 + m : ℕ) : ℝ) ≤ 2^24 := ⟨by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)], by
    exact_mod_cast (show 2^23 + m ≤ 2^24 by omega)⟩
  rw [value]
  refine point_nearest (job_makes sh 1 14) ok hXs ⟨?_, fun z => ?_⟩
  · rw [hX, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (2:ℝ)^g ≤ 2^60 := pow_le_pow_right₀ (by norm_num) g60
      _ ≤ 2^23*2^60 := by norm_num
      _ ≤ _ := by gcongr; exact Xb.1
  · rw [hX, g3 z]
    exact ⟨by rw [le_div_iff₀ (by positivity), one_mul]; exact Xb.1, by rw [div_le_iff₀ (by positivity)]; exact Xb.2.trans (by norm_num)⟩

end Assembly

end AsIfReal.Logndtr

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIfReal.Erf AsIfReal.Logndtr
open AsIfReal.Logerfc (withSign with_sign code_low)

set_option maxRecDepth 10000

/-- **`logndtrf` is correctly rounded** for every finite input: the logarithm of the normal distribution function. -/
theorem logndtrf_correct {x : BitVec 32} (fx : finite x) : Rounds (Real.log (normcdf (real x))) (as_if_logndtrf_cr x) := by
  have top : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have lt := x.isLt
  obtain ⟨neg, hn⟩ : ∃ neg, neg = decide (2^31 ≤ x.toNat) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = AsIf.Atan.mag x := ⟨_, rfl⟩
  have ac : a.toNat = x.toNat % 2^31 := by rw [ha]; exact AsIf.Atan.mag_toNat x
  have a31 : a.toNat < 2^31 := by omega
  have ex : withSign neg a = x := by
    apply BitVec.eq_of_toNat_eq
    rw [with_sign neg a31, ac, hn]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, Bool.cond_true]; omega
    · rw [decide_eq_false s, Bool.cond_false]; omega
  have rx : real x = cond neg (-real a) (real a) := by rw [← AsIfReal.Logerfc.real_sign neg a31, ex]
  have r0 : 0 ≤ real a := le_trans (by positivity) (code_low (c := 0) (n := 0) (by decide +kernel) (Nat.zero_le _) a31)
  have value : Real.log (normcdf (real x)) = -sizeF neg (real a) := by rw [rx, log_side]
  have finish {y : W} (N : Nearest (sizeF neg (real a)) y) (e : as_if_logndtrf_cr x = y ^^^ 0x80000000#32) :
      Rounds (Real.log (normcdf (real x))) (as_if_logndtrf_cr x) := by
    rw [value, e]
    exact rounds_flip (size_pos neg r0) N true
  have cancel (y : W) : (y ^^^ 0x80000000#32) ^^^ 0x80000000#32 = y := by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  by_cases z : x.toNat % 2^31 = 0
  · refine finish (y := 0x3f317218#32) ?_ (by rw [AsIf.Logndtr.eq_zero z]; decide)
    have e : real a = 0 := by
      rw [Atan.real_of_code a31, ac, z, show Grid.value F.n 0 = 0 by decide +kernel]; simp
    rw [e]
    have k := size_tiny neg (x := 0) le_rfl (by positivity)
    refine beside_ln2 (V := 0x3f317218/0x3f317218*(11629080/2^24)) ?_ ?_ k
    · rw [div_self (by norm_num), one_mul]
      refine AsIfReal.nearest_between (by decide) (by decide) ?_ ?_
      · unfold cut
        rw [show mid ((0x3f317218#32 : W).toNat - 1) = 23258159*2^125 by decide +kernel]
        push_cast; norm_num
      · unfold cut
        rw [show mid (0x3f317218#32 : W).toNat = 23258161*2^125 by decide +kernel]
        push_cast; norm_num
    · have l0 := Real.log_two_gt_d9
      have l1 := Real.log_two_lt_d9
      rw [div_self (by norm_num), one_mul, abs_le]; constructor <;> norm_num at l0 l1 ⊢ <;> linarith
  -- The ends.
  by_cases big : neg = true ∧ 0x4b000000 ≤ x.toNat % 2^31
  · have s : 2^31 ≤ x.toNat := by rw [big.1] at hn; exact of_decide_eq_true hn.symm
    rw [AsIf.Logndtr.eq_big s big.2 top]
    exact big_rounds s big.2 top
  by_cases gone : neg = false ∧ 0x4164cccd ≤ x.toNat
  · have s : x.toNat < 2^31 := by
      by_contra c; rw [decide_eq_true (not_lt.mp c)] at hn; exact absurd (hn.symm.trans gone.1) (by decide)
    rw [AsIf.Logndtr.eq_gone s gone.2 (by omega), rx, gone.1, Bool.cond_false]
    exact gone_rounds (le_trans (by norm_num) (code_low (c := 0x4164cccd) (n := 14994637*2^129) (by decide +kernel) (by omega) a31))
  have hiN : neg = true → a.toNat < 0x4b000000 := by
    intro n
    have : ¬ 0x4b000000 ≤ x.toNat % 2^31 := fun c => big ⟨n, c⟩
    omega
  have hiP : neg = false → a.toNat < 0x4164cccd := by
    intro n
    have : ¬ 0x4164cccd ≤ x.toNat := fun c => gone ⟨n, c⟩
    omega
  have a4b : a.toNat < 0x4b000000 := by
    cases h : neg
    · have := hiP h; omega
    · exact hiN h
  rcases AsIf.Logndtr.eq_main (x := x) z (by omega) (fun s => by
      have := hiP (by rw [hn]; exact decide_eq_false (by omega)); omega) with ⟨l, hl, e1, e2⟩ | ⟨miss, e2⟩
  · -- A hit in the table.
    have k := List.all_eq_true.mp AsIf.Logndtr.entries_ok l hl
    rw [← e1, ← e2, ← hn] at k
    refine finish (y := as_if_logndtrf_cr x ^^^ 0x80000000#32) (entry_rounds ?_ a31) (cancel _).symm
    rw [ha]; exact k
  · -- The computed value.
    have soft : a ∉ AsIf.Logndtr.hardAbs neg := by
      intro m
      apply miss
      rw [AsIf.Logndtr.hard_split, List.mem_append]
      cases h : neg
      · left
        rw [h] at m ex
        rwa [show a = x by rw [← ex]; unfold withSign; rw [Bool.cond_false, BitVec.or_zero]] at m
      · right
        rw [h] at m ex
        exact List.mem_map.mpr ⟨a, m, ex⟩
    have e3 : as_if_logndtrf_cr x = AsIf.Logndtr.outcome neg a ^^^ 0x80000000#32 := by
      rw [e2, ← ha, ← hn]
      unfold AsIf.Logndtr.outcome
      rw [cancel]
      congr 1
      exact ex.symm
    refine finish ?_ e3
    by_cases l : a.toNat < 0x33000000
    · have fa : finite a := by unfold finite; rw [F_sign, F_inf, Nat.mod_eq_of_lt a31]; omega
      have r1 : real a ≤ 1/2^25 := (AsIfReal.Logerfc.code_high (c := 0x33000000) (n := 2^124) (by decide +kernel) l a31).le.trans (by norm_num)
      rw [out_mid neg fa (r1.trans_lt (by norm_num))]
      exact tiny_rounds neg fa r0 r1
    · refine ordinary_rounds neg (not_lt.mp l) ?_ soft
      cases h : neg
      · exact hiP h
      · exact hiN h

theorem logndtrf_infinity : as_if_logndtrf_cr 0x7f800000#32 = 0x80000000#32 ∧ as_if_logndtrf_cr 0xff800000#32 = 0xff800000#32 := by
  constructor <;> decide +kernel

/-- A NaN gives the default NaN. -/
theorem logndtrf_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_logndtrf_cr x = 0x7fc00000#32 := by
  rw [AsIf.Logndtr.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

/-- **Zeros, infinities and NaN.** -/
theorem logndtrf_special : as_if_logndtrf_cr 0#32 = 0xbf317218#32 ∧ as_if_logndtrf_cr 0x80000000#32 = 0xbf317218#32 ∧
    as_if_logndtrf_cr 0x7f800000#32 = 0x80000000#32 ∧ as_if_logndtrf_cr 0xff800000#32 = 0xff800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_logndtrf_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, logndtrf_infinity.1, logndtrf_infinity.2, fun _ h => logndtrf_nan h⟩

end AsIfReal

