import AsIfReal.Softplus
import AsIfReal.Sinh
import AsIf.MathCore.MishTable

/-! Correct rounding of `as_if_mishf_cr`: `x*tanh(log(1 + e^x))`. -/

namespace AsIfReal.Mish
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p AsIfReal.Softplus
open AsIf.Sigmoid1 (Near Make Span pointIs pointOk of_pointRange coverOk_sound)
open AsIf.Softplus (scaled)
open AsIf.Mish (mishAt ratioAt outcome square near half farDen far smallPower last tiny)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The function -/

/-- `tanh(log(1 + e^X))`. -/
noncomputable def gate (X : ℝ) : ℝ := tanh (log (1 + exp X))

theorem gate_eq (X : ℝ) : gate X = exp X*(exp X + 2)/(exp X*(exp X + 2) + 2) := by
  have E := exp_pos X
  have p : 0 < 1 + exp X := by linarith
  unfold gate
  rw [tanh_eq_sinh_div_cosh, sinh_log p, cosh_log p]
  generalize exp X = e at *
  have d : (1 + e) + (1 + e)⁻¹ ≠ 0 := by positivity
  have d' : e*(e + 2) + 2 ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ (by norm_num), div_eq_div_iff d d']
  field_simp
  ring

theorem gate_pos (X : ℝ) : 0 < gate X := by rw [gate_eq]; have := exp_pos X; positivity

theorem gate_lt (X : ℝ) : gate X < 1 := by
  rw [gate_eq]; have := exp_pos X
  rw [div_lt_one (by positivity)]; linarith

/-! ### The maker -/

theorem ratio_makes (n d : ℕ) : Makes (ratioAt n d) (fun _ => True) gate := by
  intro R z f hR h y hy _
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold ratioAt at h
  cases c : decide (z < 0)
  · rw [c, cond_f] at h
    have neg : Is y ⟨[-(z*((2^20 : ℕ) : ℤ)), -((2^100 : ℕ) : ℤ)], 0⟩ (-(z/2^80 + y)) := by
      unfold Is
      simp only [line]
      push_cast
      exact le_of_eq (abs_eq_zero.mpr (by ring))
    obtain ⟨m, k, hm, h⟩ := exp_is hy hR neg h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k0, h⟩ := h
    rw [hold_eq] at h
    have sh : Is y (AsIf.Softplus.shift k m) (exp (-(z/2^80 + y))) := by
      have := shift_is k0 y1 hm
      rwa [show exp (-(z/2^80 + y))/2^k*2^k = exp (-(z/2^80 + y)) by field_simp] at this
    obtain ⟨s, hs, h⟩ := mul_is hy hR sh sh h
    obtain ⟨t, ht, h⟩ := add_is sh sh h
    obtain ⟨N, hN, h⟩ := add_is (one_is y) ht h
    obtain ⟨t', ht', h⟩ := add_is hs hs h
    obtain ⟨D, hD, h⟩ := add_is hN ht' h
    obtain ⟨-, q, hq, h⟩ := div_is hy hN hD h
    refine ⟨q, 0, ?_, h⟩
    rw [zpow_zero, div_one, gate_eq]
    have e : exp (z/2^80 + y) = 1/exp (-(z/2^80 + y)) := by rw [exp_neg, one_div, inv_inv]
    have P := exp_pos (-(z/2^80 + y))
    rw [e]
    generalize exp (-(z/2^80 + y)) = u at *
    convert hq using 1
    field_simp
    ring
  · rw [c, cond_t] at h
    obtain ⟨m, k, hm, h⟩ := exp_is hy hR (argument_is z y) h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k0, h⟩ := h
    rw [hold_eq] at h
    have sh : Is y (AsIf.Softplus.shift k m) (exp (z/2^80 + y)) := by
      have := shift_is k0 y1 hm
      rwa [show exp (z/2^80 + y)/2^k*2^k = exp (z/2^80 + y) by field_simp] at this
    obtain ⟨s, hs, h⟩ := mul_is hy hR sh sh h
    obtain ⟨p, hp, h⟩ := mul_is hy hR hm sh h
    obtain ⟨t, ht, h⟩ := add_is hm hm h
    obtain ⟨N, hN, h⟩ := add_is ht hp h
    obtain ⟨t', ht', h⟩ := add_is sh sh h
    obtain ⟨t'', ht'', h⟩ := add_is ht' hs h
    obtain ⟨D, hD, h⟩ := add_is (const_is ((2^101 : ℕ) : ℤ) y) ht'' h
    obtain ⟨-, q, hq, h⟩ := div_is hy hN hD h
    refine ⟨q, k, ?_, h⟩
    rw [gate_eq]
    have two : (((2^101 : ℕ) : ℤ) : ℝ)/2^100 = 2 := by push_cast; norm_num
    rw [two] at hq
    have P := exp_pos (z/2^80 + y)
    have K : (0:ℝ) < 2^k := by positivity
    generalize exp (z/2^80 + y) = u at *
    generalize (2:ℝ)^k = K at *
    convert hq using 1
    field_simp
    ring

/-- **The maker describes the magnitude.** -/
theorem mish_makes (neg : Bool) (n d : ℕ) :
    Makes (mishAt neg n d) (fun _ => True) (fun X => cond neg (-X) X*gate X) := by
  intro R z f hR h y hy _
  unfold mishAt at h
  obtain ⟨S, k, hS, h⟩ := ratio_makes n d R z _ hR h y hy trivial
  have a : Is y (cond neg ⟨[-(z*((2^20 : ℕ) : ℤ)), -((2^100 : ℕ) : ℤ)], 0⟩ (AsIf.Sigmoid1.argumentAt z))
      (cond neg (-(z/2^80 + y)) (z/2^80 + y)) := by
    cases neg
    · exact argument_is z y
    · unfold Is
      simp only [line, Bool.cond_true]
      push_cast
      exact le_of_eq (abs_eq_zero.mpr (by ring))
  obtain ⟨F, hF, h⟩ := mul_is hy hR a hS h
  exact ⟨F, k, by dsimp only; rwa [mul_div_assoc], h⟩

/-! ### The arithmetic, for a power that is not tiny -/

theorem two_word : finite (0x40000000#32) ∧ real 0x40000000#32 = 2 :=
  ⟨by unfold finite; decide, (real_const (q := 2) (by decide +kernel)).trans (by norm_num)⟩

theorem half_const : finite (0x3f000000#32) ∧ real 0x3f000000#32 = 1/2 :=
  ⟨by unfold finite; decide, (real_const (q := 1/2) (by decide +kernel)).trans (by norm_num)⟩

theorem Rel.self {r : DF} (o : Ok r) : Rel r (dv r) 0 := ⟨o, by rw [_root_.sub_self, abs_zero]; positivity⟩

/-- The error of `w/(w + 2)` hardly depends on that of `w`: the divisor has the same error. -/
theorem balance {w w' τ : ℝ} (w0 : 0 < w) (h : |w' - w| ≤ τ/2^48*w) (t0 : 0 ≤ τ) (t1 : τ ≤ 2^10) :
    0 < w' ∧ |w'/(w' + 2) - w/(w + 2)| ≤ 2.0001*(τ/(w + 2))/2^48*(w/(w + 2)) ∧
      w'/(w' + 2) ≤ 1.00001*(w/(w + 2)) := by
  have small : τ/2^48*w ≤ 1/2^38*w := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at t1 ⊢; linarith
  have b := abs_le.mp h
  have p : 0 < w' := by norm_num at small b ⊢; linarith
  have e : w'/(w' + 2) - w/(w + 2) = 2*(w' - w)/((w' + 2)*(w + 2)) := by field_simp; ring
  have key : |w'/(w' + 2) - w/(w + 2)| ≤ 2.0001*(τ/(w + 2))/2^48*(w/(w + 2)) := by
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (w' + 2)*(w + 2)), show |(2:ℝ)| = 2 by norm_num,
      div_le_iff₀ (by positivity)]
    have r : w + 2 ≤ 1.00005*(w' + 2) := by norm_num at small b ⊢; linarith
    calc 2*|w' - w| ≤ 2*(τ/2^48*w) := by gcongr
      _ = 2*(τ/2^48*w)*((w + 2)/(w + 2)) := by rw [div_self (by positivity), mul_one]
      _ ≤ 2*(τ/2^48*w)*(1.00005*(w' + 2)/(w + 2)) := by gcongr
      _ = 2.0001*(τ/(w + 2))/2^48*(w/(w + 2))*((w' + 2)*(w + 2)) := by field_simp; ring
  refine ⟨p, key, ?_⟩
  have Q : 0 < w/(w + 2) := by positivity
  have c : 2.0001*(τ/(w + 2))/2^48 ≤ 0.00001 := by
    have : τ/(w + 2) ≤ 2^10/2 := by gcongr; linarith
    rw [div_le_iff₀ (by positivity)]
    calc 2.0001*(τ/(w + 2)) ≤ 2.0001*(2^10/2) := by gcongr
      _ ≤ _ := by norm_num
  have := (abs_le.mp key).2
  have : 2.0001*(τ/(w + 2))/2^48*(w/(w + 2)) ≤ 0.00001*(w/(w + 2)) := by gcongr
  linarith

/-- The error bound of the ordinary branch, in units of `2^-48`, for `E = e^x`. -/
noncomputable def loss (ε E : ℝ) : ℝ :=
  11.14 + 2.001*((ε + (ε*E + 1.01*(2*E + 2))/(E + 2) + 6.002)/(E*(E + 2) + 2))

/-- **The ordinary branch**, from the power `e`. -/
theorem near_value {x : W} {e : DF} {E ε : ℝ} (fx : finite x) (he : Rel e E ε) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 256)
    (E0 : 1/2^26 ≤ E) (E1 : E ≤ 39000) (lo : 1/2^31 ≤ |real x|) (hi : |real x| ≤ 2^10) :
    ∃ V, Rounds V (fadd (near x (square e)).hi (near x (square e)).lo) ∧
      |V - real x*(E*(E + 2)/(E*(E + 2) + 2))| ≤ loss ε E/2^48*|real x*(E*(E + 2)/(E*(E + 2) + 2))| := by
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  obtain ⟨f2, r2⟩ := two_word
  -- The square.
  obtain ⟨τ₁, h1⟩ : ∃ t, t = (ε*E + 1.01*(2*E + 2))/(E + 2) := ⟨_, rfl⟩
  have t1 : 0 ≤ τ₁ := by rw [h1]; positivity
  have t1' : τ₁ ≤ ε + 2.02 := by
    rw [h1, div_le_iff₀ (by positivity)]
    have := mul_nonneg ε0 Ep.le
    linarith
  have p := he.addf f2 (ε1.trans (by norm_num)) (τ := τ₁)
    (by rw [r2, abs_of_pos Ep, abs_of_pos (by linarith)]; linarith)
    (by rw [r2, abs_of_pos Ep, abs_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num at E1 ⊢; linarith)
    (by rw [r2, abs_of_pos Ep, abs_of_pos (by linarith), h1, div_mul_cancel₀ _ (by positivity)]; linarith)
  rw [r2] at p
  obtain ⟨W, hW⟩ : ∃ W, W = E*(E + 2) := ⟨_, rfl⟩
  have W0 : 2*E ≤ W := by rw [hW, mul_comm]; gcongr; linarith
  have Wp : 0 < W := by linarith
  have W1 : W ≤ 39000*39002 := by rw [hW]; gcongr; linarith
  obtain ⟨τ, hτ⟩ : ∃ t, t = ε + τ₁ + 6.002 := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have τ1 : τ ≤ 2^10 := by rw [hτ]; norm_num; linarith
  have w := he.mul p (ε1.trans (by norm_num)) (by norm_num; linarith) (τ := τ)
    (by
      calc ε*τ₁ ≤ 256*(256 + 2.02) := by gcongr; linarith
        _ ≤ _ := by norm_num)
    (by rw [← hW, abs_of_pos Wp]; norm_num at E0 W0 ⊢; linarith)
    (by rw [← hW, abs_of_pos Wp]; norm_num at W1 ⊢; linarith) hτ.ge
  rw [← hW] at w ⊢
  change Rel (square e) W τ at w
  have L : loss ε E = 11.14 + 2.001*(τ/(W + 2)) := by unfold loss; rw [hτ, h1, hW]
  rw [L]
  clear L
  generalize square e = s at *
  -- The quotient.
  have we := w.err
  rw [abs_of_pos Wp] at we
  obtain ⟨V0, bal, top⟩ := balance Wp we τ0 τ1
  have we' := abs_le.mp we
  have small : τ/2^48*W ≤ 1/2^38*W := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at τ1 ⊢; linarith
  have d := (Rel.self w.ok).addf f2 (by norm_num) (τ := 2.02)
    (by rw [r2, abs_of_pos V0, abs_of_pos (by linarith)]; linarith)
    (by rw [r2, abs_of_pos V0, abs_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num at W1 small we' ⊢; linarith)
    (by rw [r2, abs_of_pos V0, abs_of_pos (by linarith)]; linarith)
  rw [r2] at d
  obtain ⟨q, -⟩ := (Rel.self w.ok).div d (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by norm_num at W1 small we' ⊢; linarith) (by rw [abs_of_pos V0]; norm_num at E0 W0 small we' ⊢; linarith)
    (by rw [abs_of_pos V0]; norm_num at W1 small we' ⊢; linarith) (τ := 9.12) (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = W/(W + 2) := ⟨_, rfl⟩
  have Qp : 0 < Q := by rw [hQ]; positivity
  have Q0 : 1/2^27 ≤ Q := by
    rw [hQ, le_div_iff₀ (by positivity)]
    norm_num at E0 W0 ⊢; linarith
  have Q1 : Q ≤ 1 := by rw [hQ, div_le_one (by positivity)]; linarith
  rw [← hQ] at bal top ⊢
  have q' : Rel (asif_df_div s (asif_df_add_f s 0x40000000#32)) Q (9.121 + 2.0001*(τ/(W + 2))) := by
    refine ⟨q.ok, ?_⟩
    have a := q.err
    rw [abs_of_pos (div_pos V0 (by linarith) : 0 < dv s/(dv s + 2))] at a
    have t := abs_sub_le (dv (asif_df_div s (asif_df_add_f s 0x40000000#32))) (dv s/(dv s + 2)) Q
    rw [abs_of_pos Qp]
    rw [show (9.121 + 2.0001*(τ/(W + 2)))/2^48*Q = 9.121/2^48*Q + 2.0001*(τ/(W + 2))/2^48*Q by ring]
    norm_num [-abs_nonneg] at a t top bal ⊢; linarith
  have share : τ/(W + 2) ≤ 2^9 := by
    rw [div_le_iff₀ (by positivity)]; norm_num at τ1 ⊢; linarith
  have xp : 0 < |real x| := lt_of_lt_of_le (by positivity) lo
  have r := q'.mulf fx (Q := real x) (ε := 0) (by rw [_root_.sub_self, abs_zero]; positivity) (by norm_num)
    (by norm_num at share ⊢; linarith) (by norm_num)
    (τ := 11.14 + 2.001*(τ/(W + 2)))
    (by
      rw [abs_mul, abs_of_pos Qp]
      calc (1:ℝ)/2^59 ≤ 1/2^27*(1/2^31) := by norm_num
        _ ≤ _ := by gcongr)
    (by
      rw [abs_mul, abs_of_pos Qp]
      calc _ ≤ (1:ℝ)*2^10 := by gcongr
        _ ≤ _ := by norm_num)
    (by have : 0 ≤ τ/(W + 2) := by positivity
        linarith)
  change Rel (near x s) (Q*real x) _ at r
  rw [mul_comm Q] at r
  have big : 0 < |real x*Q| := by rw [abs_mul, abs_of_pos Qp]; positivity
  refine ⟨dv (near x s), nearest_sum r.ok.hi r.ok.lo ?_, r.err⟩
  intro z
  have e : dv (near x s) = 0 := z
  have a := r.err
  rw [e, zero_sub, abs_neg] at a
  have : (11.14 + 2.001*(τ/(W + 2)))/2^48*|real x*Q| ≤ 1/2^10*|real x*Q| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at share ⊢; linarith
  have := a.trans this; linarith

/-! ### The arithmetic, for a tiny power -/

/-- The sum of 1 and a tiny pair `e/2`. -/
theorem half_near {e : DF} {E δ : ℝ} (he : Rel e E δ) (δ1 : δ ≤ 2^10) (E0 : 1/2^60 ≤ E) (E1 : E ≤ 2.03/2^26) :
    Rel (AsIf.Mish.half e) (1 + E/2) 0.6 := by
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  obtain ⟨h1, h2⟩ := he.hi (δ1.trans (by norm_num))
  have hl := he.lo (δ1.trans (by norm_num))
  have er := he.err
  rw [abs_of_pos Ep] at h1 h2 hl er
  obtain ⟨fh, rh⟩ := half_const
  obtain ⟨f1, r1⟩ := one_word
  obtain ⟨a1, a2⟩ := mul_real fh he.ok.hi (by
    rw [rh, abs_mul, show |(1:ℝ)/2| = 1/2 by norm_num]; norm_num [-abs_nonneg] at h2 E1 ⊢; linarith)
  obtain ⟨b1, b2⟩ := mul_real fh he.ok.lo (by
    rw [rh, abs_mul, show |(1:ℝ)/2| = 1/2 by norm_num]; norm_num [-abs_nonneg] at hl E1 ⊢; linarith)
  rw [rh, abs_mul, show |(1:ℝ)/2| = 1/2 by norm_num] at a2 b2
  have small : δ/2^48*E ≤ 1/2^38*E := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at δ1 ⊢; linarith
  unfold AsIf.Mish.half
  have na := abs_near a2
  have na' := abs_near (x := 1/2*real e.hi) (y := real (fmul 0x3f000000#32 e.hi)) (le_of_eq_of_le (abs_sub_comm _ _) a2)
  have nb := abs_near b2
  rw [abs_mul, show |(1:ℝ)/2| = 1/2 by norm_num] at na na' nb
  have de : dv e = real e.hi + real e.lo := rfl
  generalize fmul 0x3f000000#32 e.hi = a at *
  generalize fmul 0x3f000000#32 e.lo = b at *
  have A1 : |real a| ≤ 1.02/2^26 := by norm_num [-abs_nonneg] at *; linarith
  have A0 : 1/2^62 ≤ |real a| := by norm_num [-abs_nonneg] at *; linarith
  have B1 : |real b| ≤ 1/2^23*|real a| := by norm_num [-abs_nonneg] at *; linarith
  have one : |(1:ℝ)| = 1 := abs_one
  have ab := abs_le.mp A1
  have sum : 1/2 ≤ |real a + 1| := by
    rw [abs_of_pos (by norm_num at ab ⊢; linarith)]; norm_num at ab ⊢; linarith
  obtain ⟨o, t, -, t2, -, t4⟩ := addf_real (r := ⟨a, b⟩) (q := 0x3f800000#32) a1 b1 B1 f1
    (by rw [r1, one]; norm_num [-abs_nonneg] at A1 ⊢; linarith)
    (by rw [r1]; dsimp only; norm_num [-abs_nonneg] at A1 sum ⊢; linarith)
  rw [r1] at t4
  refine ⟨o, ?_⟩
  rw [abs_of_pos (by linarith : 0 < 1 + E/2)]
  generalize asif_df_add_f ⟨a, b⟩ 0x3f800000#32 = Z at *
  have dab : dv (⟨a, b⟩ : DF) = real a + real b := rfl
  rw [dab] at t4
  dsimp only at t2 t4
  have s1 := abs_le.mp t4
  have s2 := abs_le.mp a2
  have s3 := abs_le.mp b2
  have s4 := abs_le.mp er
  rw [de] at s4
  have : 0.6/2^48*1 ≤ 0.6/2^48*(1 + E/2) := by gcongr; linarith
  rw [abs_le]
  constructor <;> norm_num [-abs_nonneg] at * <;> linarith

/-- The sum `1 + e + e^2/2` for a tiny pair `e`. -/
theorem den_near {e : DF} {E δ : ℝ} (he : Rel e E δ) (_δ0 : 0 ≤ δ) (δ1 : δ ≤ 2^10) (E0 : 1/2^60 ≤ E) (E1 : E ≤ 2.03/2^26) :
    Rel (farDen e) (1 + E + E^2/2) 1.4 := by
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  obtain ⟨h1, h2⟩ := he.hi (δ1.trans (by norm_num))
  rw [abs_of_pos Ep] at h1 h2
  obtain ⟨fh, rh⟩ := half_const
  obtain ⟨f1, r1⟩ := one_word
  obtain ⟨a1, a2⟩ := mul_real fh he.ok.hi (by
    rw [rh, abs_mul, show |(1:ℝ)/2| = 1/2 by norm_num]; norm_num [-abs_nonneg] at h2 E1 ⊢; linarith)
  rw [rh] at a2
  have na := abs_near a2
  rw [abs_mul, show |(1:ℝ)/2| = 1/2 by norm_num] at na
  unfold farDen
  generalize fmul 0x3f000000#32 e.hi = a at *
  have A1 : |real a| ≤ 1.02/2^26 := by norm_num [-abs_nonneg] at *; linarith
  have P : |real a*real e.hi| ≤ 1.02/2^26*(1.01*E) := by
    rw [abs_mul]; gcongr; norm_num [-abs_nonneg] at h2 ⊢; linarith
  obtain ⟨s1, s2⟩ := mul_real a1 he.ok.hi (by norm_num [-abs_nonneg, -abs_mul] at P E1 ⊢; linarith)
  have ns := abs_near s2
  generalize fmul a e.hi = s at *
  have S1 : |real s| ≤ 1.04/2^26*E := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have S2 := abs_le.mp S1
  have sum : 0 < E + real s := by norm_num at S2 ⊢; linarith
  have t := he.add (rel_word s1) (δ1.trans (by norm_num)) (by norm_num) (τ := 2^11)
    (by rw [abs_of_pos Ep, abs_of_pos sum]; norm_num [-abs_nonneg] at S1 S2 ⊢; linarith)
    (by rw [abs_of_pos Ep]; norm_num [-abs_nonneg] at S1 E1 ⊢; linarith)
    (by
      rw [abs_of_pos Ep, abs_of_pos sum, zero_mul]
      have : δ*E ≤ 2^10*E := by gcongr
      norm_num [-abs_nonneg] at S1 S2 this ⊢; linarith)
  have u := t.addf f1 (by norm_num) (τ := 1.02)
    (by rw [r1, abs_of_pos sum, abs_of_pos (by linarith)]; linarith)
    (by rw [r1, abs_of_pos sum, abs_one]; norm_num at S2 E1 ⊢; linarith)
    (by rw [r1, abs_of_pos sum, abs_of_pos (by linarith)]; norm_num at S2 E1 ⊢; linarith)
  rw [r1] at u
  refine ⟨u.ok, ?_⟩
  have a := u.err
  rw [abs_of_pos (by linarith : 0 < E + real s + 1)] at a
  have sq : E^2/2 ≤ 1.02/2^26*E := by
    rw [show E^2/2 = E/2*E by ring]; refine mul_le_mul_of_nonneg_right ?_ Ep.le; norm_num at E1 ⊢; linarith
  have sq0 : 0 ≤ E^2/2 := by positivity
  rw [abs_of_pos (by linarith : 0 < 1 + E + E^2/2)]
  have b := abs_sub_le (dv (asif_df_add_f (asif_df_add e ⟨s, 0#32⟩) 0x3f800000#32)) (E + real s + 1) (1 + E + E^2/2)
  have c : |E + real s + 1 - (1 + E + E^2/2)| ≤ 0.35/2^48 := by
    rw [abs_le]; norm_num at S2 sq E1 ⊢; constructor <;> linarith
  norm_num [-abs_nonneg] at a b c S2 sq E1 ⊢; linarith

theorem zero_power : AsIf.Mish.half ⟨0#32, 0#32⟩ = ⟨0x3f800000#32, 0#32⟩ ∧ farDen ⟨0#32, 0#32⟩ = ⟨0x3f800000#32, 0#32⟩ := by
  have h : ∀ a b : DF, a.hi = b.hi → a.lo = b.lo → a = b := by
    intro a b h l; cases a; cases b; simp only at h l; rw [h, l]
  constructor <;> exact h _ _ (by decide +kernel) (by decide +kernel)

/-- The product of a pair and a word is normalized. -/
theorem mulf_pair {r : DF} {q : W} {V δ : ℝ} (hr : Rel r V δ) (fq : finite q) (d1 : δ ≤ 2^24) (lo : 1/2^58 ≤ |V*real q|)
    (hi : |V*real q| ≤ 2^88) : ∃ x, Alg.Pair x (asif_df_mul_f r q) := by
  obtain ⟨r1, r2⟩ := hr.hi d1
  have Q := abs_nonneg (real q)
  rw [abs_mul] at lo hi
  refine (mulf_real hr.ok fq ?_ ?_).1
  · rw [abs_mul]
    calc |real r.hi| * |real q| ≤ (1 + 1/2^22)*|V| * |real q| := by gcongr
      _ = (1 + 1/2^22)*(|V| * |real q|) := by ring
      _ ≤ (1 + 1/2^22)*2^88 := by gcongr
      _ ≤ _ := by norm_num
  · rw [abs_mul]
    calc (1:ℝ)/2^60 ≤ (1 - 1/2^22)*(1/2^58) := by norm_num
      _ ≤ (1 - 1/2^22)*(|V| * |real q|) := by gcongr
      _ = (1 - 1/2^22)*|V| * |real q| := by ring
      _ ≤ _ := by gcongr

/-- **The branch for a tiny power.** -/
theorem far_value {x : W} {v : DF} {k : W} {E B : ℝ} (fx : finite x) (I : Inline E B v k) (B0 : 0 ≤ B) (B1 : B ≤ 256)
    (hk : k.toInt < -25) (lo : 1 ≤ |real x|) (hi : |real x| ≤ 2^10) :
    ∃ V, Rounds V (asif_mc_scale_df_pow2 (far x v (smallPower v k)) k) ∧
      |V - real x*(E*(E + 2)/(E*(E + 2) + 2))| ≤ (B + 17.2)/2^48*|real x*(E*(E + 2)/(E*(E + 2) + 2))| := by
  have B2 : B ≤ 2^20 := B1.trans (by norm_num)
  obtain ⟨E0, v1, v2, v3, -⟩ := I.sizes B0 B2
  have L := I.low
  have H := I.high
  have er := I.err
  have P : (0:ℝ) < 2^k.toInt := by positivity
  have inv : (2:ℝ)^(-k.toInt)*2^k.toInt = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have P1 : (2:ℝ)^k.toInt ≤ 1/2^26 := by
    rw [show (1:ℝ)/2^26 = 2^(-26:ℤ) by norm_num [zpow_neg]]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨S, hS⟩ : ∃ S, S = E*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  have ES : E = S*2^k.toInt := by rw [hS, mul_assoc, inv, mul_one]
  rw [← hS] at L H er
  have E1 : E ≤ 2.03/2^26 := by
    rw [ES]
    calc S*(2:ℝ)^k.toInt ≤ 2.03*(1/2^26) := by gcongr; linarith
      _ = _ := by ring
  -- The two factors next to 1.
  obtain ⟨h, D⟩ : Rel (AsIf.Mish.half (smallPower v k)) (1 + E/2) 0.6 ∧ Rel (farDen (smallPower v k)) (1 + E + E^2/2) 1.4 := by
    unfold smallPower
    rw [show BitVec.sle (-55#32) k = decide (-55 ≤ k.toInt) from rfl]
    by_cases c : -55 ≤ k.toInt
    · rw [decide_eq_true c, cond_t]
      have e := scaled_near I B0 B2 (by omega) (by omega)
      have low : 1/2^60 ≤ E := by
        rw [ES]
        have : (1:ℝ)/2^55 ≤ 2^k.toInt := by
          rw [show (1:ℝ)/2^55 = 2^(-55:ℤ) by norm_num [zpow_neg]]; exact zpow_le_zpow_right₀ (by norm_num) c
        calc (1:ℝ)/2^60 ≤ 0.98*(1/2^55) := by norm_num
          _ ≤ _ := by gcongr
      exact ⟨half_near e (by norm_num; linarith) low E1, den_near e (by positivity) (by norm_num; linarith) low E1⟩
    · rw [decide_eq_false c, cond_f, zero_power.1, zero_power.2]
      have top : E ≤ 2.03/2^56 := by
        rw [ES]
        have : (2:ℝ)^k.toInt ≤ 1/2^56 := by
          rw [show (1:ℝ)/2^56 = 2^(-56:ℤ) by norm_num [zpow_neg]]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        calc S*(2:ℝ)^k.toInt ≤ 2.03*(1/2^56) := by gcongr; linarith
          _ = _ := by ring
      have w := rel_word one_word.1
      have o := w.err
      rw [one_word.2, zero_div, zero_mul] at o
      have o := abs_nonpos_iff.mp o
      have sq : E^2/2 ≤ E := by
        rw [show E^2/2 = E/2*E by ring]; norm_num at top
        calc E/2*E ≤ 1*E := by gcongr; linarith
          _ = E := one_mul E
      have sq0 : 0 ≤ E^2/2 := by positivity
      have d1 : dv ⟨0x3f800000#32, 0#32⟩ = 1 := by linarith
      constructor
      · refine ⟨w.ok, ?_⟩
        rw [d1, abs_of_pos (by linarith : 0 < 1 + E/2), abs_le]
        constructor <;> norm_num at top ⊢ <;> linarith
      · refine ⟨w.ok, ?_⟩
        rw [d1, abs_of_pos (by linarith : 0 < 1 + E + E^2/2), abs_le]
        constructor <;> norm_num at top ⊢ <;> linarith
  -- The quotient.
  have Sp : 0 < S := by linarith
  have vR : Rel v S B := by
    refine ⟨⟨I.pair.hi, I.pair.lo, ?_⟩, by rw [abs_of_pos Sp]; exact er⟩
    rw [abs_of_pos (by linarith : 0 < real v.hi)]
    exact v3.trans (le_of_eq (by ring))
  have sq0 : 0 ≤ E^2/2 := by positivity
  have sq1 : E^2/2 ≤ E := by
    rw [show E^2/2 = E/2*E by ring]; norm_num at E1
    calc E/2*E ≤ 1*E := by gcongr; linarith
      _ = E := one_mul E
  have e01 : E ≤ 1/2^20 := by norm_num at E1 ⊢; linarith
  have M0 : 0 < S*(1 + E/2) := by positivity
  have M1 : 0.98 ≤ S*(1 + E/2) := by
    calc (0.98:ℝ) = 0.98*1 := by ring
      _ ≤ _ := by gcongr; linarith
  have M2 : S*(1 + E/2) ≤ 2.03 := by
    calc S*(1 + E/2) ≤ 2.02*(1 + 1/2^20/2) := by gcongr
      _ ≤ _ := by norm_num
  have n := vR.mul h (B1.trans (by norm_num)) (by norm_num) (τ := B + 6.61) (by norm_num; linarith)
    (by rw [abs_of_pos M0]; norm_num at M1 ⊢; linarith) (by rw [abs_of_pos M0]; norm_num at M2 ⊢; linarith) (by linarith)
  obtain ⟨q, -⟩ := n.div D (by norm_num; linarith) (by norm_num) (by norm_num) (by linarith)
    (by norm_num at e01 ⊢; linarith) (by rw [abs_of_pos M0]; norm_num at M1 ⊢; linarith)
    (by rw [abs_of_pos M0]; norm_num at M2 ⊢; linarith) (τ := B + 15.12) (by linarith)
  have Dp : 0 < 1 + E + E^2/2 := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = S*(1 + E/2)/(1 + E + E^2/2) := ⟨_, rfl⟩
  have Q0 : 0.97 ≤ Q := by rw [hQ, le_div_iff₀ Dp]; norm_num at e01 ⊢; linarith
  have Q1 : Q ≤ 2.03 := by rw [hQ, div_le_iff₀ Dp]; linarith
  have Qp : 0 < Q := by linarith
  rw [← hQ] at q
  have xp : 0 < |real x| := by linarith
  have size : |Q*real x| = Q*|real x| := by rw [abs_mul, abs_of_pos Qp]
  have s0 : 0.97 ≤ |Q*real x| := by
    rw [size]
    calc (0.97:ℝ) = 0.97*1 := by ring
      _ ≤ _ := by gcongr
  have s1 : |Q*real x| ≤ 2.03*2^10 := by rw [size]; gcongr
  have r := q.mulf fx (Q := real x) (ε := 0) (by rw [_root_.sub_self, abs_zero]; positivity) (by norm_num) (by norm_num; linarith)
    (by norm_num) (τ := B + 17.2) (by norm_num [-abs_nonneg, -abs_mul] at s0 ⊢; linarith)
    (by norm_num [-abs_nonneg, -abs_mul] at s1 ⊢; linarith) (by linarith)
  obtain ⟨y, pr⟩ := mulf_pair q fx (by norm_num; linarith) (by norm_num [-abs_nonneg, -abs_mul] at s0 ⊢; linarith)
    (by norm_num [-abs_nonneg, -abs_mul] at s1 ⊢; linarith)
  change Rel (far x v (smallPower v k)) (Q*real x) _ at r
  change Alg.Pair y (far x v (smallPower v k)) at pr
  generalize far x v (smallPower v k) = R at *
  obtain ⟨g1, g2⟩ := r.hi (by norm_num; linarith)
  have re := r.err
  have small : (B + 17.2)/2^48*|Q*real x| ≤ 1/2^30*|Q*real x| := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have n1 := abs_near re
  have n2 := abs_near (x := Q*real x) (y := dv R) (le_of_eq_of_le (abs_sub_comm _ _) re)
  have own := to_pair pr (by
    intro z; rw [z, abs_zero] at g1; norm_num [-abs_nonneg, -abs_mul] at g1 s0; linarith)
    (by norm_num [-abs_nonneg, -abs_mul] at g2 s1 ⊢; linarith)
  have sc := scale_rounds (t := R) (k := k) own (by change 0.1 ≤ |dv R|; norm_num [-abs_nonneg, -abs_mul] at *; linarith)
    (by change |dv R| ≤ _; norm_num [-abs_nonneg, -abs_mul] at *; linarith) I.small
  refine ⟨_, sc, ?_⟩
  change |dv R*2^k.toInt - _| ≤ _
  have e2 : real x*(E*(E + 2)/(E*(E + 2) + 2)) = Q*real x*2^k.toInt := by
    have : E*(E + 2)/(E*(E + 2) + 2) = Q*2^k.toInt := by
      rw [hQ, div_mul_eq_mul_div, div_eq_div_iff (by positivity) Dp.ne']
      have : S*(1 + E/2)*2^k.toInt = E*(1 + E/2) := by rw [mul_right_comm, ← ES]
      rw [this]; ring
    rw [this]; ring
  rw [e2, ← sub_mul, abs_mul, abs_mul (Q*real x), abs_of_pos P, ← mul_assoc]
  gcongr

/-! ### Error bounds without the exponential -/

/-- What the bounds of `e^x` give for the two parts of `loss`. -/
theorem parts_of {E c b m : ℝ} (m0 : 0 ≤ m) (hE : m ≤ E) (c0 : 0 ≤ c) (hc : 4*(m + 1) ≤ c*((m + 2)*(m*(m + 2) + 2)))
    (hc' : 4 ≤ c*((m*(m + 2) + 2) + (m + 2)*(2*m + 2))) (b0 : 0 ≤ b) (hb : 1 ≤ b*(m*(m + 2) + 2)) :
    4*(E + 1)/((E + 2)*(E*(E + 2) + 2)) ≤ c ∧ 1/(E*(E + 2) + 2) ≤ b := by
  obtain ⟨u, rfl⟩ : ∃ u, E = m + u := ⟨E - m, by ring⟩
  have u0 : 0 ≤ u := by linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have e : c*((m + u + 2)*((m + u)*(m + u + 2) + 2)) = c*((m + 2)*(m*(m + 2) + 2)) +
      c*((m*(m + 2) + 2) + (m + 2)*(2*m + 2))*u + c*((m + 2) + (2*m + 2))*u^2 + c*u^3 := by ring
    rw [e]
    have a1 := mul_le_mul_of_nonneg_right hc' u0
    have a2 : 0 ≤ c*((m + 2) + (2*m + 2))*u^2 := by positivity
    have a3 : 0 ≤ c*u^3 := by positivity
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have e : b*((m + u)*(m + u + 2) + 2) = b*(m*(m + 2) + 2) + b*((2*m + 2)*u + u^2) := by ring
    rw [e]
    have : 0 ≤ b*((2*m + 2)*u + u^2) := by positivity
    linarith

theorem loss_le {E ε a b m : ℝ} (ε0 : 0 ≤ ε) (m0 : 0 ≤ m) (hE : m ≤ E) (c0 : 0 ≤ a)
    (hc : 4*(m + 1) ≤ a*((m + 2)*(m*(m + 2) + 2))) (hc' : 4 ≤ a*((m*(m + 2) + 2) + (m + 2)*(2*m + 2))) (b0 : 0 ≤ b)
    (hb : 1 ≤ b*(m*(m + 2) + 2)) : loss ε E ≤ 11.14 + 1.0005*(a*(ε + 1.01) + 12.004*b) := by
  obtain ⟨h1, h2⟩ := parts_of m0 hE c0 hc hc' b0 hb
  have E0 : 0 ≤ E := m0.trans hE
  have e : 2.001*((ε + (ε*E + 1.01*(2*E + 2))/(E + 2) + 6.002)/(E*(E + 2) + 2)) =
      1.0005*(4*(E + 1)/((E + 2)*(E*(E + 2) + 2))*(ε + 1.01) + 12.004*(1/(E*(E + 2) + 2))) := by
    field_simp; ring
  unfold loss
  rw [e]
  gcongr

/-- The error bound of the arithmetic, in units of `2^-48`. -/
noncomputable def limit (X : ℝ) : ℝ :=
  if |X| ≤ 1/4 then 26 else if X < 0 then (if 16 < |X| then 38.5 else 35.4) + 2.16*|X| else 23.2 + 1.15*|X|

theorem loss_limit (X : ℝ) : loss (17.002 + 2.15*|X|) (exp X) ≤ limit X := by
  have A := abs_nonneg X
  have a := add_one_le_exp X
  have E0 := (exp_pos X).le
  unfold limit
  split
  · rename_i h
    have := abs_le.mp h
    refine (loss_le (a := 0.627) (b := 0.2463) (m := 3/4) (by positivity) (by norm_num) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).trans ?_
    norm_num [-abs_nonneg] at h ⊢; linarith
  · split
    · have := loss_le (ε := 17.002 + 2.15*|X|) (a := 1) (b := 1/2) (m := 0) (by positivity) le_rfl E0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      refine this.trans ?_
      split <;> norm_num [-abs_nonneg] <;> linarith
    · rename_i n
      refine (loss_le (a := 0.53334) (b := 1/5) (m := 1) (by positivity) (by norm_num) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).trans ?_
      norm_num [-abs_nonneg]; linarith

/-! ### Ordinary inputs -/

theorem exp_high {X : ℝ} (h : X ≤ 10.5) : exp X ≤ 39000 := by
  have l := ln2_bounds
  by_contra n
  have n := (not_le.mp n).le
  have p : (39000:ℝ)^4 ≤ exp X^4 := by gcongr
  have q : exp X^4 = exp (4*X) := by rw [← exp_natCast_mul]; norm_num
  have r : exp (4*X) ≤ exp (log 2*(61:ℕ)) := exp_le_exp.mpr (by push_cast; norm_num at l h ⊢; linarith [l.1])
  rw [exp_mul (log 2), exp_log (by norm_num), rpow_natCast] at r
  rw [q] at p
  norm_num at p r; linarith

theorem exp_low16 {X : ℝ} (h : -16 ≤ X) : 1/2^24 ≤ exp X := by
  have l := ln2_bounds
  have : (1:ℝ)/2^24 = exp (-(log 2*(24:ℕ))) := by
    rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
  rw [this]
  exact exp_le_exp.mpr (by push_cast; norm_num at l h ⊢; linarith [l.1])

/-- **The value of the arithmetic for `|x| ≥ 2^-31`.** -/
theorem outcome_value {x : W} (fx : finite x) (lo : 1/2^31 ≤ |real x|) (hi : |real x| ≤ 111) (top : real x ≤ 10.5) :
    ∃ V, Rounds V (outcome x) ∧ |V - real x*gate (real x)| ≤ limit (real x)/2^48*|real x*gate (real x)| := by
  have A := abs_nonneg (real x)
  have I := core_word fx (hi.trans (by norm_num))
  have B0 : 0 ≤ 17.001 + 2.15*|real x| := by positivity
  have B1 : 17.001 + 2.15*|real x| ≤ 256 := by norm_num [-abs_nonneg] at hi ⊢; linarith
  have E1 := exp_high top
  have L := I.low
  have H := I.high
  rw [gate_eq]
  unfold outcome last
  generalize (asif_exp_df_scaled ⟨x, 0#32⟩).1 = v at *
  generalize (asif_exp_df_scaled ⟨x, 0#32⟩).2 = k at *
  rw [show BitVec.sle (-25#32) k = decide (-25 ≤ k.toInt) from rfl]
  by_cases c : -25 ≤ k.toInt
  · rw [decide_eq_true c, cond_t]
    have k2 : k.toInt ≤ 70 := by
      by_contra n
      have : (2:ℝ)^(-k.toInt) ≤ 2^(-71:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := mul_le_mul E1 this (by positivity) (by norm_num)
      norm_num at this L; linarith
    have E0 : 1/2^26 ≤ exp (real x) := by
      have b : (2:ℝ)^(-k.toInt) ≤ 2^(25:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_left b (exp_pos (real x)).le
      norm_num at this L ⊢; linarith
    have e := (scaled_near I B0 (B1.trans (by norm_num)) (by omega) k2).mono (ε := 17.002 + 2.15*|real x|)
      (by norm_num; linarith)
    obtain ⟨V, N, near⟩ := near_value fx e (by positivity) (by norm_num [-abs_nonneg] at hi ⊢; linarith) E0 E1 lo
      (hi.trans (by norm_num))
    refine ⟨V, N, near.trans ?_⟩
    gcongr
    exact loss_limit _
  · rw [decide_eq_false c, cond_f]
    have far16 : real x < -16 := by
      by_contra n
      have a := exp_low16 (not_lt.mp n)
      have b : (2:ℝ)^(26:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := mul_le_mul a b (by positivity) (exp_pos _).le
      norm_num at this H; linarith
    have ab : |real x| = -real x := abs_of_neg (by linarith)
    obtain ⟨V, N, near⟩ := far_value fx I B0 B1 (by omega) (by rw [ab]; linarith) (hi.trans (by norm_num))
    refine ⟨V, N, near.trans ?_⟩
    gcongr
    unfold limit
    rw [ite_eq_right (by rw [ab]; linarith), ite_eq_left (by linarith), ite_eq_left (by rw [ab]; linarith)]
    norm_num; linarith

/-- **`2^-31 ≤ |x|` up to the ends of the range**, without the table. -/
theorem ordinary_rounds {x : W} (fx : finite x) (h1 : 0x30000000 ≤ x.toNat % 2^31) (top : real x < 10.5)
    (low : -111 < real x) (soft : x ∉ AsIf.Mish.hardWords) : Rounds (real x*gate (real x)) (outcome x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have hi : |real x| ≤ 111 := by rw [abs_le]; constructor <;> linarith
  have h2 : x.toNat % 2^31 < 0x42de0000 := by
    by_contra m
    have a : value F.n 0x42de0000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42de0000 = 111*2^149 by decide +kernel] at a
    have : 111 ≤ |real x| := by
      rw [Hypot1.abs_code, le_div_iff₀ T]; exact_mod_cast a
    rcases abs_cases (real x) with c | c <;> linarith [c.1]
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have sr := Expm1.sign_word hX
  have g54 : g ≤ 54 := by omega
  -- The span.
  obtain ⟨r, mem, rg, rlo, rhi⟩ : ∃ r ∈ AsIf.Mish.spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
    rcases lt_or_ge s 0 with n | n
    · exact coverOk_sound AsIf.Mish.spans_cover.2 h1 h2 hg (by rw [cond_t]; omega)
    · have : x.toNat % 2^31 < 0x41280000 := by
        by_contra m
        have a : value F.n 0x41280000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
        rw [show value F.n 0x41280000 = 21*2^148 by decide +kernel] at a
        have : 10.5 ≤ |real x| := by
          rw [Hypot1.abs_code, le_div_iff₀ T]
          have : ((21*2^148 : ℕ) : ℝ) ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast a
          refine le_trans ?_ this
          norm_num
        have : 0 ≤ real x := by by_contra c; have := sr.mp (not_le.mp c); omega
        rw [abs_of_nonneg this] at *; linarith
      exact coverOk_sound AsIf.Mish.spans_cover.1 h1 this hg (by rw [cond_f]; omega)
  obtain ⟨swept, points⟩ := AsIf.Mish.all_spans r mem
  have fit := List.all_eq_true.mp AsIf.Mish.spans_fit r mem
  simp only [AsIf.Mish.spanFits, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at fit
  obtain ⟨⟨⟨sound, g17⟩, hrel⟩, sides⟩ := fit
  subst rg
  have neg : r.lo < 0 ↔ real x < 0 := by
    rw [sr]
    constructor
    · intro h; have := sides.mp h; omega
    · intro h; omega
  have same : decide (r.lo < 0) = decide (real x < 0) := decide_eq_decide.mpr neg
  rw [same] at swept points hrel
  have mag : cond (decide (real x < 0)) (-real x) (real x) = |real x| := by
    by_cases c : real x < 0
    · rw [decide_eq_true c, Bool.cond_true, abs_of_neg c]
    · rw [decide_eq_false c, Bool.cond_false, abs_of_nonneg (not_lt.mp c)]
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) Z1
  have S0 := gate_pos (real x)
  have pos : 0 < |real x| *gate (real x) := by positivity
  have size : |real x*gate (real x)| = |real x| *gate (real x) := by rw [abs_mul, abs_of_pos S0]
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have ok := of_pointRange points sk rlo rhi
    rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
    have ok := ok.resolve_left (fun c => soft (List.contains_iff_mem.mp c))
    refine Silu.rounds_signed (G := fun X => X*gate X) (mish_makes _ 1 12) (AsIf.Mish.ordinaryF_sound ok) hX trivial ?_ ?_
    · cases decide (real x < 0) <;> simp
    · rwa [mag]
  obtain ⟨-, far⟩ := span_far (mish_makes _ r.n r.n) sound swept rlo rhi sk hX trivial
  rw [mag] at far
  have rel : (r.rel:ℝ)/2^80 < 1 := by
    simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
    have : (r.rel:ℝ) ≤ 2^53 := by exact_mod_cast sound.1.1.2
    rw [div_lt_one (by positivity)]
    exact this.trans_lt (by norm_num)
  have less : (r.rel:ℝ)/2^80*(|real x| *gate (real x)) < |real x*gate (real x)| := by
    rw [size]; exact mul_lt_of_lt_one_left pos rel
  have lo : 1/2^31 ≤ |real x| := by
    refine le_trans ?_ Z1
    rw [div_le_div_iff₀ (by positivity) G, one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨V, N, near⟩ := outcome_value fx lo hi top.le
  rw [size] at near
  refine Silu.rounds_of_far N (near.trans ?_) less (fun i => by rw [size]; exact far i)
  refine mul_le_mul_of_nonneg_right ?_ pos.le
  rw [hrel, div_le_div_iff₀ (by positivity) (by positivity)]
  refine scale_le ?_
  cases c : Nat.ble 26 r.g
  · have lt : r.g < 26 := by
      by_contra m
      rw [Nat.ble_eq_true_of_le (by omega)] at c; exact absurd c (by decide)
    unfold AsIf.Mish.rateOf
    rw [c, cond_f]
    have cases : r.g = 17 ∨ r.g = 18 ∨ r.g = 19 ∨ r.g = 20 ∨ r.g = 21 ∨ r.g = 22 ∨ r.g = 23 ∨ r.g = 24 ∨ r.g = 25 := by omega
    by_cases m : real x < 0
    · rw [decide_eq_true m]
      unfold limit
      rw [ite_eq_left m]
      rcases cases with c | c | c | c | c | c | c | c | c <;> rw [c] at Z2 ⊢ <;> split <;> (try split) <;>
        norm_num [AsIf.Mish.rates, -abs_nonneg] at * <;> linarith
    · have a : |real x| ≤ 10.5 := by rw [abs_of_nonneg (not_lt.mp m)]; exact top.le
      rw [decide_eq_false m]
      have g20 : 20 ≤ r.g := by
        by_contra m
        have : (2:ℝ)^23/2^19 ≤ 2^23/2^r.g := by gcongr <;> [norm_num; omega]
        have := this.trans Z1
        norm_num [-abs_nonneg] at this a; linarith
      unfold limit
      rw [ite_eq_right m]
      rcases cases with c | c | c | c | c | c | c | c | c <;> rw [c] at Z2 g20 ⊢ <;> split <;>
        norm_num [AsIf.Mish.rates, -abs_nonneg] at * <;> linarith
  · have ge : 26 ≤ r.g := Nat.le_of_ble_eq_true c
    unfold AsIf.Mish.rateOf
    rw [c, cond_t]
    have h4 : |real x| ≤ 1/4 := by
      refine Z2.trans ?_
      rw [div_le_iff₀ G]
      calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
        _ ≤ _ := by gcongr; norm_num
    unfold limit
    rw [ite_eq_left h4]; norm_num

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ AsIf.Mish.hardWords) : Rounds (real x*gate (real x)) (as_if_mishf_cr x) := by
  have ok := List.all_eq_true.mp AsIf.Mish.entries_ok x h
  unfold AsIf.Mish.hardOk at ok
  extract_lets g m s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  have hX := word_real ok.1.2 ok.1.1
  have sr := Expm1.sign_word hX
  have x0 : 0 < cond (decide (s < 0)) (-real x) (real x) := by
    have s0 : s ≠ 0 := by
      have : 0 < m := Nat.add_pos_left (by decide) _
      change cond _ _ _ ≠ 0
      cases Nat.ble (2^31) x.toNat <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    by_cases c : s < 0
    · rw [decide_eq_true c, Bool.cond_true]; linarith [sr.mpr c]
    · rw [decide_eq_false c, Bool.cond_false]
      have : 0 ≤ real x := by by_contra n; exact c (sr.mp (not_le.mp n))
      refine lt_of_le_of_ne this ?_
      intro z
      rw [← z, zero_mul] at hX
      exact s0 (by exact_mod_cast hX.symm)
  refine Silu.rounds_signed (G := fun X => X*gate X) (mish_makes _ 1 12) ok.2 hX trivial ?_ ?_
  · cases decide (s < 0) <;> simp
  · have := gate_pos (real x)
    positivity

/-! ### The ends -/

/-- **`x ≥ 10.5`**: the result is `x`. -/
theorem high_rounds {x : W} (fx : finite x) (h : 10.5 ≤ real x) : Rounds (real x*gate (real x)) x := by
  have l := ln2_bounds
  have E := exp_pos (real x)
  have e : (2:ℝ)^15 ≤ exp (real x) := by
    have : (2:ℝ)^15 = exp (log 2*(15:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
    rw [this]; apply exp_le_exp.mpr; push_cast; norm_num at h l ⊢; linarith [l.2]
  have p : 0 < real x := by linarith
  refine Hypot1.rounds_close fx ?_
  have D : 0 < exp (real x)*(exp (real x) + 2) + 2 := by positivity
  rw [show real x*gate (real x) - real x = -(real x*(2/(exp (real x)*(exp (real x) + 2) + 2))) by
    rw [gate_eq]; field_simp; ring, abs_neg, abs_mul, abs_of_pos p, abs_of_pos (by positivity), mul_comm]
  refine mul_lt_mul_of_pos_right ?_ p
  rw [div_lt_iff₀ D]
  have : (2:ℝ)^15*2^15 ≤ exp (real x)*exp (real x) := by gcongr
  norm_num at this e ⊢; linarith

/-- **`x ≤ -111`**: the result is `-0`. -/
theorem low_rounds {X : ℝ} (h : X ≤ -111) : Rounds (X*gate X) 0x80000000#32 := by
  have l := ln2_bounds
  have p := gate_pos X
  refine .inr ⟨mul_neg_of_neg_of_pos (by linarith) p, by decide, ?_⟩
  rw [show (0x80000000#32 : W) &&& 0x7fffffff#32 = 0#32 by decide]
  refine AsIfReal.nearest_zero ?_
  have E := exp_pos X
  have E1 : exp X ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have s : gate X ≤ 2*exp X := by
    rw [gate_eq, div_le_iff₀ (by positivity)]
    have : 0 ≤ exp X*(1 - exp X) := mul_nonneg E.le (by linarith)
    have : 0 ≤ exp X*(exp X*(exp X + 2)) := by positivity
    linarith
  have a := add_one_le_exp (-X/111 - 1)
  have b : exp (-X/111 - 1)*exp X ≤ exp (-111) := by
    rw [← exp_add]; apply exp_le_exp.mpr; linarith
  have c : 222*exp (-111) ≤ 1/2^150 := by
    have e7 : (222:ℝ) ≤ exp (log 2*(8:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]; norm_num
    have : (1:ℝ)/2^150 = exp (-(log 2*(150:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]
    calc 222*exp (-111) ≤ exp (log 2*(8:ℕ))*exp (-111) := by gcongr
      _ ≤ _ := by rw [← exp_add]; apply exp_le_exp.mpr; push_cast; linarith [l.2]
  calc -(X*gate X) = -X*gate X := by ring
    _ ≤ -X*(2*exp X) := by gcongr; linarith
    _ = 222*((-X/111 - 1 + 1)*exp X) := by ring
    _ ≤ 222*(exp (-X/111 - 1)*exp X) := by gcongr
    _ ≤ 222*exp (-111) := by gcongr
    _ ≤ _ := c

/-- `3/5` of a word is far from every midpoint: `6*v` is even in units in which `5*mid i` is odd. -/
theorem fifths_far {w : W} (fw : finite w) (i : ℕ) (w0 : 0 < (val w).natAbs) :
    (6*(val w).natAbs : ℤ) < 2^28*|6*(val w).natAbs - 5*(mid i : ℤ)| := by
  obtain ⟨m, s, e, m1, -, -⟩ := mantissa fw
  obtain ⟨M, E, e', M1, -, M2⟩ := mid_spec i
  rw [e] at w0 ⊢
  rw [e']
  rcases Nat.le_total E s with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, s = E + d := ⟨s - E, by omega⟩
    have P : (0:ℤ) < 2^E := by positivity
    obtain ⟨A, hA⟩ : ∃ A : ℕ, A = m*2^d := ⟨_, rfl⟩
    have e1 : (6*((m*2^(E + d) : ℕ) : ℤ)) = 6*A*2^E := by rw [hA, pow_add]; push_cast; ring
    have e2 : 5*(((2*M + 1)*2^E : ℕ) : ℤ) = 5*(2*M + 1)*2^E := by push_cast; ring
    rw [e1, e2, ← sub_mul, abs_mul, abs_of_pos P, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ P
    rcases abs_cases (6*(A:ℤ) - 5*(2*M + 1)) with c | c <;> omega
  · by_cases E0 : E = 0
    · -- Then `s = 0` too.
      have s0 : s = 0 := by omega
      subst E0 s0
      push_cast
      simp only [mul_one]
      rcases abs_cases (6*(m:ℤ) - 5*(2*M + 1)) with c | c <;> omega
    · have M2 := M2.resolve_left E0
      rcases Nat.eq_or_lt_of_le h with rfl | h
      · have P : (0:ℤ) < 2^s := by positivity
        have e1 : (6*((m*2^s : ℕ) : ℤ)) = 6*m*2^s := by push_cast; ring
        have e2 : 5*(((2*M + 1)*2^s : ℕ) : ℤ) = 5*(2*M + 1)*2^s := by push_cast; ring
        rw [e1, e2, ← sub_mul, abs_mul, abs_of_pos P, ← mul_assoc]
        refine mul_lt_mul_of_pos_right ?_ P
        rcases abs_cases (6*(m:ℤ) - 5*(2*M + 1)) with c | c <;> omega
      · obtain ⟨d, rfl⟩ : ∃ d, E = s + (d + 1) := ⟨E - s - 1, by omega⟩
        have P : (0:ℤ) < 2^s := by positivity
        have d1 : 1 ≤ 2^d := Nat.one_le_two_pow
        obtain ⟨A, hA⟩ : ∃ A : ℕ, A = (2*M + 1)*2^d := ⟨_, rfl⟩
        have A1 : 2*M + 1 ≤ A := by rw [hA]; exact Nat.le_mul_of_pos_right _ (by omega)
        have e1 : (6*((m*2^s : ℕ) : ℤ)) = 6*m*2^s := by push_cast; ring
        have e2 : 5*(((2*M + 1)*2^(s + (d + 1)) : ℕ) : ℤ) = 10*A*2^s := by
          rw [hA, pow_add, pow_succ]; push_cast; ring
        rw [e1, e2, ← sub_mul, abs_mul, abs_of_pos P, ← mul_assoc]
        refine mul_lt_mul_of_pos_right ?_ P
        rcases abs_cases (6*(m:ℤ) - 10*A) with c | c <;> omega

/-- `tanh(log(1 + e^X))` near 0. -/
theorem gate_near {X : ℝ} (h : |X| ≤ 1/2^10) : |gate X - 3/5| ≤ 0.35*|X| := by
  have b := abs_le.mp h
  have e := abs_exp_sub_one_sub_id_le (x := X) (h.trans (by norm_num))
  have A := abs_nonneg X
  have sq : X^2 ≤ 1/2^10*|X| := by rw [← sq_abs, pow_two]; gcongr
  have e1 : |exp X - 1| ≤ 1.001*|X| := by
    have := abs_add_le (exp X - 1 - X) X
    rw [sub_add_cancel] at this
    norm_num [-abs_nonneg] at sq ⊢; linarith
  have e2 := abs_le.mp e1
  have E0 : 0.998 ≤ exp X := by norm_num [-abs_nonneg] at h e2 ⊢; linarith
  have E1 : exp X ≤ 1.002 := by norm_num [-abs_nonneg] at h e2 ⊢; linarith
  rw [gate_eq]
  have D : 0 < exp X*(exp X + 2) + 2 := by positivity
  have D1 : 4.98 ≤ exp X*(exp X + 2) + 2 := by
    have : 0.998*(0.998 + 2) ≤ exp X*(exp X + 2) := by gcongr
    norm_num at this ⊢; linarith
  rw [show exp X*(exp X + 2)/(exp X*(exp X + 2) + 2) - 3/5 =
    2/5*((exp X - 1)*(exp X + 3))/(exp X*(exp X + 2) + 2) by field_simp; ring, abs_div, abs_of_pos D, div_le_iff₀ D,
    abs_mul, abs_mul, abs_of_pos (by linarith : 0 < exp X + 3), show |(2:ℝ)/5| = 2/5 by norm_num]
  calc 2/5*(|exp X - 1| *(exp X + 3)) ≤ 2/5*(1.001*|X| *(1.002 + 3)) := by gcongr
    _ ≤ 0.35*|X| *4.98 := by norm_num; linarith
    _ ≤ _ := by gcongr

theorem slope_near : Ok AsIf.Mish.slope ∧ |dv AsIf.Mish.slope - 3/5| ≤ 1/2^51 ∧ 0.59 ≤ real AsIf.Mish.slope.hi ∧ real AsIf.Mish.slope.hi ≤ 0.61 := by
  have a : real 0x3f19999a#32 = 10066330/2^24 := (real_const (q := 10066330/2^24) (by decide +kernel)).trans (by norm_num)
  have b : real 0xb2cccccd#32 = -(13421773/2^49) := (real_const (q := -(13421773/2^49)) (by decide +kernel)).trans (by norm_num)
  refine ⟨⟨by unfold finite AsIf.Mish.slope; decide, by unfold finite AsIf.Mish.slope; decide, ?_⟩, ?_, ?_, ?_⟩
  · unfold AsIf.Mish.slope; rw [a, b]; norm_num [abs_of_pos]
  · unfold dv AsIf.Mish.slope; rw [a, b]; rw [abs_le]; constructor <;> norm_num
  · unfold AsIf.Mish.slope; rw [a]; norm_num
  · unfold AsIf.Mish.slope; rw [a]; norm_num

/-- **`|x| < 2^-31`**, subnormals included: `3*x/5` decides. -/
theorem tiny_rounds {x : W} (n0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x30000000) :
    Rounds (real x*gate (real x)) (tiny x) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have T : (0:ℝ) < 2^149 := by positivity
  have mg : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  have code := Hypot1.abs_code x
  have v0 : 0 < (val x).natAbs := by
    rw [(val_code x).1]
    have := value_le (i := 1) (j := x.toNat % 2^31) |>.mpr (by omega)
    have : 0 < value F.n 1 := by decide +kernel
    omega
  have absx : |real x| = ((val x).natAbs : ℝ)/2^149 := by rw [(val_code x).1]; exact code
  have xp : 0 < |real x| := by rw [absx]; have : (0:ℝ) < (val x).natAbs := by exact_mod_cast v0
                               positivity
  have x31 : |real x| ≤ 1/2^31 := by
    rw [code, div_le_div_iff₀ T (by positivity)]
    have : value F.n (x.toNat % 2^31) ≤ value F.n 0x30000000 := value_le.mpr (by omega)
    rw [show value F.n 0x30000000 = 2^118 by decide +kernel] at this
    have : (value F.n (x.toNat % 2^31) : ℝ) ≤ ((2^118 : ℕ) : ℝ) := by exact_mod_cast this
    calc (value F.n (x.toNat % 2^31) : ℝ)*2^31 ≤ ((2^118 : ℕ) : ℝ)*2^31 := by gcongr
      _ = 1*2^149 := by push_cast; norm_num
  -- The scaled argument.
  obtain ⟨M, K, m1, m2, k26, k149, q, k, v⟩ := AsIf.Sincos.split_spec (ax := x &&& 0x7fffffff#32) (by omega) (by omega)
  rw [mg] at v
  have mR : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  unfold tiny
  obtain ⟨fq, vq⟩ := AsIf.Sincos.val_one q m1 m2
  generalize (AsIf.Sincos.splitOf (x &&& 0x7fffffff#32)).1 = u at *
  generalize (AsIf.Sincos.splitOf (x &&& 0x7fffffff#32)).2 = j at *
  have ru : real u = M/2^23 := by
    unfold real
    rw [vq, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    field_simp
  have u1 : 1 ≤ real u := by rw [ru, le_div_iff₀ (by positivity)]; linarith
  have u2 : real u ≤ 2 := by rw [ru, div_le_iff₀ (by positivity)]; norm_num at mR' ⊢; linarith
  have ax : |real x| = real u*2^(-(K:ℤ)) := by
    rw [code, ru, zpow_neg, zpow_natCast]
    have v' : (value F.n (x.toNat % 2^31) : ℝ)*2^K = M*2^126 := by exact_mod_cast v
    rw [← div_eq_mul_inv, div_div, div_eq_div_iff (by positivity) (by positivity)]
    calc (value F.n (x.toNat % 2^31) : ℝ)*(2^23*2^K) = (value F.n (x.toNat % 2^31) : ℝ)*2^K*2^23 := by ring
      _ = (M:ℝ)*2^149 := by rw [v']; ring
  -- The product.
  obtain ⟨os, sn, s1, s2⟩ := slope_near
  have m : |real AsIf.Mish.slope.hi*real u| = real AsIf.Mish.slope.hi*real u := abs_of_pos (by positivity)
  have b1 : 0.59*1 ≤ real AsIf.Mish.slope.hi*real u := by gcongr
  have b2 : real AsIf.Mish.slope.hi*real u ≤ 0.61*2 := by gcongr
  obtain ⟨⟨y, pair⟩, d1, d2⟩ := mulf_real os fq (by rw [m]; norm_num at b2 ⊢; linarith) (by rw [m]; norm_num at b1 ⊢; linarith)
  rw [m] at d1 d2
  have near : |dv (asif_df_mul_f AsIf.Mish.slope u) - 3/5*real u| ≤ 1/2^45*(3/5*real u) := by
    have a := abs_add_le (dv (asif_df_mul_f AsIf.Mish.slope u) - dv AsIf.Mish.slope*real u) ((dv AsIf.Mish.slope - 3/5)*real u)
    rw [show dv (asif_df_mul_f AsIf.Mish.slope u) - dv AsIf.Mish.slope*real u + (dv AsIf.Mish.slope - 3/5)*real u = dv (asif_df_mul_f AsIf.Mish.slope u) - 3/5*real u by ring,
      abs_mul (dv AsIf.Mish.slope - 3/5), abs_of_pos (by linarith : 0 < real u)] at a
    have c : |dv AsIf.Mish.slope - 3/5| *real u ≤ 1/2^51*real u := by gcongr
    norm_num [-abs_nonneg] at a c d2 b2 ⊢; linarith
  generalize asif_df_mul_f AsIf.Mish.slope u = P at *
  have n1 := abs_le.mp near
  have h1 := abs_le.mp d1
  have own := to_pair pair (by intro z; rw [z] at h1; norm_num at h1 b1 b2; linarith) (by
    rw [abs_le]; norm_num at h1 b1 b2 ⊢; constructor <;> linarith)
  have low : 0.5 ≤ dv P := by norm_num at n1 ⊢; linarith
  have high : dv P ≤ 1.3 := by norm_num at n1 ⊢; linarith
  have sc := scale_rounds (t := P) (k := j) own (by change 0.1 ≤ |dv P|; rw [abs_of_pos (by linarith : 0 < dv P)]; linarith)
    (by change |dv P| ≤ _; rw [abs_of_pos (by linarith : 0 < dv P)]; norm_num; linarith) (by omega)
  rw [k] at sc
  change Rounds (dv P*2^(-(K:ℤ))) _ at sc
  have Kp : (0:ℝ) < 2^(-(K:ℤ)) := by positivity
  have N : Nearest (dv P*2^(-(K:ℤ))) (asif_mc_scale_df_pow2 P j) := by
    rcases sc with c | c
    · exact c.2
    · have : 0 < dv P*2^(-(K:ℤ)) := by positivity
      linarith [c.1]
  -- The function.
  have gn := gate_near (x31.trans (by norm_num))
  have g0 := gate_pos (real x)
  have hY : 0 < |real x| *gate (real x) := by positivity
  have far (i : ℕ) : 3/5*|real x| *(1/2^28) < |3/5*|real x| - cut i| := by
    have f := fifths_far fx i v0
    have f : ((6*(val x).natAbs : ℤ) : ℝ) < ((2^28*|6*(val x).natAbs - 5*(mid i : ℤ)| : ℤ) : ℝ) := by exact_mod_cast f
    rw [absx]
    generalize (val x).natAbs = N at f ⊢
    push_cast at f
    have e : 3/5*((N : ℝ)/2^149) - cut i = (6*(N : ℝ) - 5*(mid i : ℝ))/(5*2^150) := by
      unfold cut; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 5*2^150), lt_div_iff₀ (by positivity)]
    calc 3/5*((N : ℝ)/2^149)*(1/2^28)*(5*2^150) = 6*(N : ℝ)/2^28 := by field_simp; ring
      _ < _ := by rw [div_lt_iff₀ (by positivity)]; linarith
  have dev : |3/5*|real x| - |real x| *gate (real x)| ≤ 1/2^32*|real x| := by
    rw [show 3/5*|real x| - |real x| *gate (real x) = -(|real x| *(gate (real x) - 3/5)) by ring, abs_neg, abs_mul, abs_abs]
    calc |real x| *|gate (real x) - 3/5| ≤ |real x| *(0.35*|real x|) := by gcongr
      _ ≤ |real x| *(0.35*(1/2^31)) := by gcongr
      _ ≤ _ := by norm_num; linarith
  have dev2 : |dv P*2^(-(K:ℤ)) - 3/5*(|real x|)| ≤ 1/2^45*|real x| := by
    rw [ax, show dv P*2^(-(K:ℤ)) - 3/5*(real u*2^(-(K:ℤ))) = (dv P - 3/5*real u)*2^(-(K:ℤ)) by ring, abs_mul, abs_of_pos Kp,
      ← mul_assoc]
    gcongr
    exact near.trans (by linarith)
  have M' : Nearest (|real x| *gate (real x)) (asif_mc_scale_df_pow2 P j) := by
    refine nearest_of_far N (δ := 1/2^31*|real x|) ?_ fun i => ?_
    · have := abs_sub_le (dv P*2^(-(K:ℤ))) (3/5*|real x|) (|real x| *gate (real x))
      norm_num [-abs_nonneg, -abs_mul] at this dev dev2 ⊢; linarith
    · have a := far i
      have b := abs_sub_le (3/5*|real x|) (|real x| *gate (real x)) (cut i)
      norm_num [-abs_nonneg, -abs_mul] at a b dev ⊢; linarith
  exact AsIfReal.Hyp.signed_rounds (f := fun X => X*gate (real x)) (fun X => by ring) hY M'

theorem ends_real : finite 0x41280000#32 ∧ real 0x41280000#32 = 10.5 ∧ finite (fneg 0x42de0000#32) ∧
    real (fneg 0x42de0000#32) = -111 :=
  ⟨by unfold finite; decide, (real_const (q := 21/2) (by decide +kernel)).trans (by norm_num),
    by unfold finite; decide, (real_const (q := -111) (by decide +kernel)).trans (by norm_num)⟩

end AsIfReal.Mish

namespace AsIfReal
open AsIf AsIf.Mish AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- **`as_if_mishf_cr` is correctly rounded.** For every finite input other than a zero, subnormals included, the result
is the binary32 number nearest to `x*tanh(log(1 + e^x))`, ties to even, with the sign of the exact value and with gradual
underflow. A zero gives itself, with its sign. -/
theorem mishf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_mishf_cr x = x) ∨ Rounds (real x*tanh (log (1 + exp (real x)))) (as_if_mishf_cr x) := by
  have f := AsIf.Exp.fields fx
  obtain ⟨f1, r1, f2, r2⟩ := AsIfReal.Mish.ends_real
  by_cases zero : x.toNat % 2^31 = 0
  · left
    refine ⟨?_, by rw [unfolded, AsIf.Mish.of_zero zero]⟩
    have c := (val_code x).1
    rw [zero, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
    unfold real; rw [c]; simp
  right
  change Rounds (real x*AsIfReal.Mish.gate (real x)) _
  by_cases hard : x ∈ AsIf.Mish.hardWords
  · exact AsIfReal.Mish.hard_rounds hard
  rw [unfolded]
  by_cases hi : 10.5 ≤ real x
  · rw [AsIf.Mish.of_high (by omega) zero (by rw [Sigmoid1.fle_real f1 fx, r1]; exact decide_eq_true hi)]
    exact AsIfReal.Mish.high_rounds fx hi
  have hi' : fle 0x41280000#32 x = false := by rw [Sigmoid1.fle_real f1 fx, r1]; exact decide_eq_false hi
  by_cases lo : real x ≤ -111
  · rw [AsIf.Mish.of_low (by omega) zero hi' (by rw [Sigmoid1.fle_real fx f2, r2]; exact decide_eq_true lo)]
    exact AsIfReal.Mish.low_rounds lo
  have lo' : fle x (fneg 0x42de0000#32) = false := by rw [Sigmoid1.fle_real fx f2, r2]; exact decide_eq_false lo
  rw [AsIf.Mish.of_number (by omega) zero hi' lo' hard]
  by_cases t : x.toNat % 2^31 < 0x30000000
  · rw [decide_eq_true t, cond_t]; exact AsIfReal.Mish.tiny_rounds zero t
  · rw [decide_eq_false t, cond_f]
    exact AsIfReal.Mish.ordinary_rounds fx (by omega) (not_le.mp hi) (not_le.mp lo) hard

/-- The remaining inputs: `+inf` gives itself, `-inf` gives `-0`, and a NaN gives a NaN. -/
theorem mishf_special : as_if_mishf_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_mishf_cr 0xff800000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_mishf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, fun x h => ?_⟩
  rw [unfolded, AsIf.Mish.of_nan h]
  exact Hypot1.nan_add h

end AsIfReal
