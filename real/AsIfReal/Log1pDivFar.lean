import AsIfReal.Log1pDivMakes
import AsIfReal.CloglogLog
import AsIfReal.LgammaLog
import AsIfReal.TgammaPairs

/-! `as_if_log1p_div_xf_cr` beyond 1/4 and below `2^57`: the logarithm of the exact pair `1 + x`, divided by `x`. -/

namespace AsIfReal.Log1pDiv
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Softsign
open AsIfReal.Softplus (Rel rel_word)
open AsIf.Log1pDiv

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : W}

/-- The logarithm of the C code. -/
def logOf (x : W) : DF := asif_lgamma_log_df_pos (asif_df_2sum 0x3f800000#32 x)

/-- `1 + x` is an exact pair. -/
theorem plus_rel (fx : finite x) (hi : |real x| ≤ 2^57) : Rel (asif_df_2sum 0x3f800000#32 x) (1 + real x) 0 := by
  have one : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 := Sigmoid1.one_word
  obtain ⟨o, e⟩ := two_real one.1 fx (by rw [one.2, abs_one]; norm_num at hi ⊢; linarith)
  exact ⟨o, by rw [e, one.2]; simp⟩

/-- A word as a divisor. -/
theorem word_pair (fx : finite x) : Ok (⟨x, 0x00000000#32⟩ : DF) ∧ dv (⟨x, 0x00000000#32⟩ : DF) = real x := by
  have h := rel_word fx
  refine ⟨h.ok, ?_⟩
  have := h.err
  rw [zero_div, zero_mul] at this
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))

/-- **The quotient** of a logarithm with the error `K` in units of `2^-48`. -/
theorem quotient_near (fx : finite x) (x1 : -1 < real x) (lo : 1/2^2 ≤ |real x|) (hi : |real x| ≤ 2^57)
    (o : Ok (logOf x)) {K ρ : ℝ} (K1 : K ≤ 2^16) (near : |dv (logOf x) - log (1 + real x)| ≤ K/2^48)
    (l0 : 1/2^3 ≤ |log (1 + real x)|) (l1 : |log (1 + real x)| ≤ 2^10)
    (half : 2^56 ≤ |real x| → 1 ≤ |log (1 + real x)|)
    (hρ : K + 7.11*|log (1 + real x)| ≤ ρ*|log (1 + real x)|) :
    Ok (far x) ∧ 0 < dv (far x) ∧ |dv (far x) - quot (real x)| ≤ ρ/2^48*quot (real x) := by
  have X0 : real x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) lo)
  have Q0 := quot_pos x1 X0
  have K0 : 0 ≤ K/2^48 := (abs_nonneg _).trans near
  have K2 : K/2^48 ≤ 1/2^32 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at K1 ⊢; linarith
  obtain ⟨h1, h2, -⟩ := Rsqrt1p.ok_parts o
  obtain ⟨od, ed⟩ := word_pair fx
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = log (1 + real x) := ⟨_, rfl⟩
  have Qℓ : |real x| *quot (real x) = |ℓ| := by
    rw [← abs_of_pos Q0, ← abs_mul]; congr 1; unfold quot; rw [hℓ]; field_simp
  rw [← hℓ] at near l0 l1 half hρ
  have near' := near
  have t1 := abs_abs_sub_abs_le_abs_sub (dv (logOf x)) ℓ
  have t1 := abs_le.mp (t1.trans near)
  obtain ⟨t1, t2⟩ := t1
  have d0 := abs_nonneg (dv (logOf x))
  have key : Ok (far x) ∧ |real x*dv (far x) - dv (logOf x)| ≤ (7/2^48 + 1/2^53)*|real (logOf x).hi| := by
    by_cases c : |real x| ≤ 2^56
    · have r := div_any (r := logOf x) (d := ⟨x, 0x00000000#32⟩) o od (by dsimp only; exact le_trans (by norm_num) lo) c
        (by norm_num [-abs_nonneg] at h2 t1 K2 l0 ⊢; linarith) (by norm_num [-abs_nonneg] at h1 t2 K2 l1 ⊢; linarith)
      rw [ed] at r
      exact ⟨r.1, r.2.2⟩
    · have l0 := half (not_le.mp c).le
      have r := Tgamma.div_full (r := logOf x) (d := ⟨x, 0x00000000#32⟩) o od (by dsimp only; exact le_trans (by norm_num) lo)
        (hi.trans (by norm_num)) (by norm_num [-abs_nonneg] at h2 t1 K2 l0 ⊢; linarith) (by norm_num [-abs_nonneg] at h1 t2 K2 l1 ⊢; linarith)
      rw [ed] at r
      exact ⟨r.1, r.2.2⟩
  suffices gen : ∀ ρ, K + 7.11*|ℓ| ≤ ρ*|ℓ| → |dv (far x) - quot (real x)| ≤ ρ/2^48*quot (real x) by
    have a := (abs_le.mp (gen (2^20) (by norm_num [-abs_nonneg] at K1 l0 ⊢; linarith))).1
    exact ⟨key.1, by norm_num at a; linarith, gen ρ hρ⟩
  intro ρ hρ
  refine quot_near X0 ?_
  rw [← hℓ, mul_assoc, mul_comm (quot _), Qℓ]
  have s := abs_sub_le (real x*dv (far x)) (dv (logOf x)) ℓ
  have b : (7/2^48 + 1/2^53)*|real (logOf x).hi| ≤ (7/2^48 + 1/2^53)*((1 + 1/2^23)*(|ℓ| + 1/2^32)) := by
    gcongr
    refine h1.trans ?_
    gcongr; linarith
  refine s.trans ((add_le_add (key.2.trans b) near).trans ?_)
  rw [div_mul_eq_mul_div]
  refine le_trans ?_ (div_le_div_of_nonneg_right hρ (by positivity))
  rw [add_div]
  have : (7/2^48 + 1/2^53)*((1 + 1/2^23)*(|ℓ| + 1/2^32)) ≤ 7.11*|ℓ|/2^48 := by
    rw [le_div_iff₀ (by positivity)]
    norm_num [-abs_nonneg] at l0 ⊢; linarith
  linarith

/-! ### The logarithm -/

/-- Below -1/4. -/
theorem minus_log (fx : finite x) {k : ℕ} (k1 : k ≤ 60) (lo : 1.001/2^k ≤ 1 + real x) (hi : real x ≤ -(1/2^2)) :
    Ok (logOf x) ∧ |dv (logOf x) - log (1 + real x)| ≤ (7.5*(1 + k) + 6.06)/2^48 := by
  have p : (0:ℝ) < 1.001/2^k := by positivity
  have R := plus_rel fx (by rw [abs_of_neg (by norm_num at hi; linarith)]; norm_num; linarith)
  obtain ⟨-, -, o, e⟩ := Logit.ln_rel R le_rfl (by norm_num) k1 lo (by norm_num at hi ⊢; linarith)
  rw [mul_zero, add_zero] at e
  refine ⟨o ?_, e⟩
  have a : 1/4 ≤ -log (1 + real x) := by
    have := log_le_sub_one_of_pos (p.trans_le lo); norm_num at hi; linarith
  have c : (7.5*(1 + (k:ℝ)) + 6.06)/2^48 ≤ 1/2^30 := by
    have : (k:ℝ) ≤ 60 := by exact_mod_cast k1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have := (abs_le.mp e).2
  change 1/2^8 ≤ |dv (logOf x)|
  rw [abs_of_neg (by change dv (logOf x) - _ ≤ _ at this; norm_num at this c ⊢; linarith)]
  change dv (logOf x) - _ ≤ _ at this; norm_num at this c ⊢; linarith

/-- From 1/4 to 8. -/
theorem plus_log (fx : finite x) {j : ℕ} (j1 : 1 ≤ j) (j5 : j ≤ 5) (lo : 1/2^2 ≤ real x) (hi : 1 + real x ≤ 0.999*2^j) :
    Ok (logOf x) ∧ |dv (logOf x) - log (1 + real x)| ≤ (7.5*j + 6.16)/2^48 := by
  have P : (2:ℝ)^j ≤ 2^5 := pow_le_pow_right₀ (by norm_num) j5
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) lo
  have R := plus_rel fx (by rw [abs_of_pos x0]; norm_num at P ⊢; linarith)
  obtain ⟨-, -, o, e⟩ := Cloglog.ln_any R le_rfl (by norm_num) (k := 0) (by norm_num) (by norm_num at lo ⊢; linarith) hi j5 (by omega) le_rfl
  rw [mul_zero, add_zero] at e
  refine ⟨o ?_, e⟩
  have a : 1/8 ≤ log (1 + real x) := by
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + real x by linarith)
    have : (1 + real x)⁻¹ ≤ 7/8 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num at lo ⊢; linarith
    linarith
  have c : (7.5*(j:ℝ) + 6.16)/2^48 ≤ 1/2^30 := by
    have : (j:ℝ) ≤ 5 := by exact_mod_cast j5
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have := (abs_le.mp e).1
  change 1/2^8 ≤ |dv (logOf x)|
  change _ ≤ dv (logOf x) - _ at this
  rw [abs_of_pos (by norm_num at this c ⊢; linarith)]
  norm_num at this c ⊢; linarith

/-- From 8 on. -/
theorem large_log (fx : finite x) (lo : 8 ≤ real x) (hi : real x ≤ 2^57) :
    Ok (logOf x) ∧ |dv (logOf x) - log (1 + real x)| ≤ (10.83*log (1 + real x) + 13.67)/2^48 := by
  have R := plus_rel fx (by rw [abs_of_pos (by linarith)]; exact hi)
  have := Lgamma.ln_large R le_rfl (by norm_num) (by norm_num; linarith) (by norm_num at hi ⊢; linarith)
  rw [mul_zero, add_zero] at this
  exact this

end AsIfReal.Log1pDiv
