import AsIfReal.Log1pDivMakes
import AsIfReal.Asinh
import AsIfReal.Exprel
import AsIfReal.E1Big

/-! `as_if_log1p_div_xf_cr` from `2^57` on: `log x` for `x = s*2^k`, divided by `s`, and the exponent at the end. -/

namespace AsIfReal.Log1pDiv
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Softsign
open AsIfReal.Softplus (Rel rel_word)
open AsIf.Log1pDiv

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : W}

/-- The significand and the exponent. -/
theorem parts {k m : ℕ} (k0 : 1 ≤ k) (k1 : k < 128) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (code : x.toNat = (k+126)*2^23 + m) :
    (sigOf x).toNat = (0+127)*2^23 + (m-2^23) ∧ expOf x = BitVec.ofNat 32 k ∧ (-(expOf x)).toInt = -(k:ℤ) ∧
      finite (sigOf x) ∧ real (sigOf x) = (m:ℝ)/2^23 ∧ real x = (m:ℝ)/2^23*2^k := by
  have mag : (x &&& 0x7fffffff#32).toNat = (k+126)*2^23 + m := by rw [mag_eq]; omega
  have s : (sigOf x).toNat = (0+127)*2^23 + (m-2^23) := by
    unfold sigOf
    generalize x &&& 0x7fffffff#32 = a at *
    rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (127#32 <<< 23 : W).toNat = 2^23*127 by decide, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
    omega
  have e : expOf x = BitVec.ofNat 32 k := by
    unfold expOf
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, mag, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have fs : finite (sigOf x) := by unfold finite; rw [F_sign, F_inf]; omega
  have T : (0:ℝ) < 2^149 := by positivity
  refine ⟨s, e, ?_, fs, ?_, ?_⟩
  · rw [e]; interval_cases k <;> decide
  · obtain ⟨a, b, -⟩ := val_code (sigOf x)
    have b := b (by omega)
    rw [value_fields (by omega), show (sigOf x).toNat % 2^31/2^23 - 1 = 126 by omega,
      show 2^23 + (sigOf x).toNat % 2^31 % 2^23 = m by omega] at a
    have v : val (sigOf x) = (m:ℤ)*2^126 := by
      have : ((m*2^126 : ℕ) : ℤ) = (m:ℤ)*2^126 := by push_cast; rfl
      rw [← this]; clear this; revert a b; generalize m*2^126 = z; intro a b; omega
    unfold real
    rw [v, div_eq_div_iff (by positivity) (by positivity), Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, mul_assoc, ← pow_add]
  · obtain ⟨a, b, -⟩ := val_code x
    have b := b (by omega)
    rw [value_fields (by omega), show x.toNat % 2^31/2^23 - 1 = k + 126 by omega, show 2^23 + x.toNat % 2^31 % 2^23 = m by omega] at a
    have v : val x = (m:ℤ)*2^(k+126) := by
      have : ((m*2^(k+126) : ℕ) : ℤ) = (m:ℤ)*2^(k+126) := by push_cast; rfl
      rw [← this]; clear this; revert a b; generalize m*2^(k+126) = z; intro a b; omega
    unfold real
    rw [v, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity),
      mul_assoc, mul_assoc, ← pow_add, ← pow_add]

set_option maxHeartbeats 1000000 in
/-- **The result from `2^57` on**: a number near the function that is rounded once. -/
theorem big_near {k m : ℕ} (k0 : 57 ≤ k) (k1 : k < 128) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (code : x.toNat = (k+126)*2^23 + m)
    {ρ : ℝ} (hρ : 18*(k:ℝ) + 34 ≤ ρ*k) :
    ∃ V, Nearest V (asif_mc_scale_df_pow2 (big x) (-(expOf x))) ∧ |V - quot (real x)| ≤ ρ/2^48*quot (real x) := by
  obtain ⟨c, e, ei, fs, rs, rx⟩ := parts (by omega) k1 m1 m2 code
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have M1 : (m:ℝ) < 2^24 := by exact_mod_cast m2
  obtain ⟨s, hs⟩ : ∃ s, s = (m:ℝ)/2^23 := ⟨_, rfl⟩
  rw [← hs] at rs rx
  have s1 : 1 ≤ s := by rw [hs, le_div_iff₀ (by positivity)]; linarith
  have s2 : s ≤ 2 := by rw [hs, div_le_iff₀ (by positivity)]; norm_num at M1 ⊢; linarith
  have K0 : (57:ℝ) ≤ k := by exact_mod_cast k0
  have K1 : (k:ℝ) ≤ 127 := by exact_mod_cast (show k ≤ 127 by omega)
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have W := rel_word fs
  have dy : dv (⟨sigOf x, 0#32⟩ : DF) = s := by
    have := W.err; rw [zero_div, zero_mul] at this
    rw [sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _))), rs]
  have L0 : 0 ≤ log s := log_nonneg s1
  have L1 : log s ≤ 1 := by have := log_le_sub_one_of_pos (show 0 < s by linarith); linarith
  -- The logarithm.
  obtain ⟨V, hV⟩ : ∃ V, V = log s + k*log 2 := ⟨_, rfl⟩
  have k2 : 0.6931*(k:ℝ) ≤ k*log 2 := by rw [mul_comm]; gcongr; norm_num at l1 ⊢; linarith
  have k3 : (k:ℝ)*log 2 ≤ 127*0.6932 := by gcongr; norm_num at l2 ⊢; linarith
  have V0 : 0.6931*(k:ℝ) ≤ V := by rw [hV]; linarith
  have V1 : V ≤ 90 := by rw [hV]; norm_num at k3 ⊢; linarith
  have V39 : 39 ≤ V := by norm_num at V0 ⊢; linarith
  have r := Asinh.log_real (y := ⟨sigOf x, 0#32⟩) W.ok (e := 0) (k := k) c (by omega) (.inl (by norm_num)) (by omega) (by omega)
    (by rw [dy, ← hV]; norm_num; linarith)
  rw [dy, ← hV, ← e] at r
  obtain ⟨ol, nl⟩ := r
  have R : Rel (asif_log_df ⟨sigOf x, 0#32⟩ (expOf x)) V ((7.5*k + 23)/V) := by
    refine ⟨ol, nl.trans (le_of_eq ?_)⟩
    rw [abs_of_pos (by linarith)]; push_cast; field_simp; ring
  have dl : (7.5*(k:ℝ) + 23)/V ≤ 2^24 := by
    rw [div_le_iff₀ (by linarith)]; norm_num; linarith
  obtain ⟨Q, p, own⟩ := Exprel.Rel.over R (τ := (7.5*(k:ℝ) + 23)/V + 7.1) fs dl (by rw [rs, abs_of_pos (by linarith)]; norm_num; linarith)
    (by rw [rs, abs_of_pos (by linarith)]; norm_num; linarith) (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
    (by rw [abs_of_pos (by linarith)]; norm_num; linarith) le_rfl
  change Rel (big x) _ _ at Q
  change Alg.Pair p (big x) at own
  rw [rs] at Q
  have near := Q.err
  have Vs : 0 < V/s := div_pos (by linarith) (by linarith)
  rw [abs_of_pos Vs] at near
  -- The size of the quotient.
  have small : ((7.5*(k:ℝ) + 23)/V + 7.1)/2^48*(V/s) ≤ 1/2^30 := by
    have a : ((7.5*(k:ℝ) + 23)/V + 7.1)/2^48*(V/s) = (7.5*k + 23 + 7.1*V)/2^48/s := by field_simp
    rw [a, div_le_iff₀ (by linarith), div_le_iff₀ (by positivity)]
    norm_num; linarith
  have q0 : 19.5 ≤ V/s := by rw [le_div_iff₀ (by linarith)]; norm_num; linarith
  have q1 : V/s ≤ 90 := by rw [div_le_iff₀ (by linarith)]; linarith
  have near' := abs_le.mp (near.trans small)
  have B0 : 19 ≤ dv (big x) := by have := near'.1; norm_num at this q0 ⊢; linarith
  have B1 : dv (big x) ≤ 91 := by have := near'.2; norm_num at this q1 ⊢; linarith
  obtain ⟨h1, h2, -⟩ := Rsqrt1p.ok_parts Q.ok
  rw [abs_of_pos (show 0 < dv (big x) by linarith)] at h1 h2
  have P : Exp.Pair (big x).hi (big x).lo := to_pair own (fun z => by rw [z, abs_zero] at h2; norm_num at h2; linarith)
    (h1.trans (by norm_num; linarith))
  have S : ((val (big x).hi + val (big x).lo : ℤ) : ℝ) = dv (big x)*2^149 := by unfold dv real; push_cast; field_simp
  have N := E1.scaled_wide (k := -(expOf x)) P
    (by
      have : ((2^100 : ℤ) : ℝ) ≤ ((val (big x).hi + val (big x).lo : ℤ) : ℝ) := by
        rw [S]
        calc ((2^100 : ℤ) : ℝ) ≤ 19*2^149 := by norm_num
          _ ≤ _ := by gcongr
      exact_mod_cast this)
    (by
      have : ((val (big x).hi + val (big x).lo : ℤ) : ℝ) ≤ ((2^160 : ℤ) : ℝ) := by
        rw [S]
        calc dv (big x)*2^149 ≤ 91*2^149 := by gcongr
          _ ≤ _ := by norm_num
      exact_mod_cast this) (by rw [ei]; omega) (by rw [ei]; omega)
  rw [ei, zpow_neg, zpow_natCast] at N
  change Nearest (dv (big x)*(2^k)⁻¹) _ at N
  refine ⟨_, N, ?_⟩
  -- The step from `log x` to `log(1 + x)`.
  have E : (0:ℝ) < 2^k := by positivity
  have X57 : 2^57 ≤ real x := by
    rw [rx]; calc (2:ℝ)^57 = 1*2^57 := by ring
              _ ≤ _ := by gcongr; norm_num
  have Xp : 0 < real x := lt_of_lt_of_le (by positivity) X57
  have lx : log (real x) = V := by rw [rx, log_mul (by linarith) E.ne', Real.log_pow, hV]
  have g0 : V ≤ log (1 + real x) := by rw [← lx]; exact log_le_log Xp (by linarith)
  have g1 : log (1 + real x) ≤ V + 1/2^57 := by
    have a : log (1 + real x) - log (real x) = log (1 + 1/real x) := by
      rw [← log_div (by linarith) Xp.ne']; congr 1; field_simp; ring
    have b := log_le_sub_one_of_pos (show 0 < 1 + 1/real x by positivity)
    have d : 1/real x ≤ 1/2^57 := by gcongr
    linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = log (1 + real x) := ⟨_, rfl⟩
  rw [← hℓ] at g0 g1
  have qe : quot (real x) = ℓ/s*(2^k)⁻¹ := by unfold quot; rw [← hℓ, rx]; field_simp
  rw [qe, ← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < (2^k)⁻¹ by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have t := abs_sub_le (dv (big x)) (V/s) (ℓ/s)
  have t2 : |V/s - ℓ/s| ≤ 1/2^57/s := by
    rw [← sub_div, abs_div, abs_of_pos (show 0 < s by linarith), abs_of_nonpos (by linarith)]
    gcongr; linarith
  refine t.trans ((add_le_add near t2).trans ?_)
  have a : ((7.5*(k:ℝ) + 23)/V + 7.1)/2^48*(V/s) + 1/2^57/s = ((7.5*k + 23 + 7.1*V)/2^48 + 1/2^57)/s := by field_simp
  rw [a, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  rw [div_mul_eq_mul_div, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  -- `(18 + 34/k)*V` exceeds the errors.
  have kp : (0:ℝ) < k := by linarith
  have ρ0 : 18 + 34/(k:ℝ) ≤ ρ := by rw [show 18 + 34/(k:ℝ) = (18*k + 34)/k by field_simp, div_le_iff₀ kp]; exact hρ
  have f1 : 34*0.6931 ≤ 34/(k:ℝ)*V := by
    calc 34*0.6931 = 34/(k:ℝ)*(0.6931*k) := by field_simp
      _ ≤ _ := by gcongr
  have f2 : (18 + 34/(k:ℝ))*V ≤ ρ*ℓ := mul_le_mul ρ0 g0 (by linarith) (le_trans (by positivity) ρ0)
  have f3 : 7.5*(k:ℝ) + 23 + 7.1*V + 1/2^8 ≤ ρ*ℓ := by
    rw [add_mul] at f2; norm_num at f1 f2 V0 ⊢; linarith
  norm_num at f3 ⊢; linarith

end AsIfReal.Log1pDiv
