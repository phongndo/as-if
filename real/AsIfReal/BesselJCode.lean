import AsIfReal.BesselJOsc
import AsIfReal.StirlingRound
import AsIf.MathCore.Expm1Far

/-!
**The error of the C code for `x ≥ 8`**, for all four functions. With `v = √(2/(πm))*(P*cos χ - Q*sin χ)`, where `x = m*4^k` and
`1 ≤ m < 4`, the code rounds `W/2^k` once, and `|W - v| ≤ min(72|v| + 11.5, 52.5)/2^48`.
-/

namespace AsIfReal.BesselJ
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ Softsign AsIfReal.Erf AsIfReal.BesselI

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The envelope -/

theorem cos_eight (x : ℝ) : series true 8 x = 1 - x^2/2 + x^4/24 - x^6/720 := by
  have c : ∀ i < 8, coeff true i = [1, 0, -1/2, 0, 1/24, 0, -1/720, 0].getD i 0 := by decide +kernel
  have e : series true 8 x = ∑ i ∈ Finset.range 8, (([1, 0, -1/2, 0, 1/24, 0, -1/720, 0].getD i 0 : ℚ) : ℝ)*x^i :=
    Finset.sum_congr rfl fun i hi => by rw [c i (Finset.mem_range.mp hi)]
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  push_cast; ring

theorem cos_ten (x : ℝ) : series true 10 x = 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 := by
  have c : ∀ i < 10, coeff true i = [1, 0, -1/2, 0, 1/24, 0, -1/720, 0, 1/40320, 0].getD i 0 := by decide +kernel
  have e : series true 10 x = ∑ i ∈ Finset.range 10, (([1, 0, -1/2, 0, 1/24, 0, -1/720, 0, 1/40320, 0].getD i 0 : ℚ) : ℝ)*x^i :=
    Finset.sum_congr rfl fun i hi => by rw [c i (Finset.mem_range.mp hi)]
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  push_cast; ring

theorem sin_nine (x : ℝ) : series false 9 x = x - x^3/6 + x^5/120 - x^7/5040 := by
  have c : ∀ i < 9, coeff false i = [0, 1, 0, -1/6, 0, 1/120, 0, -1/5040, 0].getD i 0 := by decide +kernel
  have e : series false 9 x = ∑ i ∈ Finset.range 9, (([0, 1, 0, -1/6, 0, 1/120, 0, -1/5040, 0].getD i 0 : ℚ) : ℝ)*x^i :=
    Finset.sum_congr rfl fun i hi => by rw [c i (Finset.mem_range.mp hi)]
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  push_cast; ring

/-- The partial sums are bounds between 0 and 1. -/
theorem taylor_bounds {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : Real.cos x ≤ 1 - x^2/2 + x^4/24 ∧ 1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x ∧
    Real.sin x ≤ x - x^3/6 + x^5/120 := by
  have ax : |x| = x := abs_of_nonneg x0
  have a : |Real.cos x - series true 8 x| ≤ _ := trig_near true (x := x) (n := 8) (by rw [ax]; push_cast; linarith)
  have b : |Real.cos x - series true 10 x| ≤ _ := trig_near true (x := x) (n := 10) (by rw [ax]; push_cast; linarith)
  have c : |Real.sin x - series false 9 x| ≤ _ := trig_near false (x := x) (n := 9) (by rw [ax]; push_cast; linarith)
  rw [cos_eight, ax, show ((Nat.factorial 8 : ℕ) : ℝ) = 40320 by norm_num [Nat.factorial], abs_le] at a
  rw [cos_ten, ax, show ((Nat.factorial 10 : ℕ) : ℝ) = 3628800 by norm_num [Nat.factorial], abs_le] at b
  rw [sin_nine, ax, show ((Nat.factorial 9 : ℕ) : ℝ) = 362880 by norm_num [Nat.factorial], abs_le] at c
  have p6 : 0 ≤ x^6 := pow_nonneg x0 6
  have p7 : 0 ≤ x^7 := pow_nonneg x0 7
  have p8 : 0 ≤ x^8 := pow_nonneg x0 8
  have q8 : x^8 ≤ x^6 := pow_le_pow_of_le_one x0 x1 (by norm_num)
  have q9 : x^9 ≤ x^7 := pow_le_pow_of_le_one x0 x1 (by norm_num)
  have q10 : x^10 ≤ x^8 := pow_le_pow_of_le_one x0 x1 (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> linarith [a.2, b.1, c.2]

theorem trig_cell {θ : ℝ} {a b : ℚ} (a0 : 0 ≤ a) (b1 : b ≤ 1) (l : (a:ℝ) ≤ θ) (u : θ ≤ (b:ℝ)) :
    Real.cos θ ≤ (cosHigh a : ℚ) ∧ ((cosLow b : ℚ) : ℝ) ≤ Real.cos θ ∧ Real.sin θ ≤ (sinHigh b : ℚ) ∧ ((sinLow a : ℚ) : ℝ) ≤ Real.sin θ := by
  have a0' : (0:ℝ) ≤ a := by exact_mod_cast a0
  have b1' : (b:ℝ) ≤ 1 := by exact_mod_cast b1
  have p := Real.pi_gt_three
  have b0' : (0:ℝ) ≤ b := a0'.trans (l.trans u)
  have c1 : Real.cos θ ≤ Real.cos a := Real.cos_le_cos_of_nonneg_of_le_pi a0' (by linarith) l
  have c2 : Real.cos b ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi (a0'.trans l) (by linarith) u
  have s1 : Real.sin θ ≤ Real.sin b := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) u
  have s2 : Real.sin a ≤ Real.sin θ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) l
  refine ⟨c1.trans ?_, le_trans ?_ c2, s1.trans ?_, le_trans ?_ s2⟩
  · unfold cosHigh; push_cast; exact (taylor_bounds a0' (l.trans (u.trans b1'))).1
  · unfold cosLow; push_cast; exact (taylor_bounds b0' b1').2.1
  · unfold sinHigh; push_cast; exact (taylor_bounds b0' b1').2.2
  · unfold sinLow; push_cast
    rcases a0'.eq_or_lt with z | z
    · rw [← z]; simp
    · exact (Real.sin_gt_sub_cube z).le

theorem env_real {cu cl su ec es : ℚ} (h : envelope cu cl su ec es = true) {c s e f v : ℝ} (hc : c ≤ cu) (hc' : (cl:ℝ) ≤ c) (hs : s ≤ su)
    (he : e ≤ ec) (hf : f ≤ es) (v1 : |v| ≤ 1002/1000*c + 472/10000*s) (v2 : 998/1000*c - 472/10000*s ≤ |v|) :
    (1002/1000*e + 33/10*c + 472/10000*f + 2*s + 911/100*(1004/1000*c + 48/1000*s)) + 1672/100 * |v| + 607/100*(1004/1000*c + 48/1000*s) ≤ 525/8 ∧
    (1002/1000*e + 33/10*c + 472/10000*f + 2*s + 911/100*(1004/1000*c + 48/1000*s)) + 607/100*(1004/1000*c + 48/1000*s) - 5528/100 * |v| ≤ 72/5 := by
  unfold envelope at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := (Rat.cast_le (K := ℝ)).mpr h.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h1 h2
  constructor <;> linarith

/-- The error of the sum at the angle `θ`, for either role of the cosine and the sine. -/
theorem env_at {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 0.7854) : ∃ cu cl su sl ec es : ℚ, envelope cu cl su ec es = true ∧ envelope su sl cu es ec = true ∧
    Real.cos θ ≤ cu ∧ (cl:ℝ) ≤ Real.cos θ ∧ Real.sin θ ≤ su ∧ (sl:ℝ) ≤ Real.sin θ ∧ cosBound θ ≤ ec ∧ sinBound θ ≤ es := by
  obtain ⟨i, hi⟩ : ∃ i, i = ⌊160*θ⌋₊ := ⟨_, rfl⟩
  have l : (i:ℝ) ≤ 160*θ := by rw [hi]; exact Nat.floor_le (by positivity)
  have u : 160*θ < i+1 := by rw [hi]; exact Nat.lt_floor_add_one _
  have i1 : i < 126 := by
    have t2 : θ ≤ 7854/10000 := by norm_num at t1 ⊢; exact t1
    have : (i:ℝ) < 126 := by linarith
    exact_mod_cast this
  have ok := cells_ok i i1
  unfold cellOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨a, ha⟩ : ∃ a : ℚ, a = i/160 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℚ, b = (i+1)/160 := ⟨_, rfl⟩
  have i1' : (i:ℚ) + 1 ≤ 126 := by exact_mod_cast i1
  have ar : (a:ℝ) = i/160 := by rw [ha]; push_cast; rfl
  have br : (b:ℝ) = (i+1)/160 := by rw [hb]; push_cast; rfl
  have ab : (a:ℝ) ≤ θ := by rw [ar]; linarith
  have bb : θ ≤ (b:ℝ) := by rw [br]; linarith
  obtain ⟨c1, c2, s1, s2⟩ := trig_cell (a := a) (b := b) (by rw [ha]; positivity) (by rw [hb]; linarith) ab bb
  have p := Real.pi_gt_three
  have sp : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi t0 (by norm_num [-abs_nonneg] at *; linarith)
  have cp : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by norm_num [-abs_nonneg] at *; linarith)
  have b0 : (0:ℝ) ≤ b := t0.trans bb
  rw [← ha, ← hb] at ok
  refine ⟨_, _, _, _, _, _, ok.1, ok.2, c1, c2, s1, s2, ?_, ?_⟩
  · unfold cosBound cosErr
    push_cast
    have : θ*Real.sin θ ≤ (b:ℝ)*((sinHigh b : ℚ) : ℝ) := mul_le_mul bb s1 sp b0
    norm_num [-abs_nonneg] at *; linarith
  · unfold sinBound sinErr
    have m : θ*Real.cos θ ≤ (b:ℝ)*((cosHigh a : ℚ) : ℝ) := mul_le_mul bb c1 cp b0
    have b1 : (b:ℝ) ≤ 1 := by
      rw [br]; have : (i:ℝ) + 1 ≤ 126 := by exact_mod_cast i1
      linarith
    by_cases c : b ≤ 1/41
    · have b3 : (b:ℝ) ≤ 3/160 := by
        have : (i:ℚ) + 1 < 4 := by rw [hb, div_le_div_iff₀ (by norm_num) (by norm_num)] at c; linarith
        have : i + 1 < 4 := by exact_mod_cast this
        have : (i:ℝ) + 1 ≤ 3 := by exact_mod_cast (show i+1 ≤ 3 by omega)
        rw [br]; linarith
      rw [ite_eq_left c, ite_eq_left (by norm_num [-abs_nonneg] at *; linarith)]
      push_cast; norm_num [-abs_nonneg] at *; linarith
    · rw [ite_eq_right c]
      have c' : (1:ℝ)/41 < b := by have := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp c); push_cast at this; exact this
      push_cast
      split <;> norm_num at * <;> linarith

/-! ### The scaling -/

theorem normal_signed {x : ℤ} {r : DF} (p : Alg.Pair x r) (x0 : x ≠ 0) (h0 : val r.hi ≠ 0) : fadd r.hi r.lo = r.hi := by
  have c := (LogTools.sum_code p.hi p.lo (by rw [p.sum]; omega)).1
  rw [p.sum] at c
  have m := p.near.mag
  have s := val_signed r.hi
  have lt := r.hi.isLt
  refine BitVec.eq_of_toNat_eq ?_
  rcases lt_or_gt_of_ne x0 with n | n
  · have sg := p.near.neg n.le
    have big : 2^31 ≤ r.hi.toNat := by
      by_contra h; rw [ite_eq_right h] at s; omega
    rw [ite_eq_left n] at c
    rw [ite_eq_left big] at s
    have : round F 1 x.natAbs = r.hi.toNat % 2^31 := Atanpi.value_inj (by rw [m, s, Int.natAbs_neg, Int.natAbs_natCast])
    rw [c, this]; omega
  · have sg := p.near.pos n.le
    have low : ¬ 2^31 ≤ r.hi.toNat := by
      intro h; rw [ite_eq_left h] at s; omega
    rw [ite_eq_right (by omega)] at c
    rw [ite_eq_right low] at s
    have : round F 1 x.natAbs = r.hi.toNat % 2^31 := Atanpi.value_inj (by rw [m, s, Int.natAbs_natCast])
    rw [c, this]; omega

/-- The last step rounds once, for either sign. -/
theorem scale_rounds {o : DF} {z : ℤ} (pz : Pair z o) (lo : 1/2^40 ≤ |dv o|) (hi : |dv o| ≤ 2^40) {k : ℕ} (k63 : k ≤ 63) :
    Rounds (dv o/2^k) (asif_mc_scale_df_pow2 o (-(BitVec.ofNat 32 k))) := by
  obtain ⟨oo, dz⟩ := ok_of_pair pz
  have P : (0:ℝ) < 2^149 := by positivity
  have az : (z.natAbs : ℝ) = |dv o| *2^149 := by
    rw [dz, abs_div, abs_of_pos P, div_mul_cancel₀ _ P.ne', abs_int]
  have z1 : 2^109 ≤ z.natAbs := by
    have : ((2^109 : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by
      rw [az, Nat.cast_pow, Nat.cast_ofNat]
      calc (2:ℝ)^109 = 1/2^40*2^149 := by norm_num
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have z2 : z.natAbs ≤ 2^189 := by
    have : (z.natAbs : ℝ) ≤ ((2^189 : ℕ) : ℝ) := by
      rw [az, Nat.cast_pow, Nat.cast_ofNat]
      calc _ ≤ (2:ℝ)^40*2^149 := by gcongr
        _ = _ := by norm_num
    exact_mod_cast this
  have z0 : z ≠ 0 := by rintro rfl; simp at z1
  have h0 : val o.hi ≠ 0 := by
    intro h
    have : real o.hi = 0 := by unfold real; rw [h]; simp
    have s := oo.small
    rw [this, abs_zero, mul_zero] at s
    have : dv o = 0 := by unfold dv; rw [this, abs_nonpos_iff.mp s, add_zero]
    rw [this, abs_zero] at lo
    norm_num at lo
  have n := normal_signed pz z0 h0
  have ki : (-(BitVec.ofNat 32 k)).toInt = ((0:ℕ):ℤ) - (k:ℕ) :=
    (by decide : ∀ k ≤ 63, (-(BitVec.ofNat 32 k)).toInt = ((0:ℕ):ℤ) - (k:ℕ)) k k63
  have c := Hyp.scale_code (h := o.hi) (l := o.lo) (k := -(BitVec.ofNat 32 k)) ⟨pz.hi, pz.lo, n⟩
    (by rw [pz.sum]; omega) (by rw [pz.sum]; omega) ki (by rw [ki]; omega) (by rw [ki]; omega)
  rw [pz.sum, pow_zero, mul_one] at c
  change (asif_mc_scale_df_pow2 o (-(BitVec.ofNat 32 k))).toNat = _ at c
  have top : round F (2^k) z.natAbs ≤ 0x7f800000 := by
    have := (round_correct F (Nat.two_pow_pos k) z.natAbs).1; rwa [F_inf] at this
  have K : (0:ℝ) < 2^k := by positivity
  rcases lt_or_gt_of_ne z0 with s | s
  · rw [ite_eq_left s] at c
    have zr : (z:ℝ) < 0 := by exact_mod_cast s
    refine Or.inr ⟨?_, by omega, ?_⟩
    · rw [dz]; exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos zr P) K
    · have e : (asif_mc_scale_df_pow2 o (-(BitVec.ofNat 32 k)) &&& 0x7fffffff#32).toNat = round F (2^k) z.natAbs := by
        rw [mag_word, BitVec.toNat_ofNat, c]; omega
      have N := Stirling.nearest_round (Nat.two_pow_pos k) z.natAbs e
      convert N using 1
      have : (z.natAbs : ℝ) = -z := by rw [← Int.cast_natCast z.natAbs, show ((z.natAbs : ℕ) : ℤ) = -z by omega, Int.cast_neg]
      rw [dz, this]; push_cast; ring
  · rw [ite_eq_right (by omega), Nat.add_zero] at c
    have zr : (0:ℝ) < z := by exact_mod_cast s
    refine Or.inl ⟨?_, ?_⟩
    · rw [dz]; positivity
    · have N := Stirling.nearest_round (Nat.two_pow_pos k) z.natAbs c
      convert N using 1
      have : (z.natAbs : ℝ) = z := by rw [← Int.cast_natCast z.natAbs, show ((z.natAbs : ℕ) : ℤ) = z by omega]
      rw [dz, this]; push_cast; ring

/-! ### The product with `√(2/(πx))` -/

theorem out_near {o : DF} {v S E : ℝ} (Fo : Fit S o) (S0 : 1/2^40 ≤ S) (S1 : S ≤ 1.1) (eo : |dv o - v| ≤ E/2^48) (_E0 : 0 ≤ E) (E1 : E ≤ 100)
    (lo : |real o.lo| ≤ 1/2^22 * |v| + 1/2^35) (_v1 : |v| ≤ 1.1) (h1 : E + 1672/100 * |v| + 607/100*S ≤ 525/8)
    (h2 : E + 607/100*S - 5528/100 * |v| ≤ 72/5) {x : BitVec 32} (x0 : 0x41000000 ≤ x.toNat) (x1 : x.toNat < 0x7f800000) :
    ∃ k ≤ 63, real x = real (mant x)*4^k ∧ 1 ≤ real (mant x) ∧ real (mant x) ≤ 4 ∧
      (1/2^21 ≤ |√(2/(π*real (mant x)))*v| → ∃ W, Rounds (W/2^k) (outOf o x) ∧ |W - √(2/(π*real (mant x)))*v| ≤ 52.5/2^48 ∧
        |W - √(2/(π*real (mant x)))*v| ≤ (72 * |√(2/(π*real (mant x)))*v| + 11.5)/2^48) := by
  obtain ⟨k, k63, hk, fm, xm, m1, m4⟩ := split_real (a := x) (by omega) x1
  refine ⟨k, k63, xm, m1, m4, fun big => ?_⟩
  obtain ⟨K0, K1, ob, eb⟩ := base_near fm m1 m4
  have Ke : √(2/(π*real (mant x))) = 1/√(real (mant x))*√(2/π) := by
    rw [show 2/(π*real (mant x)) = 2/π/real (mant x) by rw [div_div], Real.sqrt_div (by positivity)]; ring
  have K2 : 1/√(real (mant x))*√(2/π) ≤ 0.7979 := by
    have r1 : 1/√(real (mant x)) ≤ 1 := by
      rw [div_le_iff₀ (sqrt_pos.mpr (by linarith)), one_mul]; exact one_le_sqrt.mpr m1
    have r2 : √(2/π) ≤ 0.7979 := by
      rw [sqrt_le_left (by norm_num), div_le_iff₀ pi_pos]; norm_num; linarith [pi_gt_d4]
    calc _ ≤ 1*√(2/π) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact r2
  rw [Ke] at big ⊢
  unfold outOf
  rw [hk]
  generalize asif_df_mul (asif_bessel_inv_sqrt_norm (mant x)) rootTwoPi = b at *
  generalize 1/√(real (mant x))*√(2/π) = K at *
  clear Ke xm m1 m4 fm hk
  have Kp : 0 < K := by linarith
  have db : |dv b| ≤ (1+1/2^40)*K := by
    have := abs_near eb; rw [abs_of_pos Kp] at this; norm_num [-abs_nonneg] at *; linarith
  have Fb : Fit ((1+1/2^21)*K) b := Fit.of_ok ob db (by norm_num [-abs_nonneg] at *; linarith) (by positivity)
  have SK : 1/2^40*0.39 ≤ S*K := mul_le_mul S0 K0 (by norm_num) (by linarith [show (0:ℝ) < 1/2^40 by positivity])
  have SK1 : S*K ≤ 1.1*0.8 := mul_le_mul S1 K1 Kp.le (by norm_num)
  obtain ⟨-, e1⟩ := mul_fit Fo Fb (by rw [mul_left_comm]; norm_num [-abs_nonneg] at *; linarith) (by rw [mul_left_comm]; norm_num [-abs_nonneg] at *; linarith)
  rw [abs_mul, abs_of_pos Kp] at big
  have vK : K * |v| ≤ 0.8 * |v| := by gcongr
  have v0 : 1/2^21 ≤ 0.8 * |v| := big.trans vK
  -- the product is a pair
  have hh : 0.99 * |v| ≤ |real o.hi| := by
    have a1 := abs_sub_abs_le_abs_sub v (dv o)
    rw [abs_sub_comm] at a1
    have a2 : |dv o| ≤ |real o.hi| + |real o.lo| := abs_add_le _ _
    norm_num [-abs_nonneg] at *; linarith
  have Fo' : Fit (1000 * |real o.hi|) o := ⟨Fo.hi, Fo.lo, by linarith [abs_nonneg (real o.hi)], by norm_num [-abs_nonneg] at *; linarith⟩
  have bh : 0.38 ≤ |real b.hi| := by
    obtain ⟨-, k2⟩ := parts_of ob
    have a1 := abs_sub_abs_le_abs_sub K (dv b)
    rw [abs_sub_comm, abs_of_pos Kp] at a1
    have a2 : |dv b| ≤ |real b.hi| + |real b.lo| := abs_add_le _ _
    norm_num [-abs_nonneg] at *; linarith
  have hb2 : 0.99 * |v| * 0.38 ≤ |real o.hi| * |real b.hi| := mul_le_mul hh bh (by norm_num) (abs_nonneg _)
  have hb3 : |real o.hi| * |real b.hi| ≤ 1.1*(1.1*0.8) := mul_le_mul (Fo.big.trans S1) (Fb.big.trans (by norm_num [-abs_nonneg] at *; linarith)) (abs_nonneg _) (by norm_num)
  obtain ⟨z, pz⟩ := mul_pair Fo' (fit_ok ob) (by rw [mul_assoc]; norm_num [-abs_nonneg] at *; linarith) (by rw [mul_assoc]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [abs_mul, mul_assoc]; gcongr; norm_num)
  -- the error
  have m1 := mul_le_abs eo db
  have m2 : |v*(dv b - K)| ≤ |v| * (16.71/2^48*K) := by rw [abs_mul]; gcongr
  have all : |dv (asif_df_mul o b) - K*v| ≤ K*(E + 1672/100 * |v| + 607/100*S)/2^48 := by
    have e : dv (asif_df_mul o b) - K*v = (dv (asif_df_mul o b) - dv o*dv b) + (dv o - v)*dv b + v*(dv b - K) := by ring
    have t1 := abs_add_le ((dv (asif_df_mul o b) - dv o*dv b) + (dv o - v)*dv b) (v*(dv b - K))
    have t2 := abs_add_le (dv (asif_df_mul o b) - dv o*dv b) ((dv o - v)*dv b)
    rw [e]
    have EK : E*K ≤ 100*K := by gcongr
    have g : 1/2^21*K ≤ 0.8 * |v| * K := by gcongr
    have e1' : (6+1/2^4)/2^48*(S*((1+1/2^21)*K)) = (6+1/2^4)*(1+1/2^21)/2^48*(S*K) := by ring
    have m1' : E/2^48*((1+1/2^40)*K) = (1+1/2^40)/2^48*(E*K) := by ring
    have m2' : |v| * (16.71/2^48*K) = 16.71/2^48*(|v| * K) := by ring
    have r' : K*(E + 1672/100 * |v| + 607/100*S)/2^48 = 1/2^48*(E*K) + 1672/100/2^48*(|v| * K) + 607/100/2^48*(S*K) := by ring
    have g' : 0.8 * |v| * K = 0.8*(|v| * K) := by ring
    rw [e1'] at e1
    rw [m1'] at m1
    rw [m2'] at m2
    rw [g'] at g
    rw [r']
    norm_num [-abs_nonneg] at *; linarith
  have b1 : |dv (asif_df_mul o b) - K*v| ≤ 52.5/2^48 := by
    refine all.trans ?_
    gcongr
    calc K*(E + 1672/100 * |v| + 607/100*S) ≤ K*(525/8) := by gcongr
      _ ≤ _ := by norm_num [-abs_nonneg] at *; linarith
  have b2 : |dv (asif_df_mul o b) - K*v| ≤ (72 * |K*v| + 11.5)/2^48 := by
    refine all.trans ?_
    rw [abs_mul, abs_of_pos Kp]
    gcongr
    calc K*(E + 1672/100 * |v| + 607/100*S) ≤ K*(72 * |v| + 72/5) := mul_le_mul_of_nonneg_left (by linarith) Kp.le
      _ ≤ _ := by norm_num [-abs_nonneg] at *; linarith
  have w1 := abs_near b1
  have w2 := abs_sub_abs_le_abs_sub (K*v) (dv (asif_df_mul o b))
  rw [abs_sub_comm] at w2
  rw [abs_mul, abs_of_pos Kp] at w1 w2
  refine ⟨dv (asif_df_mul o b), scale_rounds pz ?_ ?_ k63, b1, b2⟩
  · norm_num [-abs_nonneg] at *; linarith
  · norm_num [-abs_nonneg] at *; linarith

/-! ### The branch -/

/-- `P*cos χ - Q*sin χ`, or `P*sin χ + Q*cos χ`. -/
noncomputable def oscV (second : Bool) (p q φ : ℝ) : ℝ := cond second (p*Real.sin φ + q*Real.cos φ) (p*Real.cos φ - q*Real.sin φ)

theorem fit_dneg {A : ℝ} {r : DF} (h : Fit A r) : Fit A (dneg r) ∧ dv (dneg r) = -dv r :=
  ⟨⟨finite_neg h.hi, finite_neg h.lo, by change |real (fneg r.hi)| ≤ _; rw [real_neg, abs_neg]; exact h.big,
    by change |real (fneg r.lo)| ≤ _; rw [real_neg, abs_neg]; exact h.small⟩,
    by change real (fneg r.hi) + real (fneg r.lo) = _; rw [real_neg, real_neg]; unfold dv; ring⟩

theorem far_code (second shift : Bool) {P Q : List DF} {c : BitVec 32} (T : Tables P Q c) {x : BitVec 32} (lo : 0x41000000 ≤ x.toNat)
    (hi : x.toNat < 0x7f800000) : ∃ k ≤ 63, real x = real (mant x)*4^k ∧ 1 ≤ real (mant x) ∧ real (mant x) ≤ 4 ∧
      (1/2^21 ≤ |√(2/(π*real (mant x)))*oscV second (ampP P x) (ampQ Q c x) (chi shift (real x))| →
        ∃ W, Rounds (W/2^k) (farOf second shift (evalJ P) (evalJ Q) c x) ∧
          |W - √(2/(π*real (mant x)))*oscV second (ampP P x) (ampQ Q c x) (chi shift (real x))| ≤ 52.5/2^48 ∧
          |W - √(2/(π*real (mant x)))*oscV second (ampP P x) (ampQ Q c x) (chi shift (real x))| ≤
            (72 * |√(2/(π*real (mant x)))*oscV second (ampP P x) (ampQ Q c x) (chi shift (real x))| + 11.5)/2^48) := by
  obtain ⟨FP, eP, p0, p1, FQ, eQ, q1⟩ := amp_near T lo hi
  obtain ⟨θ, t0, t1, oC, oS, rC, rS, w⟩ := wave_code shift lo hi
  have tp : 0 < θ := lt_of_lt_of_le (by positivity) t0
  obtain ⟨cu, cl, su, sl, ec, es, n1, n2, c1, c2, s1, s2, b1, b2⟩ := env_at tp.le t1
  unfold farOf
  generalize waveOf shift x = t at *
  generalize ampOf (evalJ P) (evalJ Q) c x = a at *
  generalize chi shift (real x) = φ at *
  generalize ampP P x = p at *
  generalize ampQ Q c x = q at *
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d4
  have sinp : 1/2^38 ≤ Real.sin θ := by
    have := Real.mul_le_sin tp.le (by norm_num [-abs_nonneg] at *; linarith)
    have w : 1/2*θ ≤ 2/π*θ := mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith) tp.le
    norm_num [-abs_nonneg] at *; linarith
  have cosp : 1/2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    nlinarith
  have sin1 := Real.sin_le_one θ
  have cos1 := Real.cos_le_one θ
  have cB : 0 ≤ cosBound θ ∧ cosBound θ ≤ 38 := by
    unfold cosBound
    have h1 : 0 ≤ θ*Real.sin θ := mul_nonneg tp.le (by linarith [show (0:ℝ) < 1/2^38 by positivity])
    have h2 : θ*Real.sin θ ≤ 0.7854*1 := by gcongr
    constructor <;> norm_num at * <;> linarith
  have sB : 0 ≤ sinBound θ ∧ sinBound θ ≤ 38 := by
    unfold sinBound
    have h1 : 0 ≤ θ*Real.cos θ := mul_nonneg tp.le (by linarith)
    have h2 : θ*Real.cos θ ≤ 0.7854*1 := by gcongr
    constructor
    · split <;> norm_num at * <;> linarith
    · split <;> norm_num at * <;> linarith
  -- one statement for all roles
  have core {C S : DF} {c' s' ec' es' : ℝ} {cu cl su ec es : ℚ} (oC : Ok C) (oS : Ok S) (rC : |dv C - c'| ≤ 1/2^30 * |c'|) (rS : |dv S - s'| ≤ 1/2^30 * |s'|)
      (hc : |dv C - c'| ≤ ec'/2^48) (hs : |dv S - s'| ≤ es'/2^48) (n : envelope cu cl su ec es = true) (a1 : |c'| ≤ cu) (a2 : (cl:ℝ) ≤ |c'|)
      (a3 : |s'| ≤ su) (a4 : ec' ≤ ec) (a5 : es' ≤ es) (z1 : 1/2^38 ≤ |c'|) (z2 : |c'| ≤ 1) (z3 : 1/2^38 ≤ |s'|) (z4 : |s'| ≤ 1)
      (y1 : 0 ≤ ec') (y2 : ec' ≤ 38) (y3 : 0 ≤ es') (y4 : es' ≤ 38) {Q' : DF} {q' : ℝ} (FQ : Fit (475/10000) Q') (eQ : |dv Q' - q'| ≤ 1/2^48)
      (q1 : |q'| ≤ 472/10000) (cs : 1 ≤ |c'| + 2 * |s'|) (sc : 1 ≤ |s'| + 2 * |c'|) :
      ∃ k ≤ 63, real x = real (mant x)*4^k ∧ 1 ≤ real (mant x) ∧ real (mant x) ≤ 4 ∧
      (1/2^21 ≤ |√(2/(π*real (mant x)))*(p*c' + q'*s')| → ∃ W, Rounds (W/2^k) (outOf (asif_df_add (asif_df_mul a.1 C) (asif_df_mul Q' S)) x) ∧
        |W - √(2/(π*real (mant x)))*(p*c' + q'*s')| ≤ 52.5/2^48 ∧
        |W - √(2/(π*real (mant x)))*(p*c' + q'*s')| ≤ (72 * |√(2/(π*real (mant x)))*(p*c' + q'*s')| + 11.5)/2^48) := by
    obtain ⟨F, e, l⟩ := osc_core FP eP p0 p1 FQ eQ q1 oC oS z1 z2 z3 z4 hc hs rC rS
    have pc : |p*c'| ≤ 1002/1000 * |c'| := by rw [abs_mul, abs_of_pos (by linarith : 0 < p)]; gcongr
    have pc' : 998/1000 * |c'| ≤ |p*c'| := by rw [abs_mul, abs_of_pos (by linarith : 0 < p)]; gcongr
    have qs : |q'*s'| ≤ 472/10000 * |s'| := by rw [abs_mul]; gcongr
    have v1 := (abs_add_le (p*c') (q'*s')).trans (add_le_add pc qs)
    have v2 : 998/1000 * |c'| - 472/10000 * |s'| ≤ |p*c' + q'*s'| := by
      have := abs_sub_abs_le_abs_sub (p*c') (-(q'*s'))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    obtain ⟨h1, h2⟩ := env_real n a1 a2 a3 a4 a5 v1 v2
    exact out_near F (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith) e (by positivity) (by norm_num [-abs_nonneg] at *; linarith) l
      (by norm_num [-abs_nonneg] at *; linarith) h1 h2 lo hi
  obtain ⟨FQ', dQ'⟩ := fit_dneg FQ
  have eQ' : |dv (dneg a.2) - -q| ≤ 1/2^48 := by rw [dQ', neg_sub_neg, abs_sub_comm]; exact eQ
  have q1' : |-q| ≤ 472/10000 := by rw [abs_neg]; exact q1
  have h38 : (1:ℝ)/2^38 ≤ 1/2 := by norm_num
  have sum1 : 1 ≤ Real.cos θ + 2*Real.sin θ := by
    have h := Real.sin_sq_add_cos_sq θ
    have : 0 ≤ Real.sin θ := by linarith [show (0:ℝ) < 1/2^38 by positivity]
    nlinarith
  have sum2 : 1 ≤ Real.sin θ + 2*Real.cos θ := by
    have : 0 ≤ Real.sin θ := by linarith [show (0:ℝ) < 1/2^38 by positivity]
    linarith
  cases second
  · have e (o : DF × DF) : oscOf false a o = asif_df_add (asif_df_mul a.1 o.1) (asif_df_mul (dneg a.2) o.2) := rfl
    have v : oscV false p q φ = p*Real.cos φ + -q*Real.sin φ := by simp only [oscV, Bool.cond_false]; ring
    rw [e, v]
    rcases w with ⟨w1, w2, w3, w4⟩ | ⟨w1, w2, w3, w4⟩
    · exact core oC oS rC rS w3 w4 n1 (by rw [w1]; exact c1) (by rw [w1]; exact c2) (by rw [w2]; exact s1) b1 b2 (by rw [w1]; linarith) (by rw [w1]; exact cos1)
        (by rw [w2]; exact sinp) (by rw [w2]; exact sin1) cB.1 cB.2 sB.1 sB.2 FQ' eQ' q1' (by rw [w1, w2]; exact sum1) (by rw [w1, w2]; exact sum2)
    · exact core oC oS rC rS w3 w4 n2 (by rw [w1]; exact s1) (by rw [w1]; exact s2) (by rw [w2]; exact c1) b2 b1 (by rw [w1]; exact sinp) (by rw [w1]; exact sin1)
        (by rw [w2]; linarith) (by rw [w2]; exact cos1) sB.1 sB.2 cB.1 cB.2 FQ' eQ' q1' (by rw [w1, w2]; exact sum2) (by rw [w1, w2]; exact sum1)
  · have e (o : DF × DF) : oscOf true a o = asif_df_add (asif_df_mul a.1 o.2) (asif_df_mul a.2 o.1) := rfl
    have v : oscV true p q φ = p*Real.sin φ + q*Real.cos φ := by simp only [oscV, Bool.cond_true]
    rw [e, v]
    rcases w with ⟨w1, w2, w3, w4⟩ | ⟨w1, w2, w3, w4⟩
    · exact core oS oC rS rC w4 w3 n2 (by rw [w2]; exact s1) (by rw [w2]; exact s2) (by rw [w1]; exact c1) b2 b1 (by rw [w2]; exact sinp) (by rw [w2]; exact sin1)
        (by rw [w1]; linarith) (by rw [w1]; exact cos1) sB.1 sB.2 cB.1 cB.2 FQ eQ q1 (by rw [w1, w2]; exact sum2) (by rw [w1, w2]; exact sum1)
    · exact core oS oC rS rC w4 w3 n1 (by rw [w2]; exact c1) (by rw [w2]; exact c2) (by rw [w1]; exact s1) b1 b2 (by rw [w2]; linarith) (by rw [w2]; exact cos1)
        (by rw [w1]; exact sinp) (by rw [w1]; exact sin1) cB.1 cB.2 sB.1 sB.2 FQ eQ q1 (by rw [w1, w2]; exact sum1) (by rw [w1, w2]; exact sum2)

end AsIfReal.BesselJ
