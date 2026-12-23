import AsIf.MathCore.BesselJReduce
import AsIfReal.BesselIFar
import AsIfReal.TrigPi

/-!
The reduction of large arguments in the C code: `x = (4j+q)*π/2 + π/4 + r` with an integer `j`. The code finds `q` exactly and
`r` up to `11/2^48` of its size, and `r` is never smaller than `2^-36`.
-/

namespace AsIfReal.BesselJ
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselJ.Run Softsign AsIfReal.Erf AsIfReal.BesselI

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The bits of `2/π` -/

theorem two_over_pi : |2/π*2^288 - (TT:ℝ)| ≤ 2^40 := by
  have a := Trig.pi_near
  have h1 : |(2:ℝ)^289 - (TT:ℝ)*(Trig.piT:ℝ)| ≤ 2^10 := by
    have : |(2:ℚ)^289 - (TT:ℚ)*Trig.piT| ≤ 2^10 := by decide +kernel
    exact_mod_cast this
  have T1 : (TT:ℝ) ≤ 2^288 := by exact_mod_cast (show TT ≤ 2^288 by decide +kernel)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (TT:ℝ) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ Nat.cast_nonneg _
  rw [← hT] at h1 T1 ⊢
  have h2 : |T*((Trig.piT:ℝ) - π)| ≤ 2^288*(1/2^320) := by
    rw [abs_mul, abs_of_nonneg T0, abs_sub_comm]; gcongr
  have t := abs_add_le ((2:ℝ)^289 - T*(Trig.piT:ℝ)) (T*((Trig.piT:ℝ) - π))
  rw [show (2:ℝ)^289 - T*(Trig.piT:ℝ) + T*((Trig.piT:ℝ) - π) = 2^289 - T*π by ring] at t
  have e : 2/π*2^288 - T = (2^289 - T*π)/π := by field_simp
  have p3 := Real.pi_gt_three
  rw [e, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
  have s : (2:ℝ)^288*(1/2^320) ≤ 1 := by rw [mul_one_div, div_le_one₀ (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc _ ≤ (2:ℝ)^10 + 1 := by linarith
    _ ≤ 2^40*3 := by norm_num
    _ ≤ _ := by gcongr

/-- The part of `x*2/π` below a multiple of four, in units of `2^-158`. -/
theorem bits_near {E : ℕ} (E0 : 130 ≤ E) (E1 : E < 255) : ∃ (a : ℕ) (d : ℝ), 2/π*2^(E+8) = 2^160*a + bits E + d ∧ |d| ≤ 2^15 := by
  have h := two_over_pi
  obtain ⟨k, hk⟩ : ∃ k, k = 280-E := ⟨_, rfl⟩
  have n1 := Nat.div_add_mod TT (2^k)
  have n2 := Nat.mod_lt TT (Nat.two_pow_pos k)
  have n3 := Nat.div_add_mod (TT/2^k) (2^160)
  have bt : bits E = TT/2^k%2^160 := by unfold bits; rw [hk]
  obtain ⟨T, hT⟩ : ∃ T, T = TT := ⟨_, rfl⟩
  rw [← hT] at h n1 n2 n3 bt
  rw [← n3, ← bt] at n1
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2^k := ⟨_, rfl⟩
  have S1 : (2:ℝ)^26 ≤ S := by rw [hS]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) S1
  have r1 : S*(2^160*((T/2^k/2^160 : ℕ):ℝ) + bits E) + ((T%2^k : ℕ):ℝ) = T := by rw [hS]; exact_mod_cast n1
  have r2 : ((T%2^k : ℕ):ℝ) ≤ S := by rw [hS]; exact_mod_cast n2.le
  have r3 : (0:ℝ) ≤ ((T%2^k : ℕ):ℝ) := Nat.cast_nonneg _
  have pw : (2:ℝ)^288 = 2^(E+8)*S := by rw [hS, ← pow_add]; congr 1; omega
  refine ⟨T/2^k/2^160, (((T%2^k : ℕ):ℝ) + (2/π*2^288 - T))/S, ?_, ?_⟩
  · have : 2/π*2^(E+8)*S = (2^160*((T/2^k/2^160 : ℕ):ℝ) + bits E + (((T%2^k : ℕ):ℝ) + (2/π*2^288 - T))/S)*S := by
      rw [add_mul, div_mul_cancel₀ _ Sp.ne', mul_assoc, ← pw]
      linear_combination -r1
    exact mul_right_cancel₀ Sp.ne' this
  · have := abs_add_le ((T%2^k : ℕ):ℝ) (2/π*2^288 - T)
    rw [abs_of_nonneg r3] at this
    rw [abs_div, abs_of_pos Sp, div_le_iff₀ Sp]
    have e40 : (2:ℝ)^40 ≤ 2^14*S := by
      calc (2:ℝ)^40 = 2^14*2^26 := by norm_num
        _ ≤ _ := by gcongr
    norm_num at *; linarith

/-- The quadrant and the fraction. -/
theorem split_near {x : BitVec 32} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : ∃ (j : ℤ) (q : ℕ) (e : ℝ), q < 4 ∧
    q = (2^23 + x.toNat%2^23)*bits (x.toNat/2^23) % 2^160 / 2^158 ∧
    real x*(2/π) = 4*j + q + ((2^23 + x.toNat%2^23)*bits (x.toNat/2^23) % 2^158 / 2^32 : ℕ)/2^126 + e ∧ |e| ≤ 1/2^118 := by
  obtain ⟨a, d, ha, hd⟩ := bits_near (E := x.toNat/2^23) (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  have m1 : m < 2^24 := by omega
  obtain ⟨rx, -⟩ := code_real (a := x) (b := x.toNat/2^23) (m := m) (by omega) (by omega) (by omega) m1 (by omega)
  rw [← hm]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = m*bits (x.toNat/2^23) := ⟨_, rfl⟩
  rw [← hY]
  obtain ⟨b, hb⟩ : ∃ b, b = Y/2^160 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Y%2^158/2^32 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Y%2^32 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y%2^160/2^158 := ⟨_, rfl⟩
  have split : Y = 2^160*b + 2^158*q + 2^32*F + w := by omega
  have w32 : w < 2^32 := by omega
  refine ⟨m*a + b, q, (w + m*d)/2^158, by omega, hq, ?_, ?_⟩
  · rw [← hF]
    have key : real x*(2/π)*2^158 = m*(2^160*a + bits (x.toNat/2^23) + d) := by
      rw [← ha, rx, pow_add (2:ℝ) (x.toNat/2^23) 8]; ring
    have Yr : (m:ℝ)*bits (x.toNat/2^23) = 2^160*b + 2^158*q + 2^32*F + w := by exact_mod_cast hY ▸ split
    have : real x*(2/π)*2^158 = (4*((m*a + b : ℤ):ℝ) + q + F/2^126 + (w + m*d)/2^158)*2^158 := by
      rw [key]; push_cast; linear_combination Yr
    exact mul_right_cancel₀ (by positivity) this
  · have m2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m1.le
    have w2 : (w:ℝ) ≤ 2^32 := by exact_mod_cast w32.le
    have : |(m:ℝ)*d| ≤ 2^24*2^15 := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]; gcongr
    have := abs_add_le (w:ℝ) (m*d)
    rw [abs_of_nonneg (Nat.cast_nonneg w : (0:ℝ) ≤ w)] at this
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^158), div_le_div_iff₀ (by positivity) (by positivity)]
    have : |(w:ℝ) + m*d| ≤ 2^40 := by linarith [show (2:ℝ)^32 + 2^24*2^15 ≤ 2^40 by norm_num]
    calc _ ≤ (2:ℝ)^40*2^118 := by gcongr
      _ = _ := by norm_num

/-! ### The angle in pairs of words -/

theorem real_nat {w : BitVec 32} {n k : ℕ} (h : val w = (n:ℤ)*2^k) (hk : k ≤ 149) : real w = n/2^(149-k) := by
  unfold real
  rw [h, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
  congr 2; omega

theorem real_scaled {w v : BitVec 32} {s : ℕ} (h : 2*(val w*((2^s : ℕ) : ℤ) - val v).natAbs ≤ 2^s) :
    |real w - real v/2^s| ≤ 1/2^150 := by
  have c : (2:ℝ) * |(val w:ℝ)*2^s - val v| ≤ 2^s := by
    have : ((2*(val w*((2^s : ℕ) : ℤ) - val v).natAbs : ℕ):ℝ) ≤ ((2^s : ℕ):ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_natAbs] at this
    push_cast at this; exact this
  have S : (0:ℝ) < 2^s := by positivity
  have e : real w - real v/2^s = ((val w:ℝ)*2^s - val v)/(2^s*2^149) := by unfold real; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^s*2^149), div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show (2:ℝ)^150 = 2*2^149 by norm_num]
  nlinarith [c, (by positivity : (0:ℝ) < 2^149)]

theorem small_val {w : BitVec 32} (h : |real w| ≤ 2^51) : (val w).natAbs ≤ 2^200 := by
  unfold real at h
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity), ← pow_add] at h
  have : (((val w).natAbs : ℕ):ℝ) ≤ ((2^200 : ℕ):ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_ofNat]; exact h
  exact_mod_cast this

/-- The 64 bits `T` as a pair of words. -/
theorem parts_near {T : ℕ} (T0 : 2^63 ≤ T) (T1 : T < 2^64) : Fit ((1+1/2^17)*((T:ℝ)/2^64)) (parts (BitVec.ofNat 64 T)) ∧
    |dv (parts (BitVec.ofNat 64 T)) - (T:ℝ)/2^64| ≤ 3.02/2^48*((T:ℝ)/2^64) := by
  obtain ⟨a0, a1, a2, a3, e, h0, h1, h2, h3⟩ := parts_words (BitVec.ofNat 64 T)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt T1] at h0 h1 h2 h3
  have r0 := real_nat h0.2 (by decide)
  have r1 := real_nat h1.2 (by decide)
  have r2 := real_nat h2.2 (by decide)
  have r3 := real_nat h3.2 (by decide)
  simp only [Nat.reduceSub] at r0 r1 r2 r3
  obtain ⟨x0, hx0⟩ : ∃ x, x = T/2^48 := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, x = T/2^32%2^16 := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, x = T/2^16%2^16 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x, x = T%2^16 := ⟨_, rfl⟩
  rw [← hx0] at r0
  rw [← hx1] at r1
  rw [← hx2] at r2
  rw [← hx3] at r3
  have sum : (T:ℝ) = x0*2^48 + x1*2^32 + x2*2^16 + x3 := by
    have : T = x0*2^48 + x1*2^32 + x2*2^16 + x3 := by omega
    exact_mod_cast this
  have b0 : (2:ℝ)^15 ≤ x0 := by exact_mod_cast (show 2^15 ≤ x0 by omega)
  have b0' : (x0:ℝ) ≤ 2^16 := by exact_mod_cast (show x0 ≤ 2^16 by omega)
  have b1 : (x1:ℝ) ≤ 2^16 := by exact_mod_cast (show x1 ≤ 2^16 by omega)
  have b2 : (x2:ℝ) ≤ 2^16 := by exact_mod_cast (show x2 ≤ 2^16 by omega)
  have b3 : (x3:ℝ) ≤ 2^16 := by exact_mod_cast (show x3 ≤ 2^16 by omega)
  have p1 : (0:ℝ) ≤ x1 := Nat.cast_nonneg _
  have p2 : (0:ℝ) ≤ x2 := Nat.cast_nonneg _
  have p3 : (0:ℝ) ≤ x3 := Nat.cast_nonneg _
  have T0' : (2:ℝ)^63 ≤ T := by exact_mod_cast T0
  have T1' : (T:ℝ) ≤ 2^64 := by exact_mod_cast T1.le
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = T/2^64 := ⟨_, rfl⟩
  have τ0 : 1/2 ≤ τ := by rw [hτ, le_div_iff₀ (by positivity)]; norm_num at *; linarith
  have τ1 : τ ≤ 1 := by rw [hτ, div_le_iff₀ (by positivity)]; norm_num at *; linarith
  have all : real a0 + real a1 + (real a2 + real a3) = τ := by rw [r0, r1, r2, r3, hτ, sum]; norm_num; ring
  have n0 : 0 ≤ real a0 := by rw [r0]; positivity
  have n1 : 0 ≤ real a1 := by rw [r1]; positivity
  have n2 : 0 ≤ real a2 := by rw [r2]; positivity
  have n3 : 0 ≤ real a3 := by rw [r3]; positivity
  have m1 : real a1 ≤ 1/2^16 := by rw [r1, div_le_iff₀ (by positivity)]; exact b1.trans (by norm_num)
  have m2 : real a2 ≤ 1/2^32 := by rw [r2, div_le_iff₀ (by positivity)]; exact b2.trans (by norm_num)
  have m3 : real a3 ≤ 1/2^48 := by rw [r3, div_le_iff₀ (by positivity)]; exact b3.trans (by norm_num)
  rw [← hτ, e]
  obtain ⟨oa, ea⟩ := fast_real h0.1 h1.1 (by rw [abs_of_nonneg (by positivity)]; norm_num at *; linarith)
    (by rw [abs_of_nonneg n0, abs_of_nonneg n1]; norm_num at *; linarith)
  obtain ⟨f1, f2, eb, g1, g2⟩ := fast_any h2.1 h3.1 (by rw [abs_of_nonneg n2, abs_of_nonneg n3]; norm_num at *; linarith)
  rw [abs_of_nonneg n2, abs_of_nonneg n3] at eb g1 g2
  have Fa : Fit ((1+1/2^22)*τ) (asif_df_fast2sum a0 a1) := by
    refine Fit.of_ok oa (B := τ) ?_ (by linarith) (by linarith)
    rw [ea, abs_of_nonneg (by positivity)]; linarith
  have Fb : Fit (1/2^24) (asif_df_fast2sum a2 a3) := by
    refine ⟨f1, f2, ?_, ?_⟩ <;> norm_num at * <;> linarith
  obtain ⟨o, d⟩ := add_fit Fa Fb (by norm_num at *; linarith) (by norm_num at *; linarith)
  refine ⟨fit_mono o (by norm_num at *; linarith), ?_⟩
  have t1 := abs_sub_le (dv (asif_df_add (asif_df_fast2sum a0 a1) (asif_df_fast2sum a2 a3)))
    (dv (asif_df_fast2sum a0 a1) + dv (asif_df_fast2sum a2 a3)) τ
  have t2 : dv (asif_df_fast2sum a0 a1) + dv (asif_df_fast2sum a2 a3) - τ = dv (asif_df_fast2sum a2 a3) - (real a2 + real a3) := by
    rw [ea, ← all]; ring
  rw [t2] at t1
  have t3 : |dv (asif_df_fast2sum a2 a3) - (real a2 + real a3)| ≤ 1/2^70 := by norm_num at *; linarith
  norm_num at *; linarith

/-- The words of `turn`: three parts of `π/2`. -/
theorem half_pi : |real 0x3fc90fdb#32 + real 0xb33bbd2e#32 + real 0xa6f72ced#32 - π/2| ≤ 1/2^64 ∧
    real 0x3fc90fdb#32 = 13176795/2^23 ∧ |real 0xb33bbd2e#32| ≤ 1/2^24 ∧ |real 0xa6f72ced#32| ≤ 1/2^48 := by
  have v1 : val 0x3fc90fdb#32 = 13176795*2^126 := by decide +kernel
  have v2 : val 0xb33bbd2e#32 = -12303662*2^101 := by decide +kernel
  have v3 : val 0xa6f72ced#32 = -16198893*2^76 := by decide +kernel
  have r1 : real 0x3fc90fdb#32 = 13176795/2^23 := by unfold real; rw [v1]; norm_num
  have r2 : real 0xb33bbd2e#32 = -12303662/2^48 := by unfold real; rw [v2]; norm_num
  have r3 : real 0xa6f72ced#32 = -16198893/2^73 := by unfold real; rw [v3]; norm_num
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  refine ⟨?_, r1, ?_, ?_⟩
  · rw [r1, r2, r3, abs_le]; constructor <;> norm_num at * <;> linarith
  · rw [r2, abs_of_nonpos (by norm_num)]; norm_num
  · rw [r3, abs_of_nonpos (by norm_num)]; norm_num

/-- The angle for a pair near `±a`. -/
theorem turn_code {f : DF} {a z : ℝ} (a0 : 1/2^56 ≤ a) (a1 : a ≤ 1) (hf : Fit ((1+1/2^16)*a) f) (hz : |z| = a)
    (near : |dv f - z| ≤ 3.04/2^48*a) : Ok (turn f) ∧ |dv (turn f) - z*(π/2)| ≤ 10.3/2^48*(a*(π/2)) := by
  obtain ⟨hp, k1, k2, k3⟩ := half_pi
  have c1 := Real.pi_gt_d20
  have c2 := Real.pi_lt_d20
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨c, hc⟩ : ∃ c : DF, c = DF.mk 0x3fc90fdb#32 0xb33bbd2e#32 := ⟨_, rfl⟩
  have Fc : Fit (13176795/2^23) c := by
    rw [hc]
    refine ⟨by unfold finite; decide, by unfold finite; decide, ?_, ?_⟩
    · change |real 0x3fc90fdb#32| ≤ _; rw [k1, abs_of_pos (by norm_num)]
    · change |real 0xb33bbd2e#32| ≤ _; refine k2.trans ?_; norm_num
  have dc : |dv c + real 0xa6f72ced#32 - π/2| ≤ 1/2^64 := by rw [hc]; exact hp
  have hb := hf.big
  have hs := hf.small
  -- the size of the first word
  have big : (1-1/2^16)*a ≤ |real f.hi| := by
    have t1 := abs_sub_abs_le_abs_sub z (dv f)
    rw [abs_sub_comm, hz] at t1
    have t2 : |dv f| ≤ |real f.hi| + |real f.lo| := abs_add_le _ _
    norm_num at *; linarith
  have pr : real f.hi*real c.hi = real f.hi*(13176795/2^23) := by rw [hc]; change real f.hi*real 0x3fc90fdb#32 = _; rw [k1]
  have low : 1/2^60 ≤ (1+1/2^16)*a*(13176795/2^23) := by norm_num at *; linarith
  have high : (1+1/2^16)*a*(13176795/2^23) ≤ 2^60 := by norm_num at *; linarith
  obtain ⟨y, py⟩ := mul_pair hf Fc low high (by
    rw [pr, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 13176795/2^23)]; norm_num at *; linarith)
  obtain ⟨op, -⟩ := ok_of_pair py
  obtain ⟨fp, ep⟩ := mul_fit hf Fc low high
  -- the small third part
  have ub : |real f.hi*real 0xa6f72ced#32| ≤ 1/2^47*a := by
    rw [abs_mul]
    calc _ ≤ ((1+1/2^16)*a)*(1/2^48) := by gcongr
      _ ≤ _ := by norm_num; linarith
  obtain ⟨fu, eu⟩ := mul_real hf.hi (show finite 0xa6f72ced#32 by unfold finite; decide) (ub.trans (by norm_num at *; linarith))
  have uu : |real (fmul f.hi 0xa6f72ced#32)| ≤ 1/2^46*a := by
    have := abs_near eu
    norm_num at *; linarith
  have pb := fp.big
  have dp : |dv (asif_df_mul f c)| ≤ 1.6*a := by have := fit_dv fp; norm_num at *; linarith
  have pl : |real (asif_df_mul f c).lo| ≤ 1/2^24*(1.5709*a) := by
    refine op.small.trans ?_
    norm_num at *; linarith
  -- the first word of the product
  have ph : 1.5*a ≤ |real (asif_df_mul f c).hi| := by
    have t0 : |dv (asif_df_mul f c)| ≤ |real (asif_df_mul f c).hi| + |real (asif_df_mul f c).lo| := abs_add_le _ _
    have t1 := abs_sub_abs_le_abs_sub (dv f*dv c) (dv (asif_df_mul f c))
    rw [abs_sub_comm] at t1
    have t2 : (1-1/2^15)*a*1.57 ≤ |dv f*dv c| := by
      rw [abs_mul]
      have s1 : (1-1/2^15)*a ≤ |dv f| := by
        have := abs_sub_abs_le_abs_sub z (dv f)
        rw [abs_sub_comm, hz] at this
        norm_num at *; linarith
      have s2 : 1.57 ≤ |dv c| := by
        refine le_trans ?_ (le_abs_self _)
        have := abs_le.mp dc
        have := abs_le.mp k3
        norm_num at *; linarith
      exact mul_le_mul s1 s2 (by norm_num) (abs_nonneg _)
    norm_num at *; linarith
  have grow : 1.4*a ≤ |real (asif_df_mul f c).hi + real (fmul f.hi 0xa6f72ced#32)| := by
    have t := abs_sub_abs_le_abs_sub (real (asif_df_mul f c).hi) (-real (fmul f.hi 0xa6f72ced#32))
    rw [abs_neg, sub_neg_eq_add] at t
    norm_num at *; linarith
  obtain ⟨o, t, t1, -, -, et⟩ := addf_real op.hi op.lo (op.small.trans (by gcongr <;> norm_num)) fu
    (by norm_num at *; linarith) (by norm_num at *; linarith)
  have shape : turn f = asif_df_add_f (asif_df_mul f c) (fmul f.hi 0xa6f72ced#32) := by rw [hc]; rfl
  rw [shape]
  refine ⟨o, ?_⟩
  generalize dv (asif_df_add_f (asif_df_mul f c) (fmul f.hi 0xa6f72ced#32)) = R at *
  generalize real (fmul f.hi 0xa6f72ced#32) = u at *
  have e1 : |R - (dv (asif_df_mul f c) + u)| ≤ 1.01/2^48*(1.5709*a) := by norm_num at *; linarith
  have e2 : |(dv f - z)*dv c| ≤ 3.04/2^48*a*1.5708 := by
    rw [abs_mul]
    have : |dv c| ≤ 1.5708 := by
      have := fit_dv Fc
      norm_num at *; linarith
    gcongr
  have e3 : |z*(dv c + real 0xa6f72ced#32 - π/2)| ≤ a*(1/2^64) := by rw [abs_mul, hz]; gcongr
  have e4 : |(real f.hi - z)*real 0xa6f72ced#32| ≤ 1/2^15*a*(1/2^48) := by
    rw [abs_mul]
    have : |real f.hi - z| ≤ 1/2^15*a := by
      have t := abs_sub_le (real f.hi) (dv f) z
      have : real f.hi - dv f = -real f.lo := by unfold dv; ring
      rw [this, abs_neg] at t
      norm_num at *; linarith
    gcongr
  have whole : R - z*(π/2) = (R - (dv (asif_df_mul f c) + u)) + (dv (asif_df_mul f c) - dv f*dv c) + (dv f - z)*dv c +
      z*(dv c + real 0xa6f72ced#32 - π/2) + (u - real f.hi*real 0xa6f72ced#32) + (real f.hi - z)*real 0xa6f72ced#32 := by ring
  have t1' := abs_add_le ((R - (dv (asif_df_mul f c) + u)) + (dv (asif_df_mul f c) - dv f*dv c) + (dv f - z)*dv c +
      z*(dv c + real 0xa6f72ced#32 - π/2) + (u - real f.hi*real 0xa6f72ced#32)) ((real f.hi - z)*real 0xa6f72ced#32)
  have t2' := abs_add_le ((R - (dv (asif_df_mul f c) + u)) + (dv (asif_df_mul f c) - dv f*dv c) + (dv f - z)*dv c +
      z*(dv c + real 0xa6f72ced#32 - π/2)) (u - real f.hi*real 0xa6f72ced#32)
  have t3' := abs_add_le ((R - (dv (asif_df_mul f c) + u)) + (dv (asif_df_mul f c) - dv f*dv c) + (dv f - z)*dv c)
      (z*(dv c + real 0xa6f72ced#32 - π/2))
  have t4' := abs_add_le ((R - (dv (asif_df_mul f c) + u)) + (dv (asif_df_mul f c) - dv f*dv c)) ((dv f - z)*dv c)
  have t5' := abs_add_le (R - (dv (asif_df_mul f c) + u)) (dv (asif_df_mul f c) - dv f*dv c)
  rw [whole]
  have pa : 1.5707*a ≤ a*(π/2) := by rw [mul_comm]; gcongr; norm_num at *; linarith
  norm_num at *; linarith

theorem real_flip {A : ℝ} (n : Bool) (f : DF) : Fit A f → Fit A (signed f (cond n 1#32 0#32)) ∧
    dv (signed f (cond n 1#32 0#32)) = cond n (-1) 1 * dv f := by
  intro h
  cases n
  · exact ⟨h, by change dv f = 1*dv f; ring⟩
  · refine ⟨⟨finite_neg h.hi, finite_neg h.lo, ?_, ?_⟩, ?_⟩
    · change |real (fneg f.hi)| ≤ _; rw [real_neg, abs_neg]; exact h.big
    · change |real (fneg f.lo)| ≤ _; rw [real_neg, abs_neg]; exact h.small
    · change real (fneg f.hi) + real (fneg f.lo) = -1*dv f; rw [real_neg, real_neg]; unfold dv; ring

/-- What the reduction returns: the quadrant `q` and a pair for the rest `r`. -/
theorem reduce_near {x : BitVec 32} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    ∃ (j : ℤ) (q : ℕ) (r : ℝ), q < 4 ∧ (asif_bessel_payne_hanek x).1 = BitVec.ofNat 32 q ∧ real x = (4*j+q)*(π/2) + π/4 + r ∧
      1/2^36 ≤ |r| ∧ |r| ≤ (1+1/2^60)*(π/4) ∧ Ok (asif_bessel_payne_hanek x).2 ∧
      |dv (asif_bessel_payne_hanek x).2 - r| ≤ 10.4/2^48 * |r| := by
  obtain ⟨j, q, e, q4, hq, hx, he⟩ := split_near lo hi
  obtain ⟨F, G, s, neg, shape, hF, s55, l1, l2, big, sg⟩ := reduce_words lo hi
  rw [← hF] at hx
  rw [shape, ← hq]
  obtain ⟨T, hT⟩ : ∃ T, T = G*2^s/2^62 := ⟨_, rfl⟩
  rw [← hT] at l1 l2 ⊢
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2^s := ⟨_, rfl⟩
  have S1 : 1 ≤ S := by rw [hS]; exact one_le_pow₀ (by norm_num)
  have S2 : S ≤ 2^55 := by rw [hS]; exact pow_le_pow_right₀ (by norm_num) s55
  have Sp : 0 < S := by linarith
  -- the leading bits
  have flo : |(T:ℝ)/2^64 - G/2^126*S| ≤ 1/2^64 := by
    have a1 : T*2^62 ≤ G*2^s := by rw [hT]; exact Nat.div_mul_le_self _ _
    have a2 : G*2^s < (T+1)*2^62 := by generalize G*2^s = n at hT; omega
    have b1 : (T:ℝ)*2^62 ≤ G*S := by rw [hS]; exact_mod_cast a1
    have b2 : (G:ℝ)*S ≤ (T+1)*2^62 := by rw [hS]; exact_mod_cast a2.le
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have T0 : (2:ℝ)^63 ≤ T := by exact_mod_cast l1
  have T1 : (T:ℝ) ≤ 2^64 := by exact_mod_cast l2.le
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = T/2^64 := ⟨_, rfl⟩
  have τ0 : 1/2 ≤ τ := by rw [hτ, le_div_iff₀ (by positivity)]; norm_num at *; linarith
  have τ1 : τ ≤ 1 := by rw [hτ, div_le_iff₀ (by positivity)]; norm_num at *; linarith
  obtain ⟨pf, pn⟩ := parts_near l1 l2
  rw [← hτ] at pf pn flo
  generalize parts (BitVec.ofNat 64 T) = f at *
  have fb := pf.big
  have fl := pf.small
  obtain ⟨g1, g2, g3, g4⟩ := scaled_words pf.hi pf.lo (small_val (by norm_num at *; linarith)) (small_val (by norm_num at *; linarith)) s55
  have h3 := real_scaled g3
  have h4 := real_scaled g4
  rw [← hS] at h3 h4
  generalize scaled f (BitVec.ofNat 32 s) = g at *
  obtain ⟨a, ha⟩ : ∃ a, a = τ/S := ⟨_, rfl⟩
  have a0 : 1/2^56 ≤ a := by
    rw [ha, le_div_iff₀ Sp]; norm_num at *; linarith
  have a1 : a ≤ 1 := by rw [ha, div_le_one₀ Sp]; linarith
  have by_S {u c : ℝ} (h : |u| ≤ c*τ) : |u/S| ≤ c*a := by
    rw [abs_div, abs_of_pos Sp, ha, ← mul_div_assoc]; gcongr
  have gf : Fit ((1+1/2^16)*a) g := by
    have k1 := by_S (u := real f.hi) (c := 1+1/2^17) fb
    have k2 := by_S (u := real f.lo) (c := (1+1/2^9)/2^24*(1+1/2^17)) (by linarith)
    refine ⟨g1, g2, ?_, ?_⟩
    · have := abs_near h3; norm_num at *; linarith
    · have := abs_near h4; norm_num at *; linarith
  have gn : |dv g - a| ≤ 3.03/2^48*a := by
    have k := by_S pn
    rw [sub_div, ← ha] at k
    have t : dv g - a = (real g.hi - real f.hi/S) + (real g.lo - real f.lo/S) + (dv f/S - a) := by unfold dv; ring
    have t1 := abs_add_le ((real g.hi - real f.hi/S) + (real g.lo - real f.lo/S)) (dv f/S - a)
    have t2 := abs_add_le (real g.hi - real f.hi/S) (real g.lo - real f.lo/S)
    rw [t]; norm_num at *; linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = cond neg (-1) 1 := ⟨_, rfl⟩
  have σ1 : |σ| = 1 := by rw [hσ]; cases neg <;> simp
  obtain ⟨sf, sd⟩ := real_flip neg g gf
  rw [← hσ] at sd
  obtain ⟨o, near⟩ := turn_code a0 a1 sf (z := σ*a) (by rw [abs_mul, σ1, one_mul, abs_of_nonneg (by linarith [show (0:ℝ) < 1/2^56 by positivity])])
    (by rw [sd, ← mul_sub, abs_mul, σ1, one_mul]; norm_num at *; linarith)
  -- the true rest
  have Fr : (F:ℝ)/2^126 = 1/2 + σ*(G/2^126) := by
    have : ((F:ℤ):ℝ) - 2^125 = σ*G := by
      have := congrArg (Int.cast (R := ℝ)) sg
      rw [hσ]
      cases neg <;> · simp only [Bool.cond_true, Bool.cond_false] at *; push_cast at *; linarith
    have e2 : (F:ℝ) = 2^125 + σ*G := by push_cast at this; linarith
    rw [e2]; norm_num; ring
  have ga : |(G:ℝ)/2^126 - a| ≤ 1/2^63*a := by
    have : (G:ℝ)/2^126 - a = -(τ - G/2^126*S)/S := by rw [ha]; field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos Sp, ha, ← mul_div_assoc]
    gcongr; norm_num at *; linarith
  have c1 := Real.pi_gt_d20
  have c2 := Real.pi_lt_d20
  have G0 : (2:ℝ)^91 ≤ G := by exact_mod_cast big
  have aa : 1/2^35*(1-1/2^60) ≤ a := by
    have := (abs_le.mp ga).2
    have : (1:ℝ)/2^35 ≤ G/2^126 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (1:ℝ)*2^126 = 2^91*2^35 := by norm_num
        _ ≤ _ := by gcongr
    norm_num at *; linarith
  have F1 : (F:ℝ)/2^126 ≤ 1 := by
    rw [div_le_one₀ (by positivity)]
    exact_mod_cast (show F ≤ 2^126 by omega)
  have F0 : 0 ≤ (F:ℝ)/2^126 := by positivity
  have aH : (G:ℝ)/2^126 ≤ 1/2 := by
    have : |σ*((G:ℝ)/2^126)| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, σ1, one_mul] at this
    exact (le_abs_self _).trans this
  refine ⟨j, q, (σ*(G/2^126) + e)*(π/2), q4, rfl, ?_, ?_⟩
  · have : real x = real x*(2/π)*(π/2) := by field_simp
    rw [this, hx, Fr]; ring
  have rn : |(σ*(G/2^126) + e) - σ*a| ≤ 1/2^62*a := by
    have t : (σ*(G/2^126) + e) - σ*a = σ*(G/2^126 - a) + e := by ring
    have := abs_add_le (σ*(G/2^126 - a)) e
    rw [abs_mul, σ1, one_mul] at this
    rw [t]; norm_num at *; linarith
  have sa : |σ*a| = a := by rw [abs_mul, σ1, one_mul, abs_of_nonneg (by linarith [show (0:ℝ) < 1/2^56 by positivity])]
  generalize σ*(G/2^126) + e = v at *
  have v1 : |v| ≤ (1+1/2^62)*a := by have := abs_near rn; rw [sa] at this; linarith
  have v0 : (1-1/2^62)*a ≤ |v| := by
    have := abs_sub_abs_le_abs_sub (σ*a) v
    rw [abs_sub_comm, sa] at this; linarith
  have P : (0:ℝ) < π/2 := by positivity
  rw [abs_mul, abs_of_pos P]
  refine ⟨?_, ?_, o, ?_⟩
  · calc (1:ℝ)/2^36 ≤ (1/2^36)*(π/2) := by norm_num at *; linarith
      _ ≤ _ := by gcongr; norm_num at *; linarith
  · rw [show (1+1/2^60)*(π/4) = ((1+1/2^60)*(1/2))*(π/2) by ring]
    gcongr
    have := (abs_le.mp ga).1
    norm_num at *; linarith
  · have t := abs_sub_le (dv (turn (signed g (cond neg 1#32 0#32)))) (σ*a*(π/2)) (v*(π/2))
    have t2 : σ*a*(π/2) - v*(π/2) = -((v - σ*a)*(π/2)) := by ring
    rw [t2, abs_neg, abs_mul, abs_of_pos P] at t
    have t3 : |v - σ*a| * (π/2) ≤ 1/2^62*(a*(π/2)) := by rw [← mul_assoc]; gcongr
    have t4 : (1-1/2^62)*(a*(π/2)) ≤ |v| * (π/2) := by rw [← mul_assoc]; gcongr
    have X0 : 0 ≤ a*(π/2) := mul_nonneg ((by positivity : (0:ℝ) ≤ 1/2^56).trans a0) P.le
    norm_num at *; linarith

end AsIfReal.BesselJ
