import AsIfReal.BesselJTurn
import AsIf.MathCore.TrigReduce

/-!
The distance of a binary32 number from the multiples of `π/2`, and the error of `asif_mc_payne_hanek`.
-/

namespace AsIfReal.Trig.Reduce
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselJ.Run AsIf.Trig.Reduce Softsign AsIfReal.Erf AsIfReal.BesselI
open AsIfReal.BesselJ (two_over_pi turn_code real_flip)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The distance from the multiples of `π/2` -/

/-- The part of `x*2/π` below a multiple of four, in units of `2^-158`. -/
theorem bits_real {E : ℕ} (E1 : E < 255) : ∃ (a : ℕ) (d : ℝ), 2/π*2^(E+8) = 2^160*a + bits E + d ∧ |d| ≤ 2^15 := by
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

theorem apart_big {x : BitVec 32} (lo : 0x3f000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (k : ℤ) :
    1/2^30 ≤ |real x - k*(π/2)| := by
  obtain ⟨a, d, ha, hd⟩ := bits_real (E := x.toNat/2^23) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  have m1 : m < 2^24 := by omega
  obtain ⟨rx, -⟩ := code_real (a := x) (b := x.toNat/2^23) (m := m) (by omega) (by omega) (by omega) m1 (by omega)
  have g := gap (E := x.toNat/2^23) (m := m) (by omega) (by omega) (by omega) m1 (k - 4*m*a)
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (m:ℤ)*bits (x.toNat/2^23) - (k - 4*m*a)*2^158 := ⟨_, rfl⟩
  rw [← hD] at g
  have gr : (3:ℝ)*2^126 ≤ |(D:ℝ)| := by
    rw [abs_int]
    have : ((low : ℕ) : ℝ) ≤ ((D.natAbs : ℕ):ℝ) := by exact_mod_cast g
    rw [show ((low : ℕ) : ℝ) = 3*2^126 by unfold low; norm_num] at this
    exact this
  have Dr : (D:ℝ) = m*bits (x.toNat/2^23) - (k - 4*m*a)*2^158 := by rw [hD]; push_cast; ring
  have key : (real x*(2/π) - k)*2^158 = D + m*d := by
    have : real x*(2/π)*2^158 = m*(2^160*a + bits (x.toNat/2^23) + d) := by
      rw [← ha, rx, pow_add (2:ℝ) (x.toNat/2^23) 8]; ring
    rw [sub_mul, this, Dr]; ring
  have md : |(m:ℝ)*d| ≤ 2^24*2^15 := by
    have m2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m1.le
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]; gcongr
  have t := abs_sub_abs_le_abs_sub (D:ℝ) (-(m*d))
  rw [abs_neg, sub_neg_eq_add, ← key, abs_mul (real x*(2/π) - k), abs_of_pos (by positivity : (0:ℝ) < 2^158)] at t
  have big : 3/2^32*(1-1/2^80) ≤ |real x*(2/π) - k| := by
    rw [← mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 2^158)]
    refine le_trans ?_ ((sub_le_sub gr md).trans t)
    norm_num
  have e : real x - k*(π/2) = (real x*(2/π) - k)*(π/2) := by field_simp
  have p3 := Real.pi_gt_d2
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < π/2)]
  calc (1:ℝ)/2^30 ≤ 3/2^32*(1-1/2^80)*(3.14/2) := by norm_num
    _ ≤ _ := by gcongr

/-- **No binary32 number from `2^-12` on is closer than `2^-30` to a multiple of `π/2`.** -/
theorem far_from_multiples {x : BitVec 32} (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (k : ℤ) :
    1/2^30 ≤ |real x - k*(π/2)| := by
  by_cases c : 0x3f000000 ≤ x.toNat
  · exact apart_big c hi k
  obtain ⟨rx, -⟩ := code_real (a := x) (b := x.toNat/2^23) (m := 2^23 + x.toNat%2^23) (by omega) (by omega) (by omega) (by omega) (by omega)
  have m0 : (2:ℝ)^23 ≤ ((2^23 + x.toNat%2^23 : ℕ):ℝ) := by exact_mod_cast (show 2^23 ≤ 2^23 + x.toNat%2^23 by omega)
  have m1 : ((2^23 + x.toNat%2^23 : ℕ):ℝ) ≤ 2^24 := by exact_mod_cast (show 2^23 + x.toNat%2^23 ≤ 2^24 by omega)
  have p0 : (2:ℝ)^115 ≤ 2^(x.toNat/2^23) := pow_le_pow_right₀ (by norm_num) (by omega)
  have p1 : (2:ℝ)^(x.toNat/2^23) ≤ 2^125 := pow_le_pow_right₀ (by norm_num) (by omega)
  have l : 1/2^12 ≤ real x := by
    rw [rx, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1:ℝ)*2^150 = 2^23*2^115*2^12 := by norm_num
      _ ≤ _ := by gcongr
  have u : real x ≤ 1/2 := by
    rw [rx, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (2:ℝ)^24*2^125*2 := by gcongr
      _ = _ := by norm_num
  have p3 := Real.pi_gt_three
  rcases lt_trichotomy k 0 with h | h | h
  · have : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have : (k:ℝ)*(π/2) ≤ -1*(π/2) := by gcongr
    refine le_trans ?_ (le_abs_self _)
    norm_num at *; linarith
  · subst h
    refine le_trans ?_ (le_abs_self _)
    norm_num at *; linarith
  · have : (1:ℝ) ≤ k := by exact_mod_cast h
    have : 1*(π/2) ≤ (k:ℝ)*(π/2) := by gcongr
    refine le_trans ?_ (neg_le_abs _)
    norm_num at *; linarith

/-! ### `asif_mc_payne_hanek` -/

/-- The quadrant and the first 64 bits of the fraction. -/
theorem split_near {x : BitVec 32} (lo : 0x47000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) {Y q F : ℕ}
    (hY : Y = (2^23 + x.toNat%2^23)*(bits (x.toNat/2^23)/2^32)) (hq : q = Y%2^128/2^126) (hF : F = Y%2^126/2^62) :
    ∃ (j : ℤ) (e : ℝ), real x*(2/π) = 4*j + q + F/2^64 + e ∧ |e| ≤ 1.001/2^64 := by
  obtain ⟨a, d, ha, hd⟩ := bits_real (E := x.toNat/2^23) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  have m1 : m < 2^24 := by omega
  obtain ⟨rx, -⟩ := code_real (a := x) (b := x.toNat/2^23) (m := m) (by omega) (by omega) (by omega) m1 (by omega)
  rw [← hm] at hY
  obtain ⟨w, hw⟩ : ∃ w, w = bits (x.toNat/2^23)%2^32 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = bits (x.toNat/2^23)/2^32 := ⟨_, rfl⟩
  have bs : bits (x.toNat/2^23) = 2^32*P + w := by omega
  rw [← hP] at hY
  obtain ⟨b, hb⟩ : ∃ b, b = Y/2^128 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Y%2^62 := ⟨_, rfl⟩
  have split : Y = 2^128*b + 2^126*q + 2^62*F + v := by omega
  have w32 : w < 2^32 := by omega
  have v62 : v < 2^62 := by omega
  refine ⟨m*a + b, (2^32*v + m*w + m*d)/2^158, ?_, ?_⟩
  · have key : real x*(2/π)*2^158 = m*(2^160*a + bits (x.toNat/2^23) + d) := by
      rw [← ha, rx, pow_add (2:ℝ) (x.toNat/2^23) 8]; ring
    have Br : (bits (x.toNat/2^23) : ℝ) = 2^32*P + w := by exact_mod_cast bs
    have Yr : (m:ℝ)*P = 2^128*b + 2^126*q + 2^62*F + v := by exact_mod_cast hY ▸ split
    have : real x*(2/π)*2^158 = (4*((m*a + b : ℤ):ℝ) + q + F/2^64 + (2^32*v + m*w + m*d)/2^158)*2^158 := by
      rw [key, Br]; push_cast; linear_combination 2^32*Yr
    exact mul_right_cancel₀ (by positivity) this
  · have m2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m1.le
    have w2 : (w:ℝ) ≤ 2^32 := by exact_mod_cast w32.le
    have v2 : (v:ℝ) ≤ 2^62 := by exact_mod_cast v62.le
    have b1 : |(m:ℝ)*d| ≤ 2^24*2^15 := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]; gcongr
    have b2 : (m:ℝ)*w ≤ 2^24*2^32 := by gcongr
    have b3 : (0:ℝ) ≤ 2^32*v + m*w := by positivity
    have := abs_add_le ((2:ℝ)^32*v + m*w) (m*d)
    rw [abs_of_nonneg b3] at this
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^158), div_le_iff₀ (by positivity)]
    calc _ ≤ (2:ℝ)^32*2^62 + 2^24*2^32 + 2^24*2^15 := by linarith
      _ ≤ _ := by norm_num

/-- `FastTwoSum` of two neighbouring parts of 16 bits. -/
theorem join_parts {a b : W} {n m g : ℕ} (fa : finite a) (fb : finite b) (ea : val a = (n:ℤ)*2^(g+16)) (eb : val b = (m:ℤ)*2^g)
    (n1 : n < 2^16) (m1 : m < 2^16) (g1 : g ≤ 133) :
    Ok (asif_df_fast2sum a b) ∧ dv (asif_df_fast2sum a b) = ((n*2^16 + m : ℕ):ℝ)*2^g/2^149 := by
  have G : 2^g ≤ 2^133 := Nat.pow_le_pow_right (by decide) g1
  have pw : (2:ℤ)^(g+16) = 2^g*2^16 := pow_add _ _ _
  have cast : (2:ℤ)^g = ((2^g : ℕ):ℤ) := by push_cast; rfl
  have s : val a + val b = ((n*2^16 + m : ℕ):ℤ)*2^g := by rw [ea, eb, pw]; push_cast; ring
  have small : (val a + val b).natAbs ≤ 2^276 := by
    rw [s, Int.natAbs_mul, cast, Int.natAbs_natCast, Int.natAbs_natCast]
    calc _ ≤ 2^32*2^133 := Nat.mul_le_mul (by omega) G
      _ ≤ _ := by norm_num
  have order : (val b).natAbs ≤ (val a).natAbs ∨ val a = 0 := by
    rcases Nat.eq_zero_or_pos n with z | p
    · right; rw [ea, z]; simp
    · left
      rw [ea, eb, pw, cast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
      change m*2^g ≤ n*(2^g*2^16)
      calc m*2^g ≤ 1*2^16*2^g := Nat.mul_le_mul_right _ (by omega)
        _ ≤ n*2^16*2^g := by gcongr; exact p
        _ = _ := by ring
  have o := ok_of_pair (pair_fast fa fb (fadd_finite fa fb small) order)
  refine ⟨o.1, o.2.trans ?_⟩
  rw [s]; push_cast; ring

/-- 64 bits as a pair of words. -/
theorem parts_real {T : ℕ} (T0 : 2^20 ≤ T) (T1 : T < 2^64) : Fit ((1+1/2^17)*((T:ℝ)/2^64)) (parts (BitVec.ofNat 64 T)) ∧
    |dv (parts (BitVec.ofNat 64 T)) - (T:ℝ)/2^64| ≤ 3.02/2^48*((T:ℝ)/2^64) := by
  obtain ⟨a0, a1, a2, a3, e, h0, h1, h2, h3⟩ := parts_words (BitVec.ofNat 64 T)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt T1] at h0 h1 h2 h3
  obtain ⟨o1, d1⟩ := join_parts (g := 117) h0.1 h1.1 h0.2 h1.2 (by omega) (by omega) (by decide)
  obtain ⟨o2, d2⟩ := join_parts (g := 85) h2.1 h3.1 h2.2 h3.2 (by omega) (by omega) (by decide)
  obtain ⟨y1, hy1⟩ : ∃ y, y = T/2^48*2^16 + T/2^32%2^16 := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, y = T/2^16%2^16*2^16 + T%2^16 := ⟨_, rfl⟩
  rw [← hy1] at d1
  rw [← hy2] at d2
  have sum : (T:ℝ) = y1*2^32 + y2 := by exact_mod_cast (show T = y1*2^32 + y2 by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = y1/2^32 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = y2/2^64 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have d1 : dv (asif_df_fast2sum a0 a1) = A := by rw [d1, hA]; norm_num; ring
  have d2 : dv (asif_df_fast2sum a2 a3) = B := by rw [d2, hB]; norm_num; ring
  have AB : (T:ℝ)/2^64 = A + B := by rw [sum, hA, hB]; norm_num; ring
  have lo : 1/2^44 ≤ A + B := by
    rw [← AB, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2:ℝ)^20 ≤ T := by exact_mod_cast T0
    calc (1:ℝ)*2^64 = 2^20*2^44 := by norm_num
      _ ≤ _ := by gcongr
  have hi : A + B ≤ 1 := by
    rw [← AB, div_le_one₀ (by positivity)]; exact_mod_cast T1.le
  have Fa : Fit (A*(1+1/2^22)) (asif_df_fast2sum a0 a1) := Fit.of_ok o1 (B := A) (by rw [d1, abs_of_nonneg A0]) le_rfl A0
  have Fb : Fit (B*(1+1/2^22)) (asif_df_fast2sum a2 a3) := Fit.of_ok o2 (B := B) (by rw [d2, abs_of_nonneg B0]) le_rfl B0
  have s : A*(1+1/2^22) + B*(1+1/2^22) = (A+B)*(1+1/2^22) := by ring
  obtain ⟨o, d⟩ := add_fit Fa Fb (by rw [s]; norm_num at *; linarith) (by rw [s]; norm_num at *; linarith)
  rw [s] at o d
  rw [d1, d2] at d
  rw [AB, e]
  refine ⟨fit_mono o (by norm_num at *; linarith), d.trans ?_⟩
  norm_num at *; linarith

theorem turn_near {T : ℕ} (neg : Bool) {e t : ℝ} (T1 : T ≤ 2^63) (he : |e| ≤ 1.001/2^64)
    (ht : t = (cond neg (-1) 1*((T:ℝ)/2^64) + e)*(π/2)) (far : 1/2^30 ≤ |t|) :
    |t| ≤ (1+1/2^50)*(π/4) ∧ Ok (turn (signed (parts (BitVec.ofNat 64 T)) (cond neg 1#32 0#32))) ∧
      |dv (turn (signed (parts (BitVec.ofNat 64 T)) (cond neg 1#32 0#32))) - t| ≤ 10.4/2^48 * |t| + 1/2^63 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = cond neg (-1) 1 := ⟨_, rfl⟩
  have σ1 : |σ| = 1 := by rw [hσ]; cases neg <;> simp
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (T:ℝ)/2^64 := ⟨_, rfl⟩
  have a0' : 0 ≤ a := by rw [ha]; positivity
  have sa : |σ*a| = a := by rw [abs_mul, σ1, one_mul, abs_of_nonneg a0']
  rw [← hσ, ← ha] at ht
  have c1 := Real.pi_gt_d2
  have c2 := Real.pi_lt_d2
  have P : (0:ℝ) < π/2 := by positivity
  have te : |t| = |σ*a + e| * (π/2) := by rw [ht, abs_mul, abs_of_pos P]
  have near : |t - σ*a*(π/2)| ≤ 1.58/2^64 := by
    rw [show t - σ*a*(π/2) = e*(π/2) by rw [ht]; ring, abs_mul, abs_of_pos P]
    calc |e| * (π/2) ≤ (1.001/2^64*(3.15/2) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have up := abs_add_le (σ*a) e
  rw [sa] at up
  have aH : a ≤ 1/2 := by
    rw [ha, div_le_iff₀ (by positivity)]
    have : (T:ℝ) ≤ 2^63 := by exact_mod_cast T1
    exact this.trans (by norm_num)
  have a32 : 1/2^32 ≤ a := by
    have : 1/2^30 ≤ (a + 1.001/2^64)*(3.15/2) := by
      rw [te] at far
      refine far.trans ?_
      gcongr
      · exact up.trans (by gcongr)
    norm_num at *; linarith
  have T0 : 2^20 ≤ T := by
    have : (2:ℝ)^32 ≤ T := by
      rw [ha, div_le_div_iff₀ (by positivity) (by positivity)] at a32
      exact le_of_mul_le_mul_right (by linarith [show (2:ℝ)^32*2^32 = 1*2^64 by norm_num] : (2:ℝ)^32*2^32 ≤ T*2^32) (by positivity)
    have : 2^32 ≤ T := by exact_mod_cast this
    omega
  obtain ⟨pf, pn⟩ := parts_real T0 (by omega)
  rw [← ha] at pf pn
  obtain ⟨sf, sd⟩ := real_flip neg _ pf
  rw [← hσ] at sd
  obtain ⟨o, d⟩ := turn_code (a := a) (z := σ*a) (le_trans (by norm_num) a32) (by linarith) (fit_mono sf (by gcongr <;> norm_num)) sa
    (by rw [sd, ← mul_sub, abs_mul, σ1, one_mul]; refine pn.trans ?_; gcongr; norm_num)
  refine ⟨?_, o, ?_⟩
  · rw [te]
    calc |σ*a + e| * (π/2) ≤ (1/2 + 1.001/2^64)*(π/2) := by gcongr; exact up.trans (add_le_add aH he)
      _ ≤ ((1+1/2^50)*(1/2))*(π/2) := by gcongr; norm_num
      _ = _ := by ring
  · have t1 := abs_sub_le (dv (turn (signed (parts (BitVec.ofNat 64 T)) (cond neg 1#32 0#32)))) (σ*a*(π/2)) t
    rw [abs_sub_comm (σ*a*(π/2))] at t1
    have t2 := abs_sub_abs_le_abs_sub (σ*a*(π/2)) t
    rw [abs_sub_comm (σ*a*(π/2)), abs_mul, sa, abs_of_pos P] at t2
    norm_num at *; linarith

/-- **`asif_mc_payne_hanek`**: the quadrant, and the rest up to a relative error and the cut after 64 bits. -/
theorem payne_near {x : BitVec 32} (lo : 0x47000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : ∃ (k : ℤ) (q : ℕ) (t : ℝ), q < 4 ∧
    k%4 = q ∧ (asif_mc_payne_hanek x).1 = BitVec.ofNat 32 q ∧ real x = k*(π/2) + t ∧ |t| ≤ (1+1/2^50)*(π/4) ∧
      Ok (asif_mc_payne_hanek x).2 ∧ |dv (asif_mc_payne_hanek x).2 - t| ≤ 10.4/2^48 * |t| + 1/2^63 := by
  obtain ⟨Y, q, F, hY, hq, hF, shape⟩ := reduce_words lo hi
  obtain ⟨j, e, hx, he⟩ := split_near lo hi hY hq hF
  have q4 : q < 4 := by omega
  have F64 : F < 2^64 := by omega
  have back : real x = real x*(2/π)*(π/2) := by field_simp
  have far := far_from_multiples (Nat.le_trans (by decide) lo) hi
  rcases shape with ⟨F1, s⟩ | ⟨F1, s⟩
  · have xe : real x = ((4*j + q : ℤ):ℝ)*(π/2) + (cond false (-1) 1*((F:ℝ)/2^64) + e)*(π/2) := by
      rw [back, hx, Bool.cond_false]; push_cast; ring
    have f := far (4*j + q)
    rw [show real x - ((4*j + q : ℤ):ℝ)*(π/2) = (cond false (-1) 1*((F:ℝ)/2^64) + e)*(π/2) by rw [xe]; ring] at f
    have n := turn_near false F1.le he rfl f
    rw [s]
    exact ⟨4*j + q, q, _, q4, by omega, rfl, xe, n⟩
  · have Fr : (F:ℝ)/2^64 = 1 - ((2^64-F : ℕ):ℝ)/2^64 := by
      rw [Nat.cast_sub F64.le]; push_cast; field_simp; ring
    have xe : real x = ((4*j + q + 1 : ℤ):ℝ)*(π/2) + (cond true (-1) 1*(((2^64-F : ℕ):ℝ)/2^64) + e)*(π/2) := by
      rw [back, hx, Bool.cond_true, Fr]; push_cast; ring
    have f := far (4*j + q + 1)
    rw [show real x - ((4*j + q + 1 : ℤ):ℝ)*(π/2) = (cond true (-1) 1*(((2^64-F : ℕ):ℝ)/2^64) + e)*(π/2) by rw [xe]; ring] at f
    have n := turn_near true (by omega) he rfl f
    rw [s]
    exact ⟨4*j + q + 1, (q+1)%4, _, by omega, by omega, rfl, xe, n⟩

end AsIfReal.Trig.Reduce
