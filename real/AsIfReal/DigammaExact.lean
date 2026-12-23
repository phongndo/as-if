import AsIfReal.StirlingPairs
import AsIfReal.TrigammaPairs
import AsIfReal.BesselITight

/-! Operations of `as_if_digammaf_cr` that are exact: moving and scaling the argument of a polynomial. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {r : DF} {w q : W}

theorem low_nat (o : Ok r) : 2^24 * (val r.lo).natAbs ≤ (val r.hi).natAbs := by
  have s := o.small
  unfold real at s
  rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity),
    abs_int, abs_int, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at s
  exact_mod_cast s

theorem nat_real {n : ℕ} : |real w| = (n:ℝ)/2^149 ↔ (val w).natAbs = n := by
  unfold real
  rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_left_inj₀ (by positivity)]
  exact Nat.cast_inj

theorem nat_le {n : ℕ} : |real w| ≤ (n:ℝ)/2^149 ↔ (val w).natAbs ≤ n := by
  unfold real
  rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

theorem le_nat {n : ℕ} : (n:ℝ)/2^149 ≤ |real w| ↔ n ≤ (val w).natAbs := by
  unfold real
  rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

/-- Adding a word to a pair is exact when the sum of the high words is. -/
theorem shift (t : ℕ) (o : Ok r) (fq : finite q) (g : 2^(t+23) ≤ (val r.hi).natAbs) (top : (val r.hi).natAbs ≤ 2^(t+24))
    (hq : (2^t : ℤ) ∣ val q) (small : (val r.hi + val q).natAbs ≤ 2^(t+24)) (t1 : t ≤ 200) (big : |real r.hi| + |real q| ≤ 2^100) :
    Pair (val r.hi + val q + val r.lo) (asif_df_add_f r q) ∧ dv (asif_df_add_f r q) = dv r + real q := by
  have d : (2^t : ℤ) ∣ val r.hi := by
    have := AsIf.Exp2.grain o.hi g
    exact Int.natCast_dvd.mpr (by simpa using this) |>.trans (dvd_refl _)
  obtain ⟨m, hm⟩ := dvd_add d hq
  have p : 0 < 2^t := Nat.pow_pos (by decide)
  have n : (val r.hi + val q).natAbs = m.natAbs*2^t := by rw [hm, Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_comm _ _
  have fit : Fits F (val r.hi + val q) := fits_of m.natAbs t n (by
    rw [n, pow_add, Nat.mul_comm (2^t)] at small; exact Nat.le_of_mul_le_mul_right small p) (by omega)
  obtain ⟨f, e⟩ := fadd_exact o.hi fq fit
  have two := two_pair o.hi fq (big.trans (by norm_num))
  have z : val (asif_df_2sum r.hi q).lo = 0 := by
    have := two.sum
    have : val (asif_df_2sum r.hi q).hi = val r.hi + val q := e
    omega
  obtain ⟨f2, e2⟩ := fadd_exact two.lo o.lo (by rw [z, Int.zero_add]; exact fits o.lo)
  rw [z, Int.zero_add] at e2
  have l := low_nat o
  have order : (val (fadd (asif_df_2sum r.hi q).lo r.lo)).natAbs ≤ (val (asif_df_2sum r.hi q).hi).natAbs ∨
      val (asif_df_2sum r.hi q).hi = 0 := by
    rw [e2, show val (asif_df_2sum r.hi q).hi = val r.hi + val q from e]
    by_cases c : m = 0
    · right; rw [hm, c, mul_zero]
    · left
      rw [n]
      have : 1*2^t ≤ m.natAbs*2^t := Nat.mul_le_mul_right _ (by omega)
      have : 2^24 * (val r.lo).natAbs ≤ 2^24*2^t := l.trans (top.trans (by rw [pow_add, Nat.mul_comm]))
      omega
  have sum : real (asif_df_2sum r.hi q).hi + real (fadd (asif_df_2sum r.hi q).lo r.lo) = dv r + real q := by
    unfold dv real
    rw [e2, show val (asif_df_2sum r.hi q).hi = val r.hi + val q from e]; push_cast; ring
  have b := o.small
  have b1 : |dv r + real q| ≤ 2^101 := by
    have t1 := abs_add_le (dv r) (real q)
    have t2 : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
    have := abs_nonneg (real q)
    norm_num [-abs_nonneg] at *; linarith
  have P := pair_fast two.hi f2 (add_real two.hi f2 (by rw [sum]; exact b1.trans (by norm_num))).1 order
  rw [show val (asif_df_2sum r.hi q).hi = val r.hi + val q from e, e2] at P
  refine ⟨P, ?_⟩
  have := (ok_of_pair P).2
  change dv (asif_df_add_f r q) = _ at this
  rw [this]; unfold dv real; push_cast; ring

/-- Scaling a pair by a power of two is exact. -/
theorem times {x y : ℤ} (o : Ok r) (fq : finite q) (e1 : val r.hi*val q = x*2^149) (f1 : Fits F x)
    (e2 : val r.lo*val q = y*2^149) (f2 : Fits F y) (big : x.natAbs ≤ 2^270) :
    Pair (x+y) (asif_df_mul_f r q) ∧ dv (asif_df_mul_f r q) = dv r*real q := by
  obtain ⟨g1, v1⟩ : finite (fmul r.hi q) ∧ val (fmul r.hi q) = x := EFT.Lane.mul_exact o.hi fq e1 f1
  obtain ⟨g2, v2⟩ : finite (fmaf r.hi q (fneg (fmul r.hi q))) ∧ val (fmaf r.hi q (fneg (fmul r.hi q))) = 0 :=
    EFT.Lane.fused_exact o.hi fq (finite_neg g1) (by rw [show val (fneg (fmul r.hi q)) = -val (fmul r.hi q) from neg_val _, v1, e1]; ring)
      (Fits.zero F)
  obtain ⟨g3, v3⟩ : finite (fmaf r.lo q (fmaf r.hi q (fneg (fmul r.hi q)))) ∧
      val (fmaf r.lo q (fmaf r.hi q (fneg (fmul r.hi q)))) = y :=
    EFT.Lane.fused_exact o.lo fq g2 (by rw [v2, e2]; ring) f2
  have l := low_nat o
  have order : y.natAbs ≤ x.natAbs := by
    have a := congrArg Int.natAbs e1
    have b := congrArg Int.natAbs e2
    rw [Int.natAbs_mul, Int.natAbs_mul] at a b
    have c : (val r.lo).natAbs*(val q).natAbs ≤ (val r.hi).natAbs*(val q).natAbs := Nat.mul_le_mul_right _ (by omega)
    rw [a, b] at c
    exact Nat.le_of_mul_le_mul_right c (by decide)
  have P := pair_fast (a := fmul r.hi q) (b := fmaf r.lo q (fmaf r.hi q (fneg (fmul r.hi q)))) g1 g3
    (fadd_finite g1 g3 (by
      rw [v1, v3]
      have : (2:ℕ)^270*2 ≤ 2^276 := by norm_num
      omega)) (.inl (by rw [v1, v3]; exact order))
  rw [v1, v3] at P
  refine ⟨P, ?_⟩
  have := (ok_of_pair P).2
  change dv (asif_df_mul_f r q) = _ at this
  rw [this]
  have e1 : (val r.hi:ℝ)*val q = x*2^149 := by exact_mod_cast e1
  have e2 : (val r.lo:ℝ)*val q = y*2^149 := by exact_mod_cast e2
  unfold dv real
  have T : (2:ℝ)^149 ≠ 0 := by positivity
  rw [← add_div, div_mul_div_comm, add_mul, e1, e2, ← add_mul, mul_div_mul_right _ _ T]
  push_cast; rfl

theorem fits_double (f : finite w) (h : (val w).natAbs ≤ 2^269) : Fits F (2*val w) := by
  obtain ⟨m, s, e, m1, k, -⟩ := mantissa f
  have s1 : s ≤ 250 := by
    rcases k with k | k
    · omega
    · by_contra n
      have a : 2^23*2^251 ≤ m*2^s := Nat.mul_le_mul k (Nat.pow_le_pow_right (by decide) (by omega))
      rw [← e] at a
      have : (2:ℕ)^269 < 2^23*2^251 := by norm_num
      omega
  exact fits_of m (s+1) (by rw [Int.natAbs_mul, e, pow_succ]; change 2*(m*2^s) = _; ring) m1.le (by omega)

theorem fits_half {c : ℤ} (f : finite w) (h : val w = 2*c) : Fits F c := by
  obtain ⟨m, s, e, m1, k, s2⟩ := mantissa f
  rw [h, Int.natAbs_mul] at e
  change 2*c.natAbs = _ at e
  rcases s with _ | s
  · exact fits_of c.natAbs 0 (by simp) (by omega) (by omega)
  · exact fits_of m s (by rw [pow_succ, show m*(2^s*2) = 2*(m*2^s) by ring] at e; omega) m1.le (by omega)

theorem word_two : finite 0x40000000#32 ∧ val 0x40000000#32 = 2*2^149 := by unfold finite; decide +kernel
theorem word_half : finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148 := by unfold finite; decide +kernel

theorem double (o : Ok r) (h : (val r.hi).natAbs ≤ 2^269) :
    Pair (2*val r.hi + 2*val r.lo) (asif_df_mul_f r 0x40000000#32) ∧ dv (asif_df_mul_f r 0x40000000#32) = 2*dv r := by
  have l := low_nat o
  obtain ⟨p, e⟩ := times (x := 2*val r.hi) (y := 2*val r.lo) o word_two.1 (by rw [word_two.2]; ring) (fits_double o.hi h)
    (by rw [word_two.2]; ring) (fits_double o.lo (by omega)) (by
      rw [Int.natAbs_mul]; have : (2:ℕ)^270 = 2*2^269 := by norm_num
      change 2*_ ≤ _; omega)
  refine ⟨p, e.trans ?_⟩
  rw [show real 0x40000000#32 = 2 by unfold real; rw [word_two.2]; push_cast; norm_num]; ring

theorem halve {a b : ℤ} (o : Ok r) (h1 : val r.hi = 2*a) (h2 : val r.lo = 2*b) (h : (val r.hi).natAbs ≤ 2^269) :
    Pair (a + b) (asif_df_mul_f r 0x3f000000#32) ∧ dv (asif_df_mul_f r 0x3f000000#32) = dv r/2 := by
  obtain ⟨p, e⟩ := times (x := a) (y := b) o word_half.1 (by rw [word_half.2, h1]; ring) (fits_half o.hi h1)
    (by rw [word_half.2, h2]; ring) (fits_half o.lo h2) (by
      rw [h1, Int.natAbs_mul] at h; have : (2:ℕ)^269 ≤ 2^270 := by norm_num
      change 2*_ ≤ _ at h; omega)
  refine ⟨p, e.trans ?_⟩
  rw [show real 0x3f000000#32 = 1/2 by unfold real; rw [word_half.2]; push_cast; norm_num]; ring

end AsIfReal.Digamma
