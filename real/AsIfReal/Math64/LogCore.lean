import AsIfReal.Math64.LogSum
import AsIfReal.Math64.Convert
import AsIfReal.Math64.Round
import AsIfReal.Math64.Normal
import AsIf.Math64.Wide

/-!
**`asif_m64_ln` is the natural logarithm** of every positive finite number except 1, with an error
of at most `2^-72`, and of at most `2^-65` of the result.
-/

namespace AsIfReal.Math64.LogCore
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- A row of the table over the real numbers. -/
structure Row (i : ℕ) (N H : ℤ) : Prop where
  fin0 : finite (cell i 0)
  fin1 : finite (cell i 1)
  fin2 : finite (cell i 2)
  short : real64 (cell i 0) = N/2^8
  even : low i = 0 ∨ N % 2 = 0
  size : 180 ≤ N ∧ N ≤ 380
  high : real64 (cell i 1) = H/2^42
  small : |H| ≤ 2^41
  rest : |real64 (cell i 2)| ≤ 1/2^43
  log : |real64 (cell i 1) + real64 (cell i 2) + Real.log ((N:ℝ)/2^8)| ≤ 1/2^96
  left : |(N:ℝ) * (128 + i)/2^(15 + low i) - 1| ≤ (1:ℝ)/2^7
  right : |(N:ℝ) * (129 + i)/2^(15 + low i) - 1| ≤ (1:ℝ)/2^7
  middle : (N = 256 ∧ real64 (cell i 1) = 0 ∧ real64 (cell i 2) = 0) ∨ (N ≠ 256 ∧ 1 ≤ i ∧ i ≤ 125 ∧
    |(N:ℝ) * (128 + i)/2^(15 + low i) - 1| ≤ |real64 (cell i 1)| ∧
    |(N:ℝ) * (129 + i)/2^(15 + low i) - 1| ≤ |real64 (cell i 1)|)

/-- Fractions with the denominators of `rows`. -/
theorem quotient_le {a : ℤ} {n : ℕ} {B : ℝ} (h : |(a:ℝ) - 2^n| ≤ B*2^n) : |(a:ℝ)/2^n - 1| ≤ B := by
  have p : (0:ℝ) < 2^n := by positivity
  rw [show (a:ℝ)/2^n - 1 = (a - 2^n)/2^n by field_simp, abs_div, abs_of_pos p, div_le_iff₀ p]
  exact h

theorem row {i : ℕ} (hi : i < 128) : ∃ N H : ℤ, Row i N H := by
  obtain ⟨⟨f0, f1, f2⟩, ⟨c, ev⟩, ⟨h1, h2, h3⟩, l, r, m, n1, n2⟩ := rows i hi
  have lg := row_log hi
  have D : (0:ℝ) < 2^1074 := two_pow_pos _
  have cast {a b : ℤ} (h : a ≤ b) : (a:ℝ) ≤ b := by exact_mod_cast h
  have side {x : ℤ} (h : |(num i : ℤ) * x - 2^(15 + low i)| ≤ 2^(8 + low i)) :
      |((num i : ℤ) : ℝ)*x/2^(15 + low i) - 1| ≤ 1/2^7 := by
    have h := cast h
    rw [Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_ofNat] at h
    rw [← Int.cast_mul]
    refine quotient_le (h.trans (le_of_eq ?_))
    rw [show 15 + low i = 7 + (8 + low i) by ring, pow_add (2:ℝ) 7]; field_simp
  have side2 {x : ℤ} (h : |(num i : ℤ) * x - 2^(15 + low i)| * 2^1074 ≤
      |val (cell i 1)| * 2^(15 + low i)) :
      |((num i : ℤ) : ℝ)*x/2^(15 + low i) - 1| ≤ |real64 (cell i 1)| := by
    have h := cast h
    rw [Int.cast_mul, Int.cast_mul, Int.cast_abs, Int.cast_abs, Int.cast_sub, Int.cast_pow,
      Int.cast_pow, Int.cast_ofNat] at h
    rw [← Int.cast_mul]
    refine quotient_le ?_
    unfold real64
    generalize (2:ℝ)^1074 = D at *
    rw [abs_div, abs_of_pos D, div_mul_eq_mul_div, le_div_iff₀ D]
    exact h
  have e1 : (2:ℝ)^1074 = 2^1032 * 2^42 := by rw [← pow_add]
  have e2 : (2:ℝ)^1073 = 2^1032 * 2^41 := by rw [← pow_add]
  have e3 : (2:ℝ)^1031 * 2^43 = 2^1074 := by rw [← pow_add]
  obtain ⟨H, hH⟩ := Int.dvd_of_emod_eq_zero h1
  have P : (0:ℝ) < 2^1032 := two_pow_pos _
  refine ⟨num i, H, f0, f1, f2, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have c : ((val (cell i 0) : ℤ) : ℝ) * 256 = (num i : ℤ) * 2^1074 := by
      have := congrArg (fun z : ℤ => (z:ℝ)) c
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using this
    unfold real64
    generalize (2:ℝ)^1074 = D at *
    rw [div_eq_div_iff D.ne' (by norm_num)]
    linarith
  · omega
  · unfold real64
    rw [hH, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, e1, mul_div_mul_left _ _ P.ne']
  · have h2 := cast h2
    rw [hH, Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, abs_mul,
      abs_of_pos P, e2] at h2
    have := le_of_mul_le_mul_left h2 P
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  · have h3 := cast h3
    rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] at h3
    unfold real64
    rw [abs_div, abs_of_pos D, div_le_div_iff₀ D (by norm_num), one_mul, ← e3]
    exact mul_le_mul_of_nonneg_right h3 (by norm_num)
  · rw [Int.cast_natCast, show (2:ℝ)^8 = 256 by norm_num]; exact lg
  · have := side l; push_cast at this ⊢; exact this
  · have := side r; push_cast at this ⊢; exact this
  · rcases m with ⟨a, b, c⟩ | ⟨n, a, b, c, d⟩
    · left
      rw [b, c, real64_zero]
      exact ⟨by omega, rfl, rfl⟩
    · right
      have c := side2 c
      have d := side2 d
      push_cast at c d ⊢
      exact ⟨by omega, a, b, c, d⟩

/-- The words that `asif_m64_ln_reduce` takes from the table and from its argument. -/
theorem parts {n : Sscaled} (m1 : 2^52 ≤ n.m.toNat) (m2 : n.m.toNat < 2^53)
    (e1 : n.e.toNat ≤ 2097) :
    ∃ i k m, i = (n.m.toNat - 2^52)/2^45 ∧ i < 128 ∧ finite k ∧
      real64 k = ((n.e.toNat + low i - 1074 : ℤ) : ℝ) ∧ finite m ∧
      real64 m = (n.m.toNat : ℝ)/2^(52 + low i) ∧
      asif_m64_ln_reduce n = Sln_parts.mk (dfma k twoHi (cell i 1)) (dfma k twoLo (cell i 2))
        (dfma (cell i 0) m (dneg 0x3ff0000000000000#64)) := by
  obtain ⟨f, hf⟩ : ∃ f, f = n.m - 0x10000000000000#64 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (f + 0xa000000000000#64) >>> 52 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ((1023#64 - h) <<< 52) + f := ⟨_, rfl⟩
  have fn : f.toNat = n.m.toNat - 2^52 := by
    rw [hf, BitVec.toNat_sub, show (0x10000000000000#64).toNat = 2^52 from rfl]
    omega
  have i1 : (f >>> 45).toNat = (n.m.toNat - 2^52)/2^45 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, fn]
  have hn : h.toNat = low ((n.m.toNat - 2^52)/2^45) := by
    rw [hh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, fn,
      show (0xa000000000000#64).toNat = 80*2^45 from rfl]
    unfold low
    omega
  have l1 : low ((n.m.toNat - 2^52)/2^45) ≤ 1 := by unfold low; omega
  generalize hi : (n.m.toNat - 2^52)/2^45 = i at *
  have mn : m.toNat = (1023 - low i)*2^52 + (n.m.toNat - 2^52) := by
    rw [hm, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, hn, fn,
      show (1023#64).toNat = 1023 from rfl]
    omega
  refine ⟨i, i64d (n.e + h - 0x432#64), m, rfl, by omega, ?_⟩
  have kn : (n.e + h - 0x432#64).toInt = (n.e.toNat + low i - 1074 : ℤ) := by
    have a : (n.e + h).toNat = n.e.toNat + low i := by
      rw [BitVec.toNat_add, hn]; exact Nat.mod_eq_of_lt (by omega)
    have b : (n.e + h).toInt = n.e.toNat + low i := by
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), a]; push_cast; rfl
    rw [BitVec.toInt_sub, b, show (0x432#64).toInt = 1074 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  obtain ⟨k1, k2⟩ := i64d_exact (i := n.e + h - 0x432#64) (by
    rw [kn, abs_le]; constructor <;> omega)
  have r := real64_normal (w := m) (by omega) (by omega)
  refine ⟨k1, by rw [k2, kn], ?_, ?_, ?_⟩
  · change m.toNat % 2^63 < 0x7ff0000000000000
    omega
  · rw [r, show m.toNat/2^52 = 1023 - low i by omega,
      show 2^52 + m.toNat % 2^52 = n.m.toNat by omega,
      show (((1023 - low i : ℕ) : ℤ) - 1075) = -((52 + low i : ℕ) : ℤ) by omega, zpow_neg,
      zpow_natCast, ← div_eq_mul_inv]
  · rw [← i1, hm, hh, hf]
    rfl

/-- `r = c*m - 1` is exact and small. -/
theorem ratio {i M : ℕ} {N H : ℤ} (R : Row i N H) {m : W64} (fm : finite m) (m1 : 2^52 ≤ M)
    (m2 : M < 2^53) (hi : i = (M - 2^52)/2^45) (hm : real64 m = (M:ℝ)/2^(52 + low i)) :
    finite (dfma (cell i 0) m (dneg 0x3ff0000000000000#64)) ∧
    real64 (dfma (cell i 0) m (dneg 0x3ff0000000000000#64)) = (N:ℝ)/2^8*real64 m - 1 ∧
    |(N:ℝ)/2^8*real64 m - 1| ≤ 1/2^7 ∧
    (N ≠ 256 → |(N:ℝ)/2^8*real64 m - 1| ≤ |real64 (cell i 1)|) ∧
    ∃ K : ℤ, (N:ℝ)/2^8*real64 m - 1 = K*2^(-60:ℤ) := by
  have one := Near.const (w := dneg 0x3ff0000000000000#64) (-1) 0 (by decide +kernel) rfl rfl
  have one' : real64 (dneg 0x3ff0000000000000#64) = -1 := by
    have := abs_nonpos_iff.mp (one.2.trans (le_of_eq (by norm_num)))
    rw [sub_eq_zero.mp this]; norm_num
  have N0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := R.size; omega)
  have P : (0:ℝ) < 2^(15 + low i) := by positivity
  -- the value between those at the ends of the cell
  obtain ⟨t, ht, t1⟩ : ∃ t, M = 2^45*(128 + i) + t ∧ t ≤ 2^45 := ⟨M - 2^45*(128 + i), by omega,
      by omega⟩
  have hs : (N:ℝ)/2^8*real64 m = N * (128 + i)/2^(15 + low i) + N/2^(15 + low i)*(t/2^45) := by
    rw [hm, ht, show 52 + low i = 37 + (15 + low i) by ring, pow_add (2:ℝ) 37]
    push_cast
    field_simp
    ring
  have s0 : (0:ℝ) ≤ t/2^45 := by positivity
  have s1 : (t:ℝ)/2^45 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast t1
  have hr : (N:ℝ) * (129 + i)/2^(15 + low i) = N * (128 + i)/2^(15 + low i) + N/2^(15 + low i) := by
    ring
  have inside {B : ℝ} (l : |(N:ℝ) * (128 + i)/2^(15 + low i) - 1| ≤ B)
      (r : |(N:ℝ) * (129 + i)/2^(15 + low i) - 1| ≤ B) : |(N:ℝ)/2^8*real64 m - 1| ≤ B := by
    rw [hr] at r
    rw [hs]
    have d : 0 ≤ (N:ℝ)/2^(15 + low i) := by positivity
    have d1 := mul_le_of_le_one_right d s1
    have d0 := mul_nonneg d s0
    rw [abs_le] at *
    constructor <;> linarith [l.1, l.2, r.1, r.2]
  have small := inside R.left R.right
  have whole : ∃ K : ℤ, (N:ℝ)/2^8*real64 m - 1 = K*2^(-60:ℤ) := by
    have z : (2:ℝ)^(-60:ℤ) = 1/2^60 := by rw [zpow_neg]; norm_num
    have l1 : low i = 0 ∨ low i = 1 := by unfold low; omega
    rw [z, hm]
    rcases l1 with l | l
    · refine ⟨N*M - 2^60, ?_⟩
      rw [l]; push_cast; field_simp; ring
    · obtain ⟨N', hN⟩ : ∃ N', N = 2*N' := ⟨N/2, by have := R.even; omega⟩
      refine ⟨N'*M - 2^60, ?_⟩
      rw [l, hN]; push_cast; field_simp; ring
  obtain ⟨K, hK⟩ := whole
  have h := dfma_rounded R.fin0 fm one.1
  rw [R.short, one', ← sub_eq_add_neg] at h
  have e := h.exact_of hK (by
    rw [hK, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(-60:ℤ)),
      show (2:ℝ)^(-60:ℤ) = 1/2^60 by rw [zpow_neg]; norm_num] at small
    have : |(K:ℝ)| ≤ 2^53 := by linarith
    rw [← Int.cast_abs] at this
    exact_mod_cast this) (by norm_num) (in_range (small.trans (by norm_num)))
  refine ⟨e.1, e.2, small, fun ne => ?_, K, hK⟩
  rcases R.middle with ⟨a, -⟩ | ⟨-, -, -, a, b⟩
  · exact absurd a ne
  · exact inside a b

theorem two_hi : finite twoHi ∧ real64 twoHi = 3048493539143/2^42 := by
  have c := Near.const (w := twoHi) (3048493539143/2^42) 0 (by decide +kernel) rfl rfl
  have := abs_nonpos_iff.mp (c.2.trans (le_of_eq (by norm_num)))
  refine ⟨c.1, ?_⟩
  rw [sub_eq_zero.mp this]; norm_num

theorem two_lo : finite twoLo ∧ |real64 twoHi + real64 twoLo - Real.log 2| ≤ 1/2^95 ∧
    |real64 twoLo| ≤ 1/2^44 := by
  have c := Near.const (w := twoLo) (ln2/2^120 - 3048493539143/2^42) (1/2^96) (by decide +kernel)
    (q' := (ln2:ℝ)/2^120 - 3048493539143/2^42) (e' := 1/2^96) (by push_cast; rfl)
        (by push_cast; rfl)
  have d := Near.const (w := twoLo) 0 (1/2^44) (by decide +kernel) (q' := 0) (e' := 1/2^44)
    (by norm_num) (by push_cast; rfl)
  have l := ln2_near
  refine ⟨c.1, ?_, by simpa using d.2⟩
  have c := c.2
  rw [two_hi.2]
  rw [abs_le] at *
  constructor <;> linarith [c.1, c.2, l.1, l.2]

/-- `k*log 2 - log c` as a word without error and a small one. -/
theorem whole {i : ℕ} {N H z : ℤ} (R : Row i N H) {k : W64} (fk : finite k) (hk : real64 k = z)
    (hz : |z| ≤ 1100) :
    (finite (dfma k twoHi (cell i 1)) ∧
      real64 (dfma k twoHi (cell i 1)) = z*real64 twoHi + real64 (cell i 1)) ∧
    finite (dfma k twoLo (cell i 2)) ∧ |real64 (dfma k twoLo (cell i 2))| ≤ 1/2^33 ∧
      |real64 (dfma k twoLo (cell i 2)) - (z*real64 twoLo + real64 (cell i 2))| ≤ 1/2^86 ∧
      (z = 0 → real64 (dfma k twoLo (cell i 2)) = real64 (cell i 2)) := by
  have zr : |(z:ℝ)| ≤ 1100 := by rw [← Int.cast_abs]; exact_mod_cast hz
  constructor
  · have h := dfma_rounded fk two_hi.1 R.fin1
    rw [hk] at h
    have small : |z*3048493539143 + H| ≤ 2^53 := by
      have := R.small
      rw [abs_le] at *
      constructor <;> omega
    have eq : (z:ℝ)*real64 twoHi + real64 (cell i 1) =
        ((z*3048493539143 + H : ℤ) : ℝ)*2^(-42:ℤ) := by
      rw [two_hi.2, R.high, show (2:ℝ)^(-42:ℤ) = 1/2^42 by rw [zpow_neg]; norm_num]
      push_cast; ring
    refine h.exact_of eq small (by norm_num) (in_range ?_)
    have : |((z*3048493539143 + H : ℤ) : ℝ)| ≤ 2^53 := by rw [← Int.cast_abs]; exact_mod_cast small
    rw [eq, abs_mul, show (2:ℝ)^(-42:ℤ) = 1/2^42 by rw [zpow_neg]; norm_num,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2^42)]
    linarith
  · have m : |(z:ℝ)*real64 twoLo + real64 (cell i 2)| ≤ 1100*(1/2^44) + 1/2^43 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ R.rest)
      rw [abs_mul]
      exact mul_le_mul zr two_lo.2.2 (abs_nonneg _) (by norm_num)
    obtain ⟨f, e⟩ := dfma_spec fk two_lo.1 R.fin2 (by rw [hk]; exact in_range (m.trans
        (by norm_num)))
    rw [hk] at e
    have t := tiny_small
    have a := abs_sum e m
    rw [sub_add_cancel] at a
    refine ⟨f, by linarith, by linarith, ?_⟩
    rintro rfl
    have h := dfma_rounded fk two_lo.1 R.fin2
    rw [hk, Int.cast_zero, zero_mul, zero_add] at h
    exact (h.exact R.fin2 rfl).2

/-- The size of the first terms of the series. -/
theorem series_size {r : ℝ} (r7 : |r| ≤ 1/2^7) : |r - r^2/2 + r^3*tail r - r| ≤ 0.51*|r|^2 := by
  have r0 := abs_nonneg r
  have a : |r^3*tail r| ≤ 1/2^7*|r|^2*0.336 := by
    rw [abs_mul, abs_pow, show |r|^3 = |r| * |r|^2 by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right r7 (by positivity)) (tail_le r7) (abs_nonneg _)
      (by positivity)
  have b : |r^2/2| ≤ |r|^2/2 := by rw [abs_div, abs_two, abs_pow]
  have c := abs_dif a b
  rw [show r^3*tail r - r^2/2 = r - r^2/2 + r^3*tail r - r by ring] at c
  have : 0 ≤ |r|^2 := by positivity
  linarith

/-- The errors next to 1, where the logarithm is as small as `r`. -/
theorem near_one {r D : ℝ} (r7 : |r| ≤ 1/2^7) (r60 : 1/2^60 ≤ |r|)
    (hd : |D - (r - r^2/2 + r^3*tail r)| ≤ (7/3*|r|^3 + 8*|r|/2^53 + 4*0)/2^53 + 10*tiny) :
    |D - Real.log (1+r)| ≤ 1/2^72 ∧ |D - Real.log (1+r)| ≤ |Real.log (1+r)|/2^65 := by
  have t := tiny_small
  have s := log_series r7
  have z := series_size r7
  have r0 := abs_nonneg r
  have p2 : |r|^2 ≤ |r|/2^7 := by rw [pow_two]; nlinarith
  have p3 : |r|^3 ≤ |r|/2^14 := by
    rw [show |r|^3 = |r|^2 * |r| by ring]; nlinarith [pow_nonneg r0 2]
  have p11 : |r|^11 ≤ |r|/2^70 := by
    rw [show |r|^11 = |r|^10 * |r| by ring, div_eq_mul_inv, mul_comm |r|]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ r0 r7 10).trans (by norm_num)) r0
  generalize r - r^2/2 + r^3*tail r = S at *
  generalize Real.log (1+r) = L at *
  have e := abs_dif hd s
  rw [show D - S - (L - S) = D - L by ring] at e
  have big := abs_dif (abs_dif (le_refl |L|) s) z
  rw [show L - (L - S) - (S - r) = r by ring] at big
  constructor <;> linarith

/-- The errors elsewhere. -/
theorem elsewhere {r D w v g : ℝ} (r7 : |r| ≤ 1/2^7) (hg : |w + v - g| ≤ 1/2^84)
    (hd : |D - (w + v + (r - r^2/2 + r^3*tail r))| ≤
        (7/3*|r|^3 + 8*2^10/2^53 + 4*(1/2^33))/2^53 + 10*tiny) :
    |D - (g + Real.log (1+r))| ≤ 5/8/2^72 := by
  have t := tiny_small
  have s := log_series r7
  have r0 := abs_nonneg r
  have p3 : |r|^3 ≤ 1/2^21 := (pow_le_pow_left₀ r0 r7 3).trans (by norm_num)
  have p11 : |r|^11 ≤ 1/2^77 := (pow_le_pow_left₀ r0 r7 11).trans (by norm_num)
  generalize r - r^2/2 + r^3*tail r = S at *
  generalize Real.log (1+r) = L at *
  have e := abs_sum (abs_dif hd s) hg
  rw [show D - (w + v + S) - (L - S) + (w + v - g) = D - (g + L) by ring] at e
  linarith

theorem log_two_bounds : 0.693 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.694 := by
  have l := abs_le.mp ln2_near
  unfold ln2 at l
  constructor <;> linarith [l.1, l.2]

/-- The logarithm is not small in the other rows, or for another exponent. -/
theorem log_far {y : ℝ} {z : ℤ} (y1 : 11/16 ≤ y) (y2 : y ≤ 11/8)
    (h : z ≠ 0 ∨ y ≤ 127/128 ∨ 129/128 ≤ y) : 1/129 ≤ |z*Real.log 2 + Real.log y| := by
  have y0 : 0 < y := by linarith
  have a := log_le_sub_one_of_pos y0
  have b := one_sub_inv_le_log_of_pos y0
  obtain ⟨l1, l2⟩ := log_two_bounds
  have inv : y⁻¹ ≤ 16/11 := by
    rw [inv_le_comm₀ y0 (by norm_num)]; linarith
  rcases lt_trichotomy z 0 with n | rfl | p
  · have : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    rw [abs_of_nonpos (by nlinarith)]; nlinarith
  · rw [Int.cast_zero, zero_mul, zero_add]
    rcases h with h | h | h
    · exact absurd rfl h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · have : y⁻¹ ≤ 128/129 := by rw [inv_le_comm₀ y0 (by norm_num)]; linarith
      rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- With the logarithm of a power of two it is larger. -/
theorem log_two_far {y : ℝ} {z : ℤ} (y1 : 11/16 ≤ y) (y2 : y ≤ 11/8) (h : z ≠ 0) :
    1/5 ≤ |z*Real.log 2 + Real.log y| := by
  have y0 : 0 < y := by linarith
  have a := log_le_sub_one_of_pos y0
  have b := one_sub_inv_le_log_of_pos y0
  obtain ⟨l1, l2⟩ := log_two_bounds
  have inv : y⁻¹ ≤ 16/11 := by
    rw [inv_le_comm₀ y0 (by norm_num)]; linarith
  rcases lt_or_gt_of_ne h with n | p
  · have : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    rw [abs_of_nonpos (by nlinarith)]; nlinarith
  · have : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- Next to 1 the parts are `0 + 0 + log (1+r)`. -/
def Next (w v r : W64) (X : ℝ) : Prop :=
  real64 w = 0 ∧ real64 v = 0 ∧ 1/2^60 ≤ |real64 r| ∧ Real.log X = Real.log (1 + real64 r)

/-- Elsewhere the logarithm is not small, and `w + v` is near its other part. `v` is smaller without
the logarithm of a power of two, and the result is larger with it. -/
def Away (w v r : W64) (X : ℝ) : Prop :=
  1/129 ≤ |Real.log X| ∧ (|real64 r| ≤ |real64 w| ∨ real64 w = 0) ∧
    1/2^8 ≤ |real64 w + real64 r| ∧ |real64 w| + |real64 r| ≤ 2^10 ∧ |real64 v| ≤ 1/2^33 ∧
    |real64 w + real64 v + Real.log (1 + real64 r) - Real.log X| ≤ 1/2^84 ∧
    ((|real64 w| + |real64 r| ≤ 1 ∧ |real64 v| ≤ 1/2^43 ∧
      |real64 w + real64 v + Real.log (1 + real64 r) - Real.log X| ≤ 1/2^96) ∨
        1/5 ≤ |Real.log X|)

/-- **The parts of a logarithm.** `X` is the number that `n` stands for. -/
theorem reduced {n : Sscaled} (m1 : 2^52 ≤ n.m.toNat) (m2 : n.m.toNat < 2^53)
    (e1 : n.e.toNat ≤ 2097) {X : ℝ} (hX : X = n.m.toNat * 2^((n.e.toNat : ℤ) - 1126))
    (ne : X ≠ 1) :
    ∃ w v r, asif_m64_ln_reduce n = Sln_parts.mk w v r ∧ finite w ∧ finite v ∧ finite r ∧
      |real64 r| ≤ 1/2^7 ∧ (Next w v r X ∨ Away w v r X) := by
  obtain ⟨i, k, m, hi, i128, fk, hk, fm, hm, form⟩ := parts m1 m2 e1
  obtain ⟨N, H, R⟩ := row i128
  obtain ⟨fr, er, r7, rh, K, hK⟩ := ratio R fm m1 m2 hi hm
  have l1 : low i = 0 ∧ i < 48 ∨ low i = 1 ∧ 48 ≤ i := by unfold low; omega
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = n.e.toNat + low i - 1074 := ⟨_, rfl⟩
  rw [← hz] at hk
  obtain ⟨⟨fw, ew⟩, fv, v1, v2, v3⟩ := whole R fk hk (by rw [abs_le]; constructor <;> omega)
  refine ⟨_, _, _, form, fw, fv, fr, by rwa [er], ?_⟩
  clear form
  unfold Next Away
  rw [er]
  -- the logarithm in parts
  have y0 : 0 < real64 m := by
    rw [hm]
    have : (0:ℝ) < n.m.toNat := by exact_mod_cast (by omega : 0 < n.m.toNat)
    positivity
  have hX' : X = 2^z * real64 m := by
    rw [hX, hm, hz, show (n.e.toNat : ℤ) + low i - 1074 = (n.e.toNat - 1126 : ℤ) +
        (52 + low i : ℕ) by
      push_cast; ring, zpow_add₀ two_ne_zero, zpow_natCast]
    field_simp
  have c0 : (0:ℝ) < N/2^8 := by
    have : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := R.size; omega)
    positivity
  have ly : Real.log (real64 m) = Real.log (1 + ((N:ℝ)/2^8*real64 m - 1)) - Real.log
      ((N:ℝ)/2^8) := by
    rw [show 1 + ((N:ℝ)/2^8*real64 m - 1) = N/2^8*real64 m by ring, log_mul c0.ne' y0.ne']; ring
  have lX : Real.log X = z*Real.log 2 + Real.log (real64 m) := by
    rw [hX', log_mul (by positivity) y0.ne', log_zpow]
  have two := two_lo.2.1
  have rows := R.log
  generalize hr : (N:ℝ)/2^8*real64 m - 1 = r at *
  generalize dfma (cell i 0) m (dneg 0x3ff0000000000000#64) = rw at *
  generalize dfma k twoHi (cell i 1) = ww at *
  generalize dfma k twoLo (cell i 2) = vw at *
  rw [ly] at lX
  by_cases case : z = 0 ∧ N = 256
  · -- next to 1
    obtain ⟨rfl, rfl⟩ := case
    obtain ⟨-, h1, h2⟩ := R.middle.resolve_right fun h => h.1 rfl
    rw [Int.cast_zero, zero_mul, zero_add, h1] at ew
    have v3 := (v3 rfl).trans h2
    have r60 : 1/2^60 ≤ |r| := by
      have K0 : K ≠ 0 := by
        rintro rfl
        rw [Int.cast_zero, zero_mul] at hK
        rw [hK] at hr
        apply ne
        rw [hX', zpow_zero, one_mul]
        linarith
      have K1 : (1:ℝ) ≤ |(K:ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs K0
      rw [hK, abs_mul, show (2:ℝ)^(-60:ℤ) = 1/2^60 by rw [zpow_neg]; norm_num,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2^60)]
      linarith
    refine .inl ⟨ew, v3, r60, ?_⟩
    rw [lX, Int.cast_zero, zero_mul, zero_add, show ((256 : ℤ) : ℝ)/2^8 = 1 by norm_num,
      Real.log_one, sub_zero]
  · -- the rest
    have size : 1/129 ≤ |Real.log X| := by
      have p : (0:ℝ) < 2^52 := by norm_num
      have M1 : (2:ℝ)^52 ≤ n.m.toNat := by exact_mod_cast m1
      have M2 : (n.m.toNat : ℝ) ≤ 2^53 := by exact_mod_cast m2.le
      have rest : z ≠ 0 ∨ 1 ≤ i ∧ i ≤ 125 := by
        by_cases z0 : z = 0
        · right
          rcases R.middle with ⟨a, -⟩ | ⟨-, a, b, -⟩
          exacts [absurd ⟨z0, a⟩ case, ⟨a, b⟩]
        · exact .inl z0
      rw [lX, ← ly]
      rcases l1 with ⟨l, i48⟩ | ⟨l, i48⟩ <;> rw [l] at hm
      · have b : (n.m.toNat : ℝ) ≤ 11/8*2^52 := by
          have : 8*n.m.toNat ≤ 11*2^52 := by omega
          have : (8:ℝ)*n.m.toNat ≤ 11*2^52 := by exact_mod_cast this
          linarith
        refine log_far ?_ ?_ (rest.imp_right fun h => .inr ?_)
        · rw [hm, le_div_iff₀ (by norm_num)]; linarith
        · rw [hm, div_le_iff₀ (by norm_num)]; linarith
        · have : 129*2^52 ≤ 128*n.m.toNat := by omega
          have : (129:ℝ)*2^52 ≤ 128*n.m.toNat := by exact_mod_cast this
          rw [hm, le_div_iff₀ (by norm_num)]; linarith
      · have b : (11/8*2^52 : ℝ) ≤ n.m.toNat := by
          have : 11*2^52 ≤ 8*n.m.toNat := by omega
          have : (11:ℝ)*2^52 ≤ 8*n.m.toNat := by exact_mod_cast this
          linarith
        refine log_far ?_ ?_ (rest.imp_right fun h => .inl ?_)
        · rw [hm, le_div_iff₀ (by norm_num)]; linarith
        · rw [hm, div_le_iff₀ (by norm_num)]; linarith
        · have : 128*n.m.toNat ≤ 127*2^53 := by omega
          have : (128:ℝ)*n.m.toNat ≤ 127*2^53 := by exact_mod_cast this
          rw [hm, div_le_iff₀ (by norm_num)]; linarith
    have zb : |(z:ℝ)| ≤ 1100 := by
      rw [← Int.cast_abs]
      exact_mod_cast (show |z| ≤ 1100 by rw [abs_le]; constructor <;> omega)
    have hi : |real64 (cell i 1)| ≤ 1/2 := by
      have : |(H:ℝ)| ≤ 2^41 := by rw [← Int.cast_abs]; exact_mod_cast R.small
      rw [R.high, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2^42), div_le_iff₀ (by norm_num)]
      linarith
    have hg : |real64 ww + real64 vw - (z*Real.log 2 - Real.log ((N:ℝ)/2^8))| ≤ 1/2^84 := by
      have a : |(z:ℝ)*(real64 twoHi + real64 twoLo - Real.log 2)| ≤ 1100*(1/2^95) := by
        rw [abs_mul]; exact mul_le_mul zb two (abs_nonneg _) (by norm_num)
      have e := abs_sum (abs_sum a rows) v2
      rw [ew]
      refine (le_of_eq ?_).trans (e.trans (by norm_num))
      congr 1; ring
    have wr : 1/2^8 ≤ |real64 ww + r| := by
      have a := series_size r7
      have b := log_series r7
      have r2 : |r|^2 ≤ 1/2^14 := (pow_le_pow_left₀ (abs_nonneg r) r7 2).trans (by norm_num)
      have p11 : |r|^11 ≤ 1/2^77 := (pow_le_pow_left₀ (abs_nonneg r) r7 11).trans (by norm_num)
      have c := abs_sum (abs_sum (abs_sum (abs_dif (le_refl |real64 ww + r|) hg) v1) a) b
      rw [show real64 ww + r - (real64 ww + real64 vw - (z*Real.log 2 - Real.log ((N:ℝ)/2^8))) +
        real64 vw + (r - r^2/2 + r^3*tail r - r) + (Real.log (1+r) - (r - r^2/2 + r^3*tail r)) =
        Real.log X by rw [lX]; ring] at c
      linarith
    have order : |r| ≤ |real64 ww| ∨ real64 ww = 0 := by
      left
      by_cases z0 : z = 0
      · rw [ew, z0, Int.cast_zero, zero_mul, zero_add]
        exact rh fun h => case ⟨z0, h⟩
      · have z1 : (1:ℝ) ≤ |(z:ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs z0
        have := abs_dif (le_refl |real64 ww|) hi
        rw [ew, add_sub_cancel_right, ← ew, abs_mul, two_hi.2,
          abs_of_pos (by norm_num : (0:ℝ) < 3048493539143/2^42)] at this
        linarith
    have wA : |real64 ww| + |r| ≤ 2^10 := by
      have a : |(z:ℝ)*real64 twoHi| ≤ 1100*(3048493539143/2^42) := by
        rw [abs_mul, two_hi.2, abs_of_pos (by norm_num : (0:ℝ) < 3048493539143/2^42)]
        exact mul_le_mul_of_nonneg_right zb (by norm_num)
      have := abs_sum a hi
      rw [← ew] at this
      linarith
    have eq : real64 ww + real64 vw + Real.log (1 + r) - Real.log X =
        real64 ww + real64 vw - (z*Real.log 2 - Real.log ((N:ℝ)/2^8)) := by rw [lX]; ring
    refine .inr ⟨size, order, wr, wA, v1, by rw [eq]; exact hg, ?_⟩
    by_cases z0 : z = 0
    · left
      have v3 := v3 z0
      rw [eq, ew, v3, z0, Int.cast_zero, zero_mul, zero_mul, zero_add, zero_sub, sub_neg_eq_add]
      exact ⟨by linarith, R.rest, rows⟩
    · right
      have y1 : 11/16 ≤ real64 m ∧ real64 m ≤ 11/8 := by
        have M1 : (2:ℝ)^52 ≤ n.m.toNat := by exact_mod_cast m1
        have M2 : (n.m.toNat : ℝ) ≤ 2^53 := by exact_mod_cast m2.le
        rcases l1 with ⟨l, i48⟩ | ⟨l, i48⟩ <;> rw [l] at hm
        · have : 8*n.m.toNat ≤ 11*2^52 := by omega
          have : (8:ℝ)*n.m.toNat ≤ 11*2^52 := by exact_mod_cast this
          rw [hm]
          constructor
          · rw [le_div_iff₀ (by norm_num)]; linarith
          · rw [div_le_iff₀ (by norm_num)]; linarith
        · have : 11*2^52 ≤ 8*n.m.toNat := by omega
          have : (11:ℝ)*2^52 ≤ 8*n.m.toNat := by exact_mod_cast this
          rw [hm]
          constructor
          · rw [le_div_iff₀ (by norm_num)]; linarith
          · rw [div_le_iff₀ (by norm_num)]; linarith
      rw [lX, ← ly]
      exact log_two_far y1.1 y1.2 z0

/-- **The core.** `X` is the number that `n` stands for. -/
theorem ln_core {n : Sscaled} (m1 : 2^52 ≤ n.m.toNat) (m2 : n.m.toNat < 2^53)
    (e1 : n.e.toNat ≤ 2097) {X : ℝ} (hX : X = n.m.toNat * 2^((n.e.toNat : ℤ) - 1126)) (ne : X ≠ 1) :
    finiteDD (asif_m64_ln n) ∧ |real64 (asif_m64_ln n).lo| ≤ |realDD (asif_m64_ln n)|/2^53 ∧
      |realDD (asif_m64_ln n) - Real.log X| ≤ 1/2^72 ∧
      |realDD (asif_m64_ln n) - Real.log X| ≤ |Real.log X|/2^65 := by
  obtain ⟨w, v, r, form, fw, fv, fr, r7, h⟩ := reduced m1 m2 e1 hX ne
  have form : asif_m64_ln n = sum w v r := by
    unfold asif_m64_ln
    rw [form]
    rfl
  rw [form]
  have t3 := tiny_small
  rcases h with ⟨ew, ev, r60, lX⟩ | ⟨size, order, wr, wA, v1, hg, -⟩
  · have s := sum_near (A := |real64 r|) (V := 0) fw fv fr r7 (by rw [ew]; simp)
      (r7.trans (by norm_num)) (by rw [ev]; simp) (.inr ew)
      (by rw [ew]; simp only [zero_add]; linarith [abs_nonneg (real64 r)])
      (by rw [ew]; simp only [zero_add]; linarith)
    rw [ew, ev, zero_add, zero_add] at s
    rw [lX]
    exact ⟨s.1, s.2.1, near_one r7 r60 s.2.2⟩
  · have s := sum_near (A := 2^10) (V := 1/2^33) fw fv fr r7 wA (by norm_num) v1 order
      (by linarith) (by linarith)
    have e := elsewhere (g := Real.log X - Real.log (1 + real64 r)) r7 (by
      rw [show real64 w + real64 v - (Real.log X - Real.log (1 + real64 r)) =
        real64 w + real64 v + Real.log (1 + real64 r) - Real.log X by ring]
      exact hg) s.2.2
    rw [sub_add_cancel] at e
    exact ⟨s.1, s.2.1, by linarith, by linarith⟩

/-- What `asif_m64_normalize` gives for a positive finite word. -/
theorem normalize_real {u : W64} (h0 : 0 < u.toNat) (h : u.toNat < 0x7ff0000000000000) :
    real64 u = (asif_m64_normalize u).m.toNat * 2^(((asif_m64_normalize u).e.toNat : ℤ) - 1126)
        := by
  obtain ⟨-, -, -, v⟩ := normalize_eq h0 h
  rw [(real64_split u).1 (by omega), show u.toNat % 2^63 = u.toNat by omega, scaled_value v,
    zpow_sub₀ two_ne_zero, zpow_natCast, mul_div_assoc]
  norm_cast

/-- **`asif_m64_ln` of a positive finite word other than 1**: the sum of the two words is the
natural logarithm up to `2^-72`, and up to `2^-65` of itself. The second word is at most `2^-53` of
the sum. -/
theorem ln_correct {u : W64} (h0 : 0 < u.toNat) (h : u.toNat < 0x7ff0000000000000)
    (ne : real64 u ≠ 1) :
    finiteDD (asif_m64_ln (asif_m64_normalize u)) ∧
      |real64 (asif_m64_ln (asif_m64_normalize u)).lo| ≤
        |realDD (asif_m64_ln (asif_m64_normalize u))|/2^53 ∧
      |realDD (asif_m64_ln (asif_m64_normalize u)) - Real.log (real64 u)| ≤ 1/2^72 ∧
      |realDD (asif_m64_ln (asif_m64_normalize u)) - Real.log (real64 u)| ≤
        |Real.log (real64 u)|/2^65 := by
  obtain ⟨m1, m2, e1, -⟩ := normalize_eq h0 h
  exact ln_core m1 m2 e1 (normalize_real h0 h) ne

end AsIfReal.Math64.LogCore
