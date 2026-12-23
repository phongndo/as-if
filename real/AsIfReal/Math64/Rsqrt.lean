import AsIfReal.Math64.Normal
import AsIf.Math64.Rsqrt

/-!
**The C function `as_if_rsqrt_cr` rounds `1/sqrt x` correctly for every binary64 input.**

`AsIf.Math64.Rsqrt.finite` gives the significand of the result and two inequalities between
integers. Here they become inequalities between `1/sqrt x` and the midpoints around the result.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Math64 AsIf.Grid

set_option maxRecDepth 10000
set_option exponentiation.threshold 4000

/-- The exact significand `2^79 / r` for `r = sqrt m`, and the integer `y` next to it. -/
theorem rsqrt_significand {r : ℝ} {m y : ℕ} (r0 : 0 < r) (sq : r^2 = m) (m2 : m < 2^54)
    (y0 : 0 < y) (below : (2*y-1)^2 * m < 2^160) (above : 2^160 < (2*y+1)^2 * m) :
    2^52 ≤ 2^79 / r ∧ 2*(y:ℝ) - 1 < 2*(2^79 / r) ∧ 2*(2^79 / r) < 2*(y:ℝ) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : r^2 < (2^27)^2 := by
      rw [sq, ← pow_mul]
      exact_mod_cast m2
    have h : r < 2^27 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) h
    rw [le_div_iff₀ r0]
    linarith
  · have h : ((2*y-1 : ℕ) : ℝ)^2 * m < 2^160 := by exact_mod_cast below
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ← sq, ← mul_pow,
      show (2:ℝ)^160 = (2^80)^2 by norm_num] at h
    have h : (2*(y:ℝ) - 1) * r < 2^80 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) h
    rw [← mul_div_assoc, lt_div_iff₀ r0]
    linarith
  · have h : (2:ℝ)^160 < (2*(y:ℝ) + 1)^2 * m := by exact_mod_cast above
    rw [← sq, ← mul_pow, show (2:ℝ)^160 = (2^80)^2 by norm_num] at h
    have h : (2:ℝ)^80 < (2*(y:ℝ) + 1) * r := lt_of_pow_lt_pow_left₀ 2 (by positivity) h
    rw [← mul_div_assoc, div_lt_iff₀ r0]
    linarith

/-- `1/sqrt v` for `v = m * 2^(2k) / 2^1126`, next to the number `y * 2^(1558-k) / 2^1074`. -/
theorem rsqrt_nearest {v : ℝ} {m k y : ℕ} (hv : v = (m:ℝ) * 2^(2*k) / 2^1126) (m1 : 2^52 ≤ m)
    (m2 : m < 2^54) (hk : k ≤ 1048) (below : (2*y-1)^2 * m < 2^160)
    (above : 2^160 < (2*y+1)^2 * m) (lo : 2^52 ≤ y) (hi : y ≤ 2^53) :
    Nearest .binary64 (1 / √v) ((1558 - k) * 2^52 + y) := by
  have mr : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  -- `r` is the square root of `m`, and `2^79 / r` is the exact significand.
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(m:ℝ) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr mr
  have sq : r^2 = m := by rw [hr]; exact Real.sq_sqrt mr.le
  have root : √v = r * 2^k / 2^563 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by rw [hv]; positivity) (by positivity), hv, ← sq]
    rw [show 1126 = 563 + 563 from rfl, pow_add, show 2*k = k + k by ring, pow_add]
    ring
  have e : 1 / √v = 2^79 / r * 2^(1558-k) / 2^1074 := by
    have p : (2:ℝ)^(1558-k) * 2^k = 2^1558 := by rw [← pow_add]; congr 1; omega
    have c : (2:ℝ)^79 * 2^1558 = 2^563 * 2^1074 := by rw [← pow_add, ← pow_add]
    rw [root, one_div_div, div_mul_eq_mul_div, div_div,
      div_eq_div_iff (by positivity) (by positivity)]
    calc (2:ℝ)^563 * (r * 2^1074) = 2^563 * 2^1074 * r := by ring
      _ = 2^79 * (2^(1558-k) * 2^k) * r := by rw [p, c]
      _ = 2^79 * 2^(1558-k) * (r * 2^k) := by ring
  obtain ⟨a, b, c⟩ := rsqrt_significand r0 sq m2 (by omega) below above
  rw [e]
  exact nearest_normal a lo hi b c (by omega)

/-- **`as_if_rsqrt_cr` is correctly rounded.** For every positive finite input, normal or subnormal,
the result is the real number `1/sqrt x` rounded to nearest, ties to even. -/
theorem rsqrt_correct {x : W64} (fx : Float64.finite x) (pos : 0 < real64 x) :
    Nearest64 (1 / √(real64 x)) (as_if_rsqrt_cr x) := by
  obtain ⟨p, t⟩ := magnitude_range fx pos.ne'
  have c := real64_split x
  have s : x.toNat < 2^63 := by
    by_contra n
    have : (0:ℝ) ≤ (value (2^52) (x.toNat % 2^63) : ℝ) / 2^1074 :=
      div_nonneg (Nat.cast_nonneg _) (by positivity)
    rw [c.2 (by omega)] at pos
    exact absurd pos (not_lt.mpr (neg_nonpos.mpr this))
  rw [Nat.mod_eq_of_lt s] at p t c
  obtain ⟨m, k, y, hv, m1, m2, hk, below, above, lo, hi, hw⟩ := Rsqrt.finite p t
  have v := (c.1 s).trans (scaled_value hv)
  unfold Nearest64
  rw [hw]
  exact rsqrt_nearest v m1 m2 hk below above lo hi

/-- **Every input.** `+0` gives `+inf`, `-0` gives `-inf` and `+inf` gives `+0`. Negative numbers,
`-inf` and NaNs give the NaN of the model. All other inputs are correctly rounded. -/
theorem rsqrt_every (x : W64) :
    (x = 0#64 ∧ as_if_rsqrt_cr x = 0x7ff0000000000000#64) ∨
    (x = 0x8000000000000000#64 ∧ as_if_rsqrt_cr x = 0xfff0000000000000#64) ∨
    (Float64.finite x ∧ 0 < real64 x ∧ Nearest64 (1 / √(real64 x)) (as_if_rsqrt_cr x)) ∨
    (x = 0x7ff0000000000000#64 ∧ as_if_rsqrt_cr x = 0#64) ∨
    ((0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat) ∧
      as_if_rsqrt_cr x = 0x7ff8000000000000#64) := by
  have xl := x.isLt
  obtain ⟨z, nz, i, nan⟩ := as_if_rsqrt_cr_special
  have word : ∀ {n : ℕ}, x.toNat = n → x = BitVec.ofNat 64 n := by
    intro n h
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt xl])
  by_cases h : 0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat
  · exact .inr (.inr (.inr (.inr ⟨h, nan x h⟩)))
  rcases (show x.toNat = 0 ∨ x.toNat = 0x8000000000000000 ∨ x.toNat = 0x7ff0000000000000 ∨
    (0 < x.toNat ∧ x.toNat < 0x7ff0000000000000) by omega) with h | h | h | ⟨p, t⟩
  · have e := word h
    exact .inl ⟨e, by rw [e]; exact z⟩
  · have e := word h
    exact .inr (.inl ⟨e, by rw [e]; exact nz⟩)
  · have e := word h
    exact .inr (.inr (.inr (.inl ⟨e, by rw [e]; exact i⟩)))
  · have m : x.toNat % 2^63 = x.toNat := by omega
    have fx : Float64.finite x := by
      change x.toNat % 2^63 < 0x7ff0000000000000
      omega
    have pos := (real64_sign (x := x) (by omega)).1 (by omega)
    exact .inr (.inr (.inl ⟨fx, pos, rsqrt_correct fx pos⟩))

end AsIfReal.Math64
