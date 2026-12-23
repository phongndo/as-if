import AsIfReal.Math64.Normal
import AsIf.Math64.Cbrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
**The C function `as_if_cbrt_cr` rounds the real cube root correctly for every binary64 input.**

`AsIf.Math64.Cbrt.finite` gives the significand of the result and two inequalities between cubes.
Here they become inequalities between the real cube root and the midpoints around the result.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Math64 AsIf.Grid

set_option maxRecDepth 10000
set_option exponentiation.threshold 4000

/-- The real cube root of `v`, of either sign: the only real number with the cube `v`
(`cbrt_cube`, `cbrt_unique`). -/
noncomputable def cbrt (v : ℝ) : ℝ := if 0 ≤ v then v ^ (1/3:ℝ) else -((-v) ^ (1/3:ℝ))

theorem cube_injective {a b : ℝ} (h : a^3 = b^3) : a = b :=
  (Odd.strictMono_pow (R := ℝ) ⟨1, by norm_num⟩).injective h

theorem cbrt_cube (v : ℝ) : cbrt v ^ 3 = v := by
  have pos : ∀ {v : ℝ}, 0 ≤ v → (v ^ (1/3:ℝ)) ^ 3 = v := by
    intro v h
    rw [← Real.rpow_natCast, ← Real.rpow_mul h]
    norm_num
  unfold cbrt
  split
  · exact pos ‹_›
  · rw [Odd.neg_pow ⟨1, by norm_num⟩, pos (by linarith)]
    ring

theorem cbrt_unique {v y : ℝ} (h : y^3 = v) : y = cbrt v :=
  cube_injective (h.trans (cbrt_cube v).symm)

theorem cbrt_neg (v : ℝ) : cbrt (-v) = -cbrt v :=
  (cbrt_unique (by rw [Odd.neg_pow ⟨1, by norm_num⟩, cbrt_cube])).symm

theorem cbrt_pos {v : ℝ} (h : 0 < v) : 0 < cbrt v := by
  by_contra n
  have := Odd.pow_nonpos (n := 3) ⟨1, by norm_num⟩ (not_lt.mp n)
  rw [cbrt_cube] at this
  linarith

/-- The cube root of `v = m * 2^(3q) / 2^1126` next to the number `y * 2^(q+664) / 2^1074`. -/
theorem cbrt_nearest {v : ℝ} {m q y : ℕ} (hv : v = (m:ℝ) * 2^(3*q) / 2^1126) (m1 : 2^52 ≤ m)
    (hq : q ≤ 699) (below : (2*y-1)^3 < m * 2^107) (above : m * 2^107 < (2*y+1)^3)
    (lo : 2^52 ≤ y) (hi : y ≤ 2^53) :
    Nearest .binary64 (cbrt v) ((q + 664) * 2^52 + y) := by
  -- `s` is the exact significand.
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = cbrt ((m:ℝ) * 2^104) := ⟨_, rfl⟩
  have cube : s^3 = (m:ℝ) * 2^104 := by rw [hs, cbrt_cube]
  have root : cbrt v = s * 2^(q+664) / 2^1074 := by
    refine (cbrt_unique ?_).symm
    rw [div_pow, mul_pow, cube, hv, ← pow_mul, ← pow_mul, show (q+664)*3 = 3*q + 1992 by ring,
      pow_add, div_eq_div_iff (by positivity) (by positivity)]
    have e : (2:ℝ)^104 * 2^1992 * 2^1126 = 2^(1074*3) := by rw [← pow_add, ← pow_add]
    rw [← e]
    ring
  have mr : (2:ℝ)^52 ≤ m := by exact_mod_cast m1
  have mono : StrictMono fun x : ℝ => x^3 := Odd.strictMono_pow ⟨1, by norm_num⟩
  have twice : (2*s)^3 = (m:ℝ) * 2^107 := by rw [mul_pow, cube]; ring
  rw [root]
  refine nearest_normal ?_ lo hi ?_ ?_ (by omega)
  · refine mono.le_iff_le.mp ?_
    rw [cube]
    calc ((2:ℝ)^52)^3 = 2^52 * 2^104 := by norm_num
      _ ≤ _ := by gcongr
  · refine mono.lt_iff_lt.mp ?_
    rw [twice]
    have : ((2*y-1 : ℕ) : ℝ)^3 < (m:ℝ) * 2^107 := by exact_mod_cast below
    rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at this
  · refine mono.lt_iff_lt.mp ?_
    rw [twice]
    exact_mod_cast above

/-- **`as_if_cbrt_cr` is correctly rounded.** For every finite input that is not zero, normal or
subnormal, of either sign, the result is the real cube root rounded to nearest, ties to even. -/
theorem cbrt_correct {x : W64} (fx : Float64.finite x) (nz : real64 x ≠ 0) :
    Rounds64 (cbrt (real64 x)) (as_if_cbrt_cr x) := by
  obtain ⟨p, t⟩ := magnitude_range fx nz
  obtain ⟨m, q, y, hv, m1, -, hq, below, above, lo, hi, hw⟩ := Cbrt.finite p t
  have c := real64_split x
  have v0 : 0 < value (2^52) (x.toNat % 2^63) := by
    have := Grid.increasing (n := 2^52) (by norm_num) p
    omega
  obtain ⟨v, v1, v2, cp, cn⟩ : ∃ v : ℝ, 0 < v ∧ v = (m:ℝ) * 2^(3*q) / 2^1126 ∧
      (x.toNat < 2^63 → real64 x = v) ∧ (2^63 ≤ x.toNat → real64 x = -v) := by
    refine ⟨_, ?_, ?_, c⟩
    · exact div_pos (Nat.cast_pos.mpr v0) (by positivity)
    · exact scaled_value hv
  have near := cbrt_nearest v2 m1 hq below above lo hi
  have xl := x.isLt
  unfold Rounds64 Rounds
  rcases Nat.lt_or_ge x.toNat (2^63) with s | s
  · left
    rw [cp s, hw, Nat.div_eq_of_lt s, Nat.zero_mul, Nat.zero_add]
    exact ⟨cbrt_pos v1, near⟩
  · right
    rw [cn s, cbrt_neg, neg_neg, hw, show x.toNat / 2^63 = 1 by omega, Nat.one_mul,
      show Format.binary64.sign = 2^63 from rfl, Nat.add_sub_cancel_left]
    exact ⟨neg_lt_zero.mpr (cbrt_pos v1), Nat.le_add_right _ _, near⟩

/-- **Every input.** Zeros and infinities are returned unchanged, every NaN gives the NaN of the
model, and all other inputs are correctly rounded. -/
theorem cbrt_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ as_if_cbrt_cr x = x) ∨
    (Float64.finite x ∧ real64 x ≠ 0 ∧ Rounds64 (cbrt (real64 x)) (as_if_cbrt_cr x)) ∨
    (x.toNat % 2^63 = 0x7ff0000000000000 ∧ as_if_cbrt_cr x = x) ∨
    (0x7ff0000000000000 < x.toNat % 2^63 ∧ as_if_cbrt_cr x = 0x7ff8000000000000#64) := by
  have xl := x.isLt
  obtain ⟨z, nz, i, ni, nan⟩ := as_if_cbrt_cr_special
  have word : ∀ {n : ℕ}, x.toNat = n → x = BitVec.ofNat 64 n := by
    intro n h
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt xl])
  rcases Nat.eq_zero_or_pos (x.toNat % 2^63) with e | p
  · refine .inl ⟨e, ?_⟩
    rcases (show x.toNat = 0 ∨ x.toNat = 0x8000000000000000 by omega) with h | h
    · rw [word h]; exact z
    · rw [word h]; exact nz
  rcases Nat.lt_trichotomy (x.toNat % 2^63) 0x7ff0000000000000 with h | h | h
  · have fx : Float64.finite x := h
    have s := real64_sign p
    have ne : real64 x ≠ 0 := by
      rcases Nat.lt_or_ge x.toNat (2^63) with l | l
      · exact (s.1 l).ne'
      · exact (s.2 l).ne
    exact .inr (.inl ⟨fx, ne, cbrt_correct fx ne⟩)
  · refine .inr (.inr (.inl ⟨h, ?_⟩))
    rcases (show x.toNat = 0x7ff0000000000000 ∨ x.toNat = 0xfff0000000000000 by omega) with h | h
    · rw [word h]; exact i
    · rw [word h]; exact ni
  · exact .inr (.inr (.inr ⟨h, nan x h⟩))

end AsIfReal.Math64
