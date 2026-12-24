import AsIf.Math64.Source.LogDd
import AsIfReal.Math64.DdOps
import AsIfReal.Math64.DdRound
import AsIfReal.Math64.LogRound

/-!
**`asif_m64_log_dd` is the natural logarithm of a double-double**: `log_dd_spec`. The relative error
is below `17/16 * 2^-65`, also for a double-double close to 1, as long as the logarithm is at least
`2^-28` in size.
-/

namespace AsIfReal.Math64.LogDd
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : Sdd} {X κ ε : ℝ}

/-- `ln (1+w)` is close to `w`. -/
theorem log_near {w : ℝ} (h : |w| ≤ 1/2^40) : |log (1+w) - w| ≤ (1+1/2^30) * w^2 := by
  obtain ⟨a, b⟩ := abs_le.mp h
  norm_num at a b
  have p : 0 < 1+w := by linarith
  have up := log_le_sub_one_of_pos p
  have low := one_sub_inv_le_log_of_pos p
  have e : 1 - (1+w)⁻¹ = w - w^2/(1+w) := by field_simp; ring
  rw [e] at low
  have q : w^2/(1+w) ≤ (1+1/2^30) * w^2 := by
    rw [div_le_iff₀ p]
    have : 1 ≤ (1+1/2^30) * (1+w) := by linarith
    calc w^2 = w^2 * 1 := (mul_one _).symm
      _ ≤ w^2 * ((1+1/2^30) * (1+w)) := by gcongr
      _ = _ := by ring
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg w]

/-- The integer and the exponent are those of `asif_m64_normalize` for a normal number. -/
theorem parts_eq {u : W64} (h : 2^52 ≤ u.toNat) :
    Sscaled.mk ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64) ((u >>> 52) + 51#64) =
      asif_m64_normalize u := by
  have n : (u >>> 52 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    have e := congrArg BitVec.toNat e
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl] at e
    omega
  unfold asif_m64_normalize
  dsimp only
  rw [n]
  rfl

/-- A positive number that is not tiny has a normal word. -/
theorem word_normal {u : W64} (fu : finite u) (h : 1/2^1000 ≤ real64 u) :
    2^52 ≤ u.toNat ∧ u.toNat < 0x7ff0000000000000 := by
  have pos : 0 < real64 u := lt_of_lt_of_le (by positivity) h
  obtain ⟨h0, h1⟩ := LogRound.positive fu pos
  refine ⟨?_, h1⟩
  by_contra c
  have le := point_le (f := .binary64) (not_le.mp c).le
  have b := (real64_power (w := 0x0010000000000000#64) (b := 1) rfl le_rfl (by norm_num)).2
  rw [real64_pos (by decide), show (0x0010000000000000#64).toNat = 2^52 from rfl] at b
  rw [b, ← real64_pos (by omega)] at le
  have : (2:ℝ)^(((1:ℕ):ℤ) - 1023) < 1/2^1000 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  exact absurd (h.trans le) (not_le.mpr this)

/-- The sizes of all numbers in the last step, and the two bounds. -/
theorem last_step {Y L M hi lo q w e1 e2 t : ℝ} (hY : Y = hi + lo) (M1 : 1/2^28 ≤ |M|)
    (M2 : |M| ≤ 2^10) (hlo : |lo| ≤ |Y|/2^53) (a1 : |Y - L| ≤ 1/2^72) (a2 : |Y - L| ≤ |L|/2^65)
    (hw : |w| ≤ 1/2^50) (hq : |q - w| ≤ |w|/2^53 + 1/2^200) (hL : M = L + w + e1 - e2)
    (h1 : |e1| ≤ (1+1/2^30) * w^2) (h2 : |e2| ≤ (1+1/2^20)/2^98)
    (ht : |t - (lo + q)| ≤ |lo + q|/2^53) :
    |t| ≤ |hi| ∧ |hi| ≤ 2^11 ∧ |hi + t - M| ≤ 17/16/2^72 ∧ |hi + t - M| ≤ 17/16/2^65 * |M| := by
  have w2 : w^2 ≤ 1/2^100 := by
    rw [← sq_abs]
    calc |w|^2 ≤ (1/2^50)^2 := by gcongr
      _ = _ := by norm_num
  have E1 : |e1| ≤ (1+1/2^30)/2^100 := by
    have := mul_le_mul_of_nonneg_left w2 (by norm_num : (0:ℝ) ≤ 1+1/2^30)
    exact h1.trans (this.trans (le_of_eq (by ring)))
  -- The logarithm of the high word is not far from the result.
  have L1 : |L| ≤ |M| + 1/2^49 := by
    have : L = M - w - e1 + e2 := by linarith
    rw [this]
    have := abs_add_le (M - w - e1) e2
    have := abs_sub (M - w) e1
    have := abs_sub M w
    norm_num at *
    linarith
  have L2 : |M| - 1/2^49 ≤ |L| := by
    have := abs_add_le (L + w) (e1 - e2)
    have := abs_add_le L w
    have := abs_sub e1 e2
    have e : M = L + w + (e1 - e2) := by linarith
    rw [e]
    norm_num at *
    linarith
  have Y1 : |Y| ≤ (1+1/2^65) * |L| := by
    have := abs_sub_abs_le_abs_sub Y L
    linarith
  have Y2 : (1-1/2^65) * |L| ≤ |Y| := by
    have := abs_sub_abs_le_abs_sub L Y
    rw [abs_sub_comm] at this
    linarith
  have Q : |q| ≤ (1+1/2^50)/2^50 := by
    have := abs_sub_abs_le_abs_sub q w
    norm_num at *
    linarith
  have S : |lo + q| ≤ |lo| + |q| := abs_add_le _ _
  have T : |t| ≤ (1+1/2^53) * |lo + q| := by
    have := abs_sub_abs_le_abs_sub t (lo + q)
    linarith
  have hi1 : |Y| - |lo| ≤ |hi| := by
    have := abs_add_le hi lo
    rw [← hY] at this
    linarith
  have hi2 : |hi| ≤ |Y| + |lo| := by
    have := abs_sub Y lo
    rw [show Y - lo = hi by linarith] at this
    linarith
  have total : |hi + t - M| ≤ |Y - L| + |t - (lo + q)| + |q - w| + |e1| + |e2| := by
    rw [show hi + t - M = (Y - L) + (t - (lo + q)) + (q - w) + -e1 + e2 by rw [hL, hY]; ring]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le ((Y - L) + (t - (lo + q)) + (q - w)) (-e1)
    have := abs_add_three (Y - L) (t - (lo + q)) (q - w)
    rw [abs_neg] at *
    linarith
  generalize |hi + t - M| = r at *
  norm_num at *
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end LogDd
open LogDd LogCore AsIf AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200 in
set_option maxRecDepth 10000 in
/-- **The logarithm of a double-double** `x` that stands for `X`, with a relative error below
`17/16 * 2^-65`, and an absolute one below `17/16 * 2^-72`. -/
theorem log_dd_spec {x : Sdd} {X κ ε : ℝ} (h : Approx κ ε x X) (κ1 : κ ≤ 1/2^50) (ε1 : ε ≤ 1/2^98)
    (lo : 1/2^900 ≤ X) (hi : X ≤ 2^900) (far : 1/2^28 ≤ |Real.log X|) :
    Approx (1/2^53) (17/16/2^65) (asif_m64_log_dd x) (Real.log X) ∧
      |realDD (asif_m64_log_dd x) - Real.log X| ≤ 17/16/2^72 := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) lo
  obtain ⟨H0, H1, H2, l⟩ := DdRound.words h X0 (κ1.trans (by norm_num)) (ε1.trans (by norm_num))
  obtain ⟨⟨fh, fl⟩, -⟩ := h.low
  have near := h.near
  have big : (1:ℝ)/2^1000 ≤ real64 x.hi := by
    refine le_trans ?_ H1
    have : (1:ℝ)/2^1000 ≤ 1/2^900*(1/2) := by
      rw [div_mul_div_comm, one_mul, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1:ℝ)/2^900 = z at *
    linarith
  obtain ⟨u1, u2⟩ := word_normal fh big
  -- `X * (1+d)` is the double-double, and `1+w` its ratio to the high word.
  obtain ⟨d, hd, ed⟩ : ∃ d, |d| ≤ 1/2^98 ∧ realDD x = X*(1+d) := by
    refine ⟨realDD x/X - 1, ?_, by field_simp; ring⟩
    rw [show realDD x/X - 1 = (realDD x - X)/X by field_simp, abs_div,
      div_le_iff₀ (abs_pos.mpr X0.ne')]
    exact near.trans (mul_le_mul_of_nonneg_right ε1 (abs_nonneg X))
  obtain ⟨w, ew⟩ : ∃ w, w = real64 x.lo/real64 x.hi := ⟨_, rfl⟩
  have hw : |w| ≤ 1/2^50 := by
    rw [ew, abs_div, abs_of_pos H0, div_le_iff₀ H0]
    exact l.trans (mul_le_mul_of_nonneg_right κ1 H0.le)
  have ex : realDD x = real64 x.hi*(1+w) := by rw [ew, realDD]; field_simp
  have d1 := abs_le.mp hd
  have w1 := abs_le.mp hw
  have p1 : 0 < 1+d := by norm_num at d1; linarith
  have p2 : 0 < 1+w := by norm_num at w1; linarith
  have logs : Real.log X = Real.log (real64 x.hi) + w + (Real.log (1+w) - w) - Real.log (1+d) := by
    have a := Real.log_mul X0.ne' p1.ne'
    have b := Real.log_mul H0.ne' p2.ne'
    rw [← ed] at a
    rw [← ex] at b
    linarith
  have h1 := log_near (hw.trans (by norm_num))
  have h2 : |Real.log (1+d)| ≤ (1+1/2^20)/2^98 := by
    have a := log_near (hd.trans (by norm_num))
    have b := abs_sub_abs_le_abs_sub (Real.log (1+d)) d
    have c : d^2 ≤ 1/2^98 * (1/2^98) := by
      rw [← sq_abs, sq]; gcongr
    norm_num at *
    linarith
  have M2 : |Real.log X| ≤ 2^10 := by
    have pow (n : ℕ) : Real.log (2^n) = n * Real.log 2 := Real.log_pow 2 n
    have a := Real.log_le_log X0 hi
    have b := Real.log_le_log (by positivity) lo
    rw [one_div, Real.log_inv, pow] at b
    rw [pow] at a
    have := log_two_bounds
    push_cast at a b
    rw [abs_le]
    constructor <;> linarith
  have ne : real64 x.hi ≠ 1 := by
    intro e
    rw [e, Real.log_one] at logs
    rw [logs] at far
    have a := abs_add_le (0 + w) (Real.log (1+w) - w)
    have b := abs_sub (0 + w + (Real.log (1+w) - w)) (Real.log (1+d))
    have c : w^2 ≤ 1/2^50 * (1/2^50) := by
      rw [← sq_abs, sq]; gcongr
    rw [zero_add] at a b far
    norm_num at *
    linarith
  obtain ⟨⟨fy, fz⟩, hlo, a1, a2⟩ := ln_correct (by omega) u2 ne
  -- The quotient and the sum of the low words.
  have rw' : |real64 x.lo/real64 x.hi| ≤ 1/2^50 := ew ▸ hw
  obtain ⟨fq, hq⟩ := ddiv_spec fl fh H0.ne' (rw'.trans (by norm_num))
  have hq : |real64 (ddiv x.lo x.hi) - w| ≤ |w|/2^53 + 1/2^200 := by
    rw [ew]
    exact hq.trans (by gcongr; exact tiny_le (by norm_num))
  unfold asif_m64_log_dd
  dsimp only
  rw [parts_eq u1]
  generalize asif_m64_ln (asif_m64_normalize x.hi) = y at *
  have sizes : |real64 y.lo| ≤ 2^12 ∧ |real64 (ddiv x.lo x.hi)| ≤ 1 := by
    have L1 : |Real.log (real64 x.hi)| ≤ 2^11 := by
      have e : Real.log (real64 x.hi) = Real.log X - w - (Real.log (1+w) - w) + Real.log (1+d) := by
        linarith
      have a := abs_add_le (Real.log X - w - (Real.log (1+w) - w)) (Real.log (1+d))
      have b := abs_sub (Real.log X - w) (Real.log (1+w) - w)
      have c := abs_sub (Real.log X) w
      have g : w^2 ≤ 1/2^50 * (1/2^50) := by
        rw [← sq_abs, sq]; gcongr
      rw [e]
      norm_num at *
      linarith
    have b := abs_sub_abs_le_abs_sub (realDD y) (Real.log (real64 x.hi))
    have c := abs_sub_abs_le_abs_sub (real64 (ddiv x.lo x.hi)) w
    norm_num at *
    constructor <;> linarith
  obtain ⟨ft, ht⟩ := dadd_spec fz fq (((abs_add_le _ _).trans (add_le_add sizes.1 sizes.2)).trans
    (by
      calc (2:ℝ)^12 + 1 ≤ 2^13 := by norm_num
        _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨t1, t2, e1, e2⟩ := last_step rfl far M2 hlo a1 a2 hw hq logs h1 h2 ht
  have r2 : |real64 y.hi| ≤ 2^1020 := t2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have low := fast_two_sum_low fy ft r2 (t1.trans r2) (.inl t1)
  have sum := (fast_two_sum fy ft r2 (t1.trans r2) (.inl t1)).2.2.1
  exact ⟨⟨low, by rw [sum]; exact e2⟩, by rw [sum]; exact e1⟩
