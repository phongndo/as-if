import AsIfReal.Math64.ExpStep
import AsIfReal.Math64.Irrational10

/-!
Midpoints as an odd number times a power of two, and the powers of ten among the binary64 numbers
and their midpoints: `10^0` to `10^22` are numbers, `10^23` is a midpoint, and there are no others.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 _root_.AsIf.Dyadic Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **A midpoint is an odd number of at most 54 bits** times a power of two. -/
theorem cut_odd (i : ℕ) : ∃ M : ℕ, ∃ d : ℤ, M % 2 = 1 ∧ M < 2^54 ∧
    cut .binary64 i = M * 2^d := by
  have h : value (2^52) i + value (2^52) (i+1) = (2 * mant (2^52) i + 1) * 2^(i/2^52 - 1) := by
    rw [step (by decide), fields]
    unfold spacing shift
    ring
  refine ⟨2 * mant (2^52) i + 1, ((i/2^52 - 1 : ℕ) : ℤ) - 1075, by omega, ?_, ?_⟩
  · unfold mant; split <;> omega
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Format.binary64.q + 1 := ⟨_, rfl⟩
    have q' : q = 1075 := hq
    unfold cut
    rw [show Format.binary64.n = 2^52 from rfl, h, ← hq, zpow_sub₀ two_ne_zero, zpow_natCast,
      show (1075:ℤ) = (q:ℤ) by omega, zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_assoc]

/-- A number of 53 bits that is no midpoint. -/
theorem dyadic_ne_cut {m e : ℤ} (hm : |m| ≤ 2^53) (he : -1074 ≤ e) (p : 0 ≤ (m:ℝ) * 2^e)
    (r : |(m:ℝ) * 2^e| ≤ 2^1023) (i : ℕ) : (m:ℝ) * 2^e ≠ cut .binary64 i := by
  obtain ⟨c, -, hc⟩ := exists_word hm he r
  have := (real64_code c).1
  rw [hc, abs_of_nonneg p] at this
  rw [this]
  exact ExpStep.point_ne_cut _ _

/-- **`10^j` is a midpoint for `j = 23` only.** -/
theorem ten_ne_cut {j : ℕ} (h : j ≠ 23) (i : ℕ) : (10:ℝ)^j ≠ cut .binary64 i := by
  obtain ⟨M, d, -, lt, eq⟩ := cut_odd i
  intro c
  have s := (ten_short (c.trans eq)).2 lt
  have five : 5^j ≤ 2^53 := (Nat.pow_le_pow_right (by norm_num) (show j ≤ 22 by omega)).trans
    (by norm_num)
  have e : (10:ℝ)^j = ((5^j : ℕ) : ℤ) * 2^(j:ℤ) := by rw [ten_split, Int.cast_natCast]
  have big : |(10:ℝ)^j| ≤ 2^1023 := by
    rw [abs_of_pos (by positivity)]
    calc (10:ℝ)^j ≤ 10^22 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 2^100 := by norm_num
      _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  refine dyadic_ne_cut (m := ((5^j : ℕ) : ℤ)) (e := j) ?_ (by omega) (by positivity)
    (by rw [← e]; exact big) i (by rw [← e]; exact c)
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast five

/-- `10^x` for a dyadic number `x` is no midpoint, except for `x = 23`. -/
theorem ten_rpow_ne_cut {m e : ℤ} (h : (m:ℝ) * 2^e ≠ 23) (i : ℕ) :
    (10:ℝ)^((m:ℝ) * 2^e) ≠ cut .binary64 i := by
  by_cases n : ∃ j : ℕ, (m:ℝ) * 2^e = j
  · obtain ⟨j, hj⟩ := n
    rw [hj, rpow_natCast]
    exact ten_ne_cut (by rintro rfl; exact h (by rw [hj]; norm_num)) i
  · obtain ⟨c, hc⟩ := ExpStep.cut_dyadic i
    rw [hc]
    exact ten_rpow_ne_dyadic _ _ (not_exists.mp n)

/-- The midpoint `10^23` goes to the even number below it. -/
theorem ten_23 : Nearest64 ((10:ℝ)^23) 0x44b52d02c7e14af6#64 := by
  have h : (10:ℝ)^23 = cut .binary64 0x44b52d02c7e14af6 := by
    unfold cut
    rw [show value Format.binary64.n 0x44b52d02c7e14af6 +
      value Format.binary64.n (0x44b52d02c7e14af6+1) = 10^23 * 2^(Format.binary64.q+1) by
        decide +kernel]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (by positivity)]
  have e : (0x44b52d02c7e14af6#64).toNat = 0x44b52d02c7e14af6 := by decide
  unfold Nearest64
  rw [e, h]
  refine ⟨by decide +kernel, fun i hi => ⟨fun l => .inl (cut_lt l), fun o => ?_⟩⟩
  rcases o with o | ⟨o, odd⟩
  · by_contra n
    exact absurd (cut_le (f := .binary64) (not_lt.mp n)) (not_le.mpr o)
  · by_contra n
    rcases Nat.lt_or_ge 0x44b52d02c7e14af6 i with l | l
    · exact absurd o (cut_lt l).ne'
    · have : i = 0x44b52d02c7e14af6 := by omega
      subst this
      exact absurd odd (by decide)

end AsIfReal.Math64
