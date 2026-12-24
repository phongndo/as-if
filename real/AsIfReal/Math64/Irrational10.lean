import AsIfReal.Math64.Irrational

/-!
Where `10^x` and `log₁₀ x` take rational values. For a dyadic `x` the power `10^x` is dyadic only if
`x` is an integer that is not negative, and `log₁₀ x` is dyadic only if `x` is a power of 10. The
first half is about any base that a prime divides exactly once.
-/

namespace AsIfReal.Math64
open Real

/-- **A rational power of a base with a prime factor of multiplicity 1** is rational for integer
exponents only. -/
theorem irrational_base_rpow {p b : ℕ} [Fact p.Prime] (b0 : 0 < b) (h1 : padicValRat p b = 1)
    {r : ℚ} (h : r.den ≠ 1) : Irrational ((b:ℝ)^(r:ℝ)) := by
  rintro ⟨z, hz⟩
  have B : (0:ℝ) < b := by exact_mod_cast b0
  have e : (z:ℝ)^r.den = (b:ℝ)^r.num := by
    rw [hz, ← rpow_natCast, ← rpow_mul B.le, ← rpow_intCast]
    congr 1
    exact_mod_cast Rat.mul_den_eq_num r
  have e : z^r.den = (b:ℚ)^r.num := Rat.cast_injective (α := ℝ) (by push_cast; exact e)
  have v := congrArg (padicValRat p) e
  rw [padicValRat.pow, padicValRat.zpow, h1, mul_one] at v
  have dv : r.den ∣ r.num.natAbs := Int.natCast_dvd.mp ⟨_, v.symm⟩
  exact h (r.reduced.symm.eq_one_of_dvd dv)

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The prime 5 divides 10 once and 2 never. -/
theorem val_two : padicValRat 5 (2:ℚ) = 0 := by
  rw [show (2:ℚ) = ((2:ℕ):ℚ) by norm_num, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by norm_num)]
  rfl

theorem val_ten : padicValRat 5 ((10:ℕ):ℚ) = 1 := by
  rw [show ((10:ℕ):ℚ) = 5 * 2 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
    show padicValRat 5 (5:ℚ) = 1 from padicValRat.self (p := 5) (by norm_num), val_two, add_zero]

/-- `10^r` is rational for integers `r` only. -/
theorem irrational_ten_rpow {r : ℚ} (h : r.den ≠ 1) : Irrational ((10:ℝ)^(r:ℝ)) := by
  have := irrational_base_rpow (p := 5) (b := 10) (by norm_num) val_ten h
  exact_mod_cast this

/-- `log₁₀ q` is rational for powers of ten only. -/
theorem irrational_logb_ten {q : ℚ} (h : 0 < q) (p : ∀ k : ℤ, q ≠ 10^k) :
    Irrational (logb 10 q) := by
  rintro ⟨r, hr⟩
  have q0 : (0:ℝ) < q := by exact_mod_cast h
  have e : (10:ℝ)^(r:ℝ) = q := by rw [hr, rpow_logb (by norm_num) (by norm_num) q0]
  by_cases d : r.den = 1
  · refine p r.num ?_
    have : (r:ℝ) = ((r.num : ℤ) : ℝ) := by exact_mod_cast (Rat.den_eq_one_iff r).mp d |>.symm
    rw [this, rpow_intCast] at e
    exact Rat.cast_injective (α := ℝ) (by push_cast; exact e.symm)
  · exact irrational_ten_rpow d ⟨q, e.symm⟩

/-- A power of ten with a negative exponent is not dyadic, because of the prime 5. -/
theorem ten_zpow_ne_dyadic {j : ℤ} (hj : j < 0) (n k : ℤ) : (10:ℝ)^j ≠ n * 2^k := by
  intro h
  have h : (10:ℚ)^j = n * 2^k := Rat.cast_injective (α := ℝ) (by push_cast; exact h)
  have n0 : (n:ℚ) ≠ 0 := by
    intro z
    rw [z, zero_mul] at h
    exact absurd h (by positivity)
  have v := congrArg (padicValRat 5) h
  have t : padicValRat 5 (10:ℚ) = 1 := by exact_mod_cast val_ten
  rw [padicValRat.zpow, t, padicValRat.mul n0 (by positivity), padicValRat.zpow, val_two,
    padicValRat.of_int] at v
  omega

section Dyadic
variable {m e : ℤ} (n k : ℤ)

/-- **`10^x` for a dyadic `x`** is dyadic only if `x` is an integer from 0 on. -/
theorem ten_rpow_ne_dyadic (h : ∀ j : ℕ, (m:ℝ) * 2^e ≠ j) : (10:ℝ)^((m:ℝ) * 2^e) ≠ n * 2^k := by
  by_cases i : ∃ j : ℤ, (m:ℝ) * 2^e = j
  · obtain ⟨j, hj⟩ := i
    rw [hj, rpow_intCast]
    refine ten_zpow_ne_dyadic ?_ n k
    by_contra c
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp c)
    exact h a (by rw [hj, Int.cast_natCast])
  · rw [← dyadic_cast m e] at i ⊢
    refine (irrational_ten_rpow fun d => ?_).ne_dyadic n k
    exact i ⟨_, by exact_mod_cast ((Rat.den_eq_one_iff _).mp d).symm⟩

/-- **`log₁₀ x` for a dyadic `x > 0`** that is no power of 10 is irrational. -/
theorem irrational_logb_ten_dyadic (h : 0 < m) (h1 : ∀ j : ℕ, (m:ℝ) * 2^e ≠ 10^j) :
    Irrational (logb 10 (m * 2^e)) := by
  have pos : (0:ℚ) < m * 2^e := by positivity
  have h2 (j : ℤ) : (m * 2^e : ℚ) ≠ 10^j := by
    intro c
    have c := congrArg (fun q : ℚ => (q:ℝ)) c
    push_cast at c
    rcases lt_or_ge j 0 with l | l
    · exact ten_zpow_ne_dyadic l m e c.symm
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le l
      exact h1 a (by rw [c]; norm_cast)
  have := irrational_logb_ten pos h2
  rwa [dyadic_cast] at this

theorem logb_ten_ne_dyadic (h : 0 < m) (h1 : ∀ j : ℕ, (m:ℝ) * 2^e ≠ 10^j) :
    logb 10 (m * 2^e) ≠ n * 2^k := (irrational_logb_ten_dyadic h h1).ne_dyadic n k

/-- **`10^x` for a dyadic `x`** is dyadic exactly for the integers from 0 on. -/
theorem ten_rpow_dyadic_iff :
    (∃ n k : ℤ, (10:ℝ)^((m:ℝ) * 2^e) = n * 2^k) ↔ ∃ j : ℕ, (m:ℝ) * 2^e = j := by
  constructor
  · rintro ⟨n, k, h⟩
    by_contra c
    exact ten_rpow_ne_dyadic n k (not_exists.mp c) h
  · rintro ⟨j, h⟩
    exact ⟨10^j, 0, by rw [h, rpow_natCast]; push_cast; ring⟩

end Dyadic

/-- `10^j` as an odd part and a power of two. -/
theorem ten_split (j : ℕ) : (10:ℝ)^j = ((5^j : ℕ) : ℝ) * 2^(j:ℤ) := by
  rw [show (10:ℝ) = 5*2 by norm_num, mul_pow, zpow_natCast]; push_cast; rfl

/-- A number of the form `c * 2^d` that is `10^j` has at least the bits of `5^j`. -/
theorem ten_odd_le {j c : ℕ} {d : ℤ} (h : (10:ℝ)^j = c * 2^d) : 5^j ≤ c := by
  rw [ten_split] at h
  have o : 5^j % 2 = 1 := odd_pow (by norm_num) j
  rcases le_total (j:ℤ) d with l | l
  · exact (odd_part_aux o l h).1.le
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (j:ℤ) - d by omega)
    have hi : (j:ℤ) = d + i := by omega
    have p : (0:ℝ) < 2^d := by positivity
    rw [hi, zpow_add₀ (by norm_num), zpow_natCast, mul_comm ((2:ℝ)^d), ← mul_assoc] at h
    have h := mul_right_cancel₀ p.ne' h
    have h : 5^j * 2^i = c := by exact_mod_cast h
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (by positivity)

/-- Then `j ≤ 22` for 53 bits, and `j ≤ 23` for the 54 bits of a midpoint. -/
theorem ten_short {j c : ℕ} {d : ℤ} (h : (10:ℝ)^j = c * 2^d) :
    (c < 2^53 → j ≤ 22) ∧ (c < 2^54 → j ≤ 23) := by
  have le := ten_odd_le h
  constructor <;> intro hc <;> by_contra n
  · have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (show 23 ≤ j by omega)
    norm_num at this hc
    omega
  · have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (show 24 ≤ j by omega)
    norm_num at this hc
    omega

end AsIfReal.Math64
