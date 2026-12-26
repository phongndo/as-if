import AsIf.Optimizations.HypotExact
import AsIfReal.Nearest
import Mathlib.Data.Nat.Prime.Basic

/-!
# Algebraic tests at binary32 rounding boundaries

Write `a / 2^149` for the input magnitude and `mid i / 2^150` for a cut.
The polynomial tests for five functions in `tests/oracle/second_bounds.h`
cannot have zero residual on their regular domains. The exponent of the cut
matters near underflow. The significand alone would miss the case `mid i = 1`.
-/

namespace AsIfReal.AlgebraicCuts

set_option exponentiation.threshold 600

open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid

abbrev mag (x : BitVec 32) := value F.n (x.toNat % F.sign)

private theorem odd_one {m k : ℕ} (hm : Odd m) (d : m ∣ 2^k) : m = 1 := by
  have cop := (Nat.coprime_two_right.mpr hm).pow_right k
  exact Nat.eq_one_of_dvd_one (cop.dvd_of_dvd_mul_right (by simpa))

private theorem small {i k : ℕ} {x : BitVec 32} (fin : finite x) (pos : 0 < mag x)
    (d : mid i ∣ mag x * 2^k) : Odd (mid i) ∧ mid i < 2^24 := by
  obtain ⟨m, e, hm, _, hx⟩ := HypotExact.f32_value_decomp fin
  change mag x = m * 2^e at hx
  obtain ⟨M, E, eq, _, _, he⟩ := mid_spec i
  have odd : Odd (2*M+1) := ⟨M, rfl⟩
  have dv : 2*M+1 ∣ mag x * 2^k := dvd_trans (by rw [eq]; exact dvd_mul_right _ _) d
  rw [hx, mul_assoc, ← pow_add] at dv
  have co := (Nat.coprime_two_right.mpr odd).pow_right (e+k)
  have lim := Nat.le_of_dvd (show 0 < m by
    by_contra! h
    simp [hx, Nat.eq_zero_of_le_zero h] at pos) (co.dvd_of_dvd_mul_right dv)
  have zero : E = 0 := by omega
  rw [eq, zero, pow_zero, mul_one]
  exact ⟨odd, by omega⟩

/-- A reciprocal root at a cut forces the cut to be a power of two.
Only the first cut qualifies. The coefficient bound excludes that cut. -/
theorem reciprocal {i N k q : ℕ} (lt : N < 2^k) : N * mid i ^ (q+1) ≠ 2^k := by
  intro eq
  obtain ⟨M, E, h, _, _, he⟩ := mid_spec i
  have dvd : 2*M+1 ∣ 2^k := by
    rw [← eq, h, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have one := odd_one (show Odd (2*M+1) from ⟨M, rfl⟩) dvd
  have zero : E = 0 := by omega
  rw [h, one, zero, pow_zero, one_mul, one_pow, mul_one] at eq
  exact lt.ne eq

/-- Magnitude of x/(1+|x|). -/
theorem softsign {x : BitVec 32} (fin : finite x) (pos : 0 < mag x) (i : ℕ) :
    mid i * (2^149 + mag x) ≠ mag x * 2^150 := by
  intro eq
  obtain ⟨odd, lt⟩ := small fin pos (show mid i ∣ mag x * 2^150 from ⟨_, eq.symm⟩)
  have h : (2^150 - mid i) * (2^149 + mag x) = 2^299 := by
    rw [Nat.sub_mul, eq, mul_add, mul_comm (2^150) (mag x), Nat.add_sub_cancel, ← pow_add]
  have := Nat.odd_iff.mp odd
  have hodd : Odd (2^150 - mid i) := Nat.odd_iff.mpr (by omega)
  have := odd_one hodd (show 2^150 - mid i ∣ 2^299 from ⟨_, h.symm⟩)
  omega

/-- Positive x. Squaring sqrt(1+x) = 1 + cut gives an odd square
on one side of an even difference. -/
theorem increment {x : BitVec 32} (fin : finite x) (pos : 0 < mag x) (i : ℕ) :
    mid i * (2^151 + mid i) ≠ mag x * 2^151 := by
  intro eq
  obtain ⟨odd, _⟩ := small fin pos (show mid i ∣ mag x * 2^151 from ⟨_, eq.symm⟩)
  have := Nat.odd_iff.mp (odd.mul odd)
  rw [mul_add] at eq
  omega

/-- Negative x. Squaring sqrt(1-|x|) = 1 - cut gives the other sign. -/
theorem decrement {x : BitVec 32} (fin : finite x) (pos : 0 < mag x) (i : ℕ) :
    mid i * 2^151 ≠ mag x * 2^151 + mid i * mid i := by
  intro eq
  have d : mid i ∣ mag x * 2^151 := by
    refine ⟨2^151 - mid i, ?_⟩
    rw [Nat.mul_sub, eq, Nat.add_sub_cancel]
  obtain ⟨odd, _⟩ := small fin pos d
  have := Nat.odd_iff.mp (odd.mul odd)
  omega

private theorem bound {x : BitVec 32} (fin : finite x) : mag x ≤ 2^277 := by
  obtain ⟨m, e, hm, he, hv⟩ := HypotExact.f32_value_decomp fin
  change mag x = m * 2^e at hv
  rw [hv, show 277 = 24 + 253 from rfl, pow_add]
  exact Nat.mul_le_mul hm.le (Nat.pow_le_pow_right (by decide) he)

theorem rcbrt {x : BitVec 32} (fin : finite x) (i : ℕ) :
    mag x * mid i ^ 3 ≠ 2^599 :=
  reciprocal (q := 2) (lt_of_le_of_lt (bound fin) (Nat.pow_lt_pow_right (by decide) (by decide)))

theorem rsqrt_add {x : BitVec 32} (fin : finite x) (i : ℕ) :
    (2^149 + mag x) * mid i ^ 2 ≠ 2^449 :=
  reciprocal (q := 1) (by have := bound fin; omega)

theorem rsqrt_sub (x : BitVec 32) (i : ℕ) :
    (2^149 - mag x) * mid i ^ 2 ≠ 2^449 :=
  reciprocal (q := 1) (by omega)

theorem lorentz (x : BitVec 32) (i : ℕ) :
    (2^298 - mag x ^ 2) * mid i ^ 2 ≠ 2^598 :=
  reciprocal (q := 1) (by omega)

end AsIfReal.AlgebraicCuts
