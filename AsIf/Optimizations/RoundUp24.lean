import AsIf.Optimizations.Round24

/-!
Round signed dyadic numerators toward positive infinity, using the
same 24-bit significands and unbounded exponents as `Round24.rn`.
The rounded numerator is representable and is the least representable
integer above or equal to the input, including across binade boundaries.
-/

namespace AsIf.Round24

/-- Add the least nonnegative increment to the next grid point.
For negative inputs the magnitude rounds down. -/
def ru (v : Int) : Int := v + (-v) % (2^shift v.natAbs)

private theorem step_pos (v : Int) : (0 : Int) < 2^shift v.natAbs :=
  Int.pow_pos (by decide)

theorem le_ru (v : Int) : v ≤ ru v := by
  have := Int.emod_nonneg (-v) (Int.ne_of_gt (step_pos v))
  unfold ru
  omega

private theorem ru_lt (v : Int) : ru v < v + 2^shift v.natAbs := by
  have := Int.emod_lt_of_pos (-v) (step_pos v)
  unfold ru
  omega

private theorem ru_dvd (v : Int) : (2 : Int)^shift v.natAbs ∣ ru v := by
  let d := (2 : Int)^shift v.natAbs
  refine ⟨-((-v) / d), ?_⟩
  rw [Int.mul_neg, Int.mul_comm]
  change v + (-v) % d = -((-v) / d * d)
  have h := Int.ediv_mul_add_emod (-v) d
  grind

private theorem ru_le_multiple {v w : Int} (h : v ≤ w)
    (hd : (2 : Int)^shift v.natAbs ∣ w) : ru v ≤ w := by
  have small := ru_lt v
  obtain ⟨i, hi⟩ := ru_dvd v
  obtain ⟨j, hj⟩ := hd
  apply Int.le_of_not_gt
  intro bad
  have lt : j < i := (Int.mul_lt_mul_left (step_pos v)).mp (by rw [← hj, ← hi]; exact bad)
  have big := Int.mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega)
    (Int.le_of_lt (step_pos v))
  rw [Int.mul_add, Int.mul_one, ← hi, ← hj] at big
  omega

private theorem lower_step {n : Nat} (hs : shift n ≠ 0) : 2^23 * 2^shift n ≤ n := by
  unfold shift at *
  have nz : n ≠ 0 := by intro z; rw [z, Nat.log2_zero] at hs; omega
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  exact Nat.log2_self_le nz

private theorem dvd_large {w : Int} {k : Nat}
    (hw : rn w = w) (large : 2^23 * 2^k ≤ w.natAbs) : (2 : Int)^k ∣ w := by
  obtain ⟨a, t, ha, eq⟩ := repr w
  rw [hw] at eq
  have mag : w.natAbs = a.natAbs * 2^t := by
    rw [eq, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have kt : k ≤ t := by
    apply Nat.le_of_not_lt
    intro lt
    have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ k from lt)
    rw [Nat.pow_succ] at low
    have high := Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide : 0 < 2) (n := t))
    omega
  rw [← Int.natAbs_dvd_natAbs, mag, Int.natAbs_pow]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 kt) (Nat.dvd_mul_left _ _)

/-- Every representable integer at least as large as v is at least ru v.
For v negative the top of its binade, closer to zero, is on the same grid. -/
theorem ru_least {v w : Int} (h : v ≤ w) (hw : rn w = w) : ru v ≤ w := by
  by_cases small : shift v.natAbs = 0
  · exact ru_le_multiple h (by simp [small])
  have low := lower_step small
  by_cases large : 2^23 * 2^shift v.natAbs ≤ w.natAbs
  · exact ru_le_multiple h (dvd_large hw large)
  let d := (2 : Int)^shift v.natAbs
  have cast : d = ↑(2^shift v.natAbs : Nat) := by rw [Int.natCast_pow]; rfl
  have hv : v ≤ d * (-8388608) := by rw [cast]; omega
  exact Int.le_trans (ru_le_multiple hv (Int.dvd_mul_right _ _)) (by rw [cast]; omega)

/-- The carry at the top of a positive binade is exact at the new exponent. -/
theorem ru_exact (v : Int) : rn (ru v) = ru v := by
  let d := (2 : Int)^shift v.natAbs
  have cast : d = ↑(2^shift v.natAbs : Nat) := by rw [Int.natCast_pow]; rfl
  have upper : v.natAbs < 2^24 * 2^shift v.natAbs := by
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by unfold shift; omega))
  have hi := ru_le_multiple (show v ≤ d * 16777216 by rw [cast]; omega)
    (Int.dvd_mul_right _ _)
  have lo := le_ru v
  rw [cast] at hi
  by_cases carry : ru v = (2 : Int)^24 * 2^shift v.natAbs
  · rw [carry, scale, show rn (2^24) = 2^24 by decide +kernel]
  · have dvd := Int.natAbs_dvd_natAbs.mpr (ru_dvd v)
    rw [Int.natAbs_pow] at dvd
    apply exact_multiple (k := shift v.natAbs) _ dvd
    rw [← show d = (2 : Int)^shift v.natAbs from rfl, cast] at carry
    omega

/-- Directed rounding can displace a value by up to one grid step. -/
theorem ru_error (v : Int) : (ru v - v)*2^23 ≤ ↑v.natAbs := by
  have le := ru_lt v
  have cast : (2 : Int)^shift v.natAbs = ↑(2^shift v.natAbs : Nat) := by
    rw [Int.natCast_pow]; rfl
  rw [cast] at le
  by_cases small : shift v.natAbs = 0
  · rw [small, Nat.pow_zero] at le
    omega
  have := lower_step small
  omega

/-- A relative error witness for the directed rounding, including zero.
D is the common positive denominator of the exact and rounded values. -/
theorem ru_relative (v : Int) {D : Rat} (_hD : 0 < D) :
    RootError.relativeUp ((v : Rat)/D) ((ru v : Rat)/D) := by
  unfold RootError.relativeUp RootError.U
  by_cases zero : v = 0
  · subst v
    refine ⟨0, by decide +kernel, by decide +kernel, ?_⟩
    rw [show ru 0 = 0 by decide +kernel]
    grind
  have pos := Rat.natCast_pos.mpr (show 0 < v.natAbs by omega)
  have lo := Rat.intCast_le_intCast.mpr (le_ru v)
  have hi := Rat.intCast_le_intCast.mpr (ru_error v)
  simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat,
    Rat.intCast_natCast] at hi
  let δ := ((ru v : Rat) - v) / v.natAbs
  have eq : δ*(v.natAbs : Rat) = (ru v : Rat) - v := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have nonneg : 0 ≤ δ := Rat.le_of_mul_le_mul_right (by grind) pos
  have bound : δ ≤ 2*(1/2^24) := Rat.le_of_mul_le_mul_right (by grind) pos
  rcases Int.le_total v 0 with neg | positive
  · refine ⟨-δ, by grind, by grind, ?_⟩
    rw [← Rat.intCast_natCast, show (v.natAbs : Int) = -v by omega, Rat.intCast_neg] at eq
    rw [Rat.div_def, Rat.div_def]
    grind
  · refine ⟨δ, by grind, bound, ?_⟩
    rw [← Rat.intCast_natCast, Int.natAbs_of_nonneg positive] at eq
    rw [Rat.div_def, Rat.div_def]
    grind

/-- Refining a dyadic numerator by k extra zero bits leaves its rounded
value unchanged, even for a negative input or a carry across a binade. -/
theorem ru_scale (v : Int) (k : Nat) : ru (v*2^k) = ru v * 2^k := by
  have pos : (0 : Int) < 2^k := Int.pow_pos (by decide)
  apply Int.le_antisymm
  · apply ru_least ((Int.mul_le_mul_right pos).mpr (le_ru v))
    rw [scale, ru_exact]
  by_cases small : v.natAbs < 2^24
  · exact Int.le_trans ((Int.mul_le_mul_right pos).mpr
      (ru_least (Int.le_refl _) (exact_small small))) (le_ru _)
  have large : 2^(23+k) ≤ (v*2^k).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have need : k ≤ shift (v*2^k).natAbs := by
    have nz : (v*2^k).natAbs ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large)
    have := (Nat.le_log2 nz).mpr large
    unfold shift
    omega
  have dvd : (2 : Int)^k ∣ 2^shift (v*2^k).natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_pow]
    exact Nat.pow_dvd_pow _ need
  obtain ⟨w, eq⟩ := Int.dvd_trans dvd (ru_dvd _)
  rw [Int.mul_comm _ w] at eq
  have h := le_ru (v*2^k)
  have e := ru_exact (v*2^k)
  rw [eq, scale] at e
  rw [eq] at h ⊢
  exact (Int.mul_le_mul_right pos).mpr
    (ru_least ((Int.mul_le_mul_right pos).mp h) (Int.eq_of_mul_eq_mul_right (by omega) e))

end AsIf.Round24
