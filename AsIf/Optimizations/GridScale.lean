import AsIf.Float.EFT
import AsIf.Optimizations.OnlineSoftmax

/-!
Move powers of two across nearest-even rounding of exact grid counts.
Both inputs count units of the smallest subnormal. The smaller result may
be subnormal. Require gradual underflow and a finite magnitude bound.
-/

namespace AsIf.Grid
open Format OnlineSoftmax

/-- A strict half-unit neighborhood suffices throughout the finite grid.
Gaps above and below are at least one and need not coincide. -/
theorem round_near_code (f : Format) {d i z : Nat} (hd : 0 < d) (hi : i < f.inf)
    (near : 2 * distance (d * value f.n i) z < d) : round f d z = i := by
  have cut := (round_correct f hd z).2
  unfold distance at near
  rcases Nat.lt_trichotomy (round f d z) i with lt | eq | gt
  · have jump := Nat.mul_le_mul_left d (increasing f.nt lt)
    rw [Nat.mul_succ] at jump
    have monot := Nat.mul_le_mul_left d (monotone f.nt lt)
    simp only [Nat.succ_eq_add_one] at monot
    have cross := (cut (round f d z) (by omega)).mpr (Or.inl (by omega))
    exact False.elim (Nat.lt_irrefl _ cross)
  · exact eq
  · have jump := Nat.mul_le_mul_left d (increasing f.nt (Nat.lt_succ_self i))
    rw [Nat.mul_succ] at jump
    simp only [Nat.succ_eq_add_one] at jump
    have h := (cut i hi).mp gt
    unfold Above at h
    omega

/-- Exact criterion for moving a power-of-two division before RN-even.
Inputs are nonnegative rational multiples of one minimum subnormal.
The equation is on grid values. The reduced result may be subnormal. -/
theorem rounded_div_pow_iff (f : Format) (heven : f.n % 2 = 0)
    {d z : Nat} (hd : 0 < d) (fin : round f d z < f.inf) (s : Nat) :
    value f.n (round f (d * 2^s) z) * 2^s = value f.n (round f d z) ↔
    2^s ∣ value f.n (round f d z) := by
  constructor
  · intro h
    exact ⟨_, h.symm.trans (Nat.mul_comm ..)⟩
  rintro ⟨q, eq⟩
  by_cases normal : f.n + s * f.n ≤ round f d z
  · rw [round_scale_down f heven hd normal fin, value_sub_mul_n f.nt normal]
  by_cases same : s = 0
  · simp [same]
  have gap : spacing f.n (round f d z) < 2^s := by
    have cut : round f d z / f.n < s + 1 := by
      apply (Nat.div_lt_iff_lt_mul f.nt).mpr
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show round f d z / f.n - 1 < s by omega)
  have err := Nat.lt_of_le_of_lt (EFT.round_error f hd z fin)
    (Nat.mul_lt_mul_of_pos_left gap hd)
  rw [eq, ← Nat.mul_assoc] at err
  have hq : q < f.n := by
    have h := increasing f.nt (Nat.lt_of_not_ge normal)
    rw [eq, value_add_mul_n f.nt (Nat.le_refl _), Nat.mul_comm _ (2^s)] at h
    simp only [value, spacing, Nat.div_self f.nt, Nat.mod_self] at h
    exact Nat.lt_of_mul_lt_mul_left (by simpa using h : 2^s * q < 2^s * f.n)
  have small : value f.n q = q := by
    simp [value, spacing, Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
  have inside : q < f.inf := by
    have h : q ≤ round f d z := Nat.le_of_not_gt fun lt => by
      have rel := increasing f.nt lt
      rw [eq, small] at rel
      exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)) rel
    exact Nat.lt_of_le_of_lt h fin
  rw [round_near_code f (Nat.mul_pos hd (Nat.two_pow_pos s)) inside
    (by rw [small]; exact err), small, eq, Nat.mul_comm]

/-- Any power of two common to the input grid counts survives rounding.
Below the requested spacing, both the exact and rounded counts are
multiples of the local spacing. Their distance cannot reach a full step.
At larger spacings every grid point is already on the requested lattice. -/
theorem round_lattice (f : Format) {e z : Nat}
    (fin : round f 1 z < f.inf) (h : 2^e ∣ z) : 2^e ∣ value f.n (round f 1 z) := by
  let k := round f 1 z
  have hv : spacing f.n k ∣ value f.n k := Nat.dvd_mul_left ..
  by_cases hi : e ≤ k / f.n - 1
  · exact Nat.dvd_trans (Nat.pow_dvd_pow _ hi) hv
  have hz : spacing f.n k ∣ z := Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) h
  have hd : spacing f.n k ∣ distance (value f.n k) z :=
    Nat.dvd_add (Nat.dvd_sub hv hz) (Nat.dvd_sub hz hv)
  have err := EFT.round_error f (by decide : 0 < 1) z fin
  simp only [Nat.one_mul] at err
  change 2 * distance (value f.n k) z ≤ spacing f.n k at err
  by_cases zero : distance (value f.n k) z = 0
  · unfold distance at zero
    have eq : value f.n k = z := by omega
    exact eq.symm ▸ h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero zero) hd
  omega

/-- Sufficient condition which can be checked before rounding. -/
theorem rounded_mul_pow (f : Format) (heven : f.n % 2 = 0) {z s : Nat}
    (fin : round f 1 (z * 2^s) < f.inf) :
    value f.n (round f 1 (z * 2^s)) = value f.n (round f 1 z) * 2^s := by
  have c := (rounded_div_pow_iff f heven (by decide) fin s).mpr
    (round_lattice f fin (Nat.dvd_mul_left ..))
  have cancel : round f (1 * 2^s) (z * 2^s) = round f 1 z := by
    apply Nat.le_antisymm
    · exact round_mono f (Nat.mul_pos (by decide) (Nat.two_pow_pos s)) (by decide)
        (by simp [Nat.mul_comm])
    · exact round_mono f (by decide) (Nat.mul_pos (by decide) (Nat.two_pow_pos s))
        (by simp [Nat.mul_comm])
  rw [cancel] at c
  exact c.symm

/-- Converse to the significand condition in `EFT.exists_code_of_mant`
when all trailing zeros have been removed. No finite exponent can make
an odd significand exceeding the precision fit. -/
theorem odd_mant_lt (f : Format) {i m e : Nat}
    (eq : value f.n i = m * 2^e) (odd : m % 2 = 1) : m < 2 * f.n := by
  rw [Dyadic.fields] at eq
  have bound : Dyadic.mant f.n i < 2 * f.n := by
    have := Nat.mod_lt i f.nt
    unfold Dyadic.mant
    split <;> omega
  have le : Dyadic.shift f.n i ≤ e := by
    apply Nat.le_of_not_gt
    intro high
    have even : 2 ∣ m := by
      apply Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos e)
      rw [← eq, ← Nat.pow_succ']
      exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 high) _
    omega
  have lt := Nat.mul_lt_mul_of_pos_right bound (Nat.two_pow_pos (Dyadic.shift f.n i))
  rw [eq] at lt
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)))

end AsIf.Grid
