import AsIf.Optimizations.ScaleRNE
import AsIf.Float.EFT

/-!
One rounding on a coarser grid, retaining only the direction of the
error of the original rounding. An exact nonnegative value z/d is
within one unit of the integer m. The new step is any positive even
number 2b. Every new midpoint is an integer. The sign of z/d − m
therefore suffices even if the error is much smaller than the ulp of
a floating-point midpoint. The target includes a carry to min-normal.
-/

namespace AsIf.PairRound
open Grid

def direction (z x : Nat) : Ordering :=
  if x < z then .gt else if x = z then .eq else .lt

def push (r : Ordering) (q : Nat) : Bool :=
  r == .gt || (r == .eq && q % 2 == 1)

def shift (m b : Nat) (r : Ordering) : Nat :=
  let q := m / (2*b)
  let a := m % (2*b)
  if b < a ∨ (b = a ∧ push r q) then q+1 else q

private theorem gate {z d m : Nat} (lo : d*m < z+d) (hi : z < d*m+d) (i t : Nat) :
    d*t < z ∨ (d*t = z ∧ i % 2 = 1) ↔
      t < m ∨ (t = m ∧ push (direction z (d*m)) i) := by
  rcases Nat.lt_trichotomy t m with lt|eq|gt
  · have h := Nat.mul_le_mul_left d (show t+1 ≤ m by omega)
    rw [Nat.mul_succ] at h
    omega
  · subst t
    unfold direction
    split
    · simp [push]
      omega
    · split
      · simp [push]
        omega
      · simp [push]
        omega
  · have h := Nat.mul_le_mul_left d (show m+1 ≤ t by omega)
    rw [Nat.mul_succ] at h
    omega

private theorem step_cut (m b : Nat) (r : Ordering) (hb : 0 < b) (i : Nat) :
    i < shift m b r ↔ 2*b*i + b < m ∨ (2*b*i + b = m ∧ push r i) := by
  have h := Nat.mod_lt m (show 0 < 2*b by omega)
  have hu := Nat.div_add_mod m (2*b)
  unfold shift
  dsimp
  rcases Nat.lt_trichotomy i (m/(2*b)) with lt|eq|gt
  · have le := Nat.mul_le_mul_left (2*b) (show i+1 ≤ m/(2*b) by omega)
    rw [Nat.mul_succ] at le
    split <;> omega
  · subst i
    generalize m % (2*b) = a at *
    generalize 2*b*(m/(2*b)) = u at *
    have low : u + b < m ↔ b < a := by omega
    have tie : u + b = m ↔ b = a := by omega
    rw [low, tie]
    split <;> (rename_i h; simp [h])
  · have le := Nat.mul_le_mul_left (2*b) (show m/(2*b)+1 ≤ i by omega)
    rw [Nat.mul_succ] at le
    split <;> omega

private theorem cut {z d m b : Nat} (lo : d*m < z+d) (hi : z < d*m+d)
    (hb : 0 < b) (i : Nat) :
    i < shift m b (direction z (d*m)) ↔
      Above (d*(2*b)*i) (d*(2*b)*(i+1)) i z := by
  rw [step_cut _ _ _ hb, ← gate lo hi, Above, Nat.mul_succ, Nat.mul_add,
    ← Nat.mul_assoc, Nat.mul_left_comm d 2 b]
  omega

/-- Scale down to the unit-spaced portion of any binary grid. The error
hypotheses are strict one-unit bounds, allowing even inexact high parts
that did not arise from rounding to nearest. -/
theorem round_shift (f : Format) (hf : f.n < f.inf) {m b d z : Nat}
    (hd : 0 < d) (hb : 0 < b) (hm : m < 2*f.n)
    (lo : d*m < z+d) (hi : z < d*m+d) :
    round f (d*(2*b)) z = shift m b (direction z (d*m)) := by
  have hp : 0 < 2*b := by omega
  have hq : m / (2*b) < f.n := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm f.n]
    exact Nat.lt_of_lt_of_le hm (Nat.mul_le_mul_right _ (by omega))
  let r := shift m b (direction z (d*m))
  have le : r ≤ f.n := by unfold r shift; dsimp; split <;> omega
  change round f (d*(2*b)) z = r
  apply round_eq_of_bracket f (Nat.mul_pos hd hp) (Nat.lt_of_le_of_lt le hf)
  · rw [ScaleRNE.flat f (i := r-1) (by omega), ScaleRNE.flat f (i := r) (by omega)]
    by_cases h : r = 0
    · exact Or.inl h
    have lower := (cut lo hi hb (r-1)).mp (show r-1 < r by omega)
    rw [Nat.sub_add_cancel (by omega)] at lower
    exact Or.inr lower
  · rw [ScaleRNE.flat f (i := r) (by omega), ScaleRNE.flat f (i := r+1) (by omega),
        ← cut lo hi hb]
    exact Nat.lt_irrefl r

/-- Having a rounded high word suffices. The exact magnitude z/d and
the high word are both measured in units of the smallest subnormal.
The sign of their difference supplies the only additional information. -/
theorem from_high (f : Format) (hf : f.n < f.inf) {h b d z : Nat}
    (hd : 0 < d) (hb : 0 < b) (hh : round f d z = h) (fin : h < f.inf) :
    round f (d * spacing f.n h * (2*b)) z =
      shift (Dyadic.mant f.n h) b (direction z (d * value f.n h)) := by
  have e := EFT.round_error f hd z (by rwa [hh])
  rw [hh] at e
  have val : d * value f.n h = d * spacing f.n h * Dyadic.mant f.n h := by
    change d * (Dyadic.mant f.n h * spacing f.n h) = _
    ac_rfl
  have hp := Nat.mul_pos hd (spacing_pos f.n h)
  have hm : Dyadic.mant f.n h < 2*f.n := by
    have := Nat.mod_lt h f.nt
    unfold Dyadic.mant
    split <;> omega
  rw [val] at e ⊢
  unfold distance at e
  exact round_shift f hf hp hb hm (by omega) (by omega)

/-- Every shift larger than the significand width yields zero. -/
theorem vanish {b m : Nat} (hm : m < b) (r : Ordering) : shift m b r = 0 := by
  have h : m < 2*b := by omega
  simp [shift, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.not_lt_of_gt hm,
    Nat.ne_of_gt hm]

/-- All three lost positive ties in the original helper in units of
the least subnormal, alongside the results when the low part is lost. -/
theorem lost_ties :
    round Format.binary32 (2^28) (2^27+1) = 1 ∧
    round Format.binary32 (2^28) (2^27) = 0 ∧
    round Format.binary32 (2^27) (3*2^26-1) = 1 ∧
    round Format.binary32 (2^27) (3*2^26) = 2 ∧
    round Format.binary32 (2^38) (2^61-2^37-1) = 0x007fffff ∧
    round Format.binary32 (2^38) (2^61-2^37) = 0x00800000 := by
  decide +kernel

end AsIf.PairRound
