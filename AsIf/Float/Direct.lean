import AsIf.Float.Dyadic
import AsIf.Float.Round

/-!
Compute the nearest grid point without binary search. One normalization
of the whole part of the quotient identifies the binade and the lower
neighbor. Keep the full numerator and denominator for the midpoint test.
-/

namespace AsIf.Grid

/-- `p` counts stored fraction bits and `d` is a positive denominator.
`z/d` is in units of the format's least positive subnormal. -/
def direct (f : Format) (p d z : Nat) :=
  let k := (Dyadic.split p (z/d) 0 0).1
  if f.inf ≤ k then f.inf else k + (exceeds f.n d z k).toNat

theorem direct_correct (f : Format) {p d : Nat} (digits : f.n = 2^p) (hd : 0 < d) (z : Nat) :
    direct f p d z = round f d z := by
  let k := (Dyadic.split p (z/d) 0 0).1
  have step : value f.n k ≤ z/d ∧ z/d < value f.n (k+1) := by
    have h := Dyadic.split_spec p (z/d) 0 0
    simp only [digits, k]
    generalize Dyadic.split p (z/d) 0 0 = r at *
    cases r
    simp only [Nat.pow_zero, Nat.mul_one] at h
    exact ⟨h.1, h.2.1⟩
  have low : d * value f.n k ≤ z := by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp step.1
  have high : z < d * value f.n (k+1) := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp step.2
  have ⟨bound, cut⟩ := round_correct f hd z
  have bot : min f.inf k ≤ round f d z := by
    apply Nat.le_of_not_gt
    intro lt
    have le := scaled_increasing f hd (show round f d z < k by omega)
    have h := Nat.mul_le_mul_left d (monotone f.nt (show round f d z + 1 ≤ k by omega))
    exact Nat.lt_irrefl _ ((cut _ (by omega)).mpr (.inl (by omega)))
  have top : round f d z ≤ k+1 := by
    apply Nat.le_of_not_gt
    intro lt
    have h := (cut (k+1) (by omega)).mp lt
    have le := scaled_increasing f hd (show k+1 < k+1+1 by omega)
    unfold Above at h
    omega
  change (if f.inf ≤ k then f.inf else k + (exceeds f.n d z k).toNat) = _
  split
  · omega
  · have h := (exceeds_iff f.n d z k).trans (cut k (by omega)).symm
    cases e : exceeds f.n d z k <;> simp [e] at h ⊢ <;> omega

end AsIf.Grid
