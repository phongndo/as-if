import AsIf.Float.Nearest

namespace AsIf.Optimizations.ReciprocalCycle
open Grid AsIf.Dyadic

/-- Above a normal predecessor, a dyadic with a significand less than
twice the predecessor's significand must reach the next grid point. -/
private theorem next_multiple {m x r k : Nat} (hm : m < 2 * x)
    (h : x * 2^r < m * 2^k) : (x + 1) * 2^r ≤ m * 2^k := by
  have hr : r ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    apply Nat.not_le_of_lt h
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hm)) ?_
    rw [Nat.mul_comm 2, Nat.mul_assoc, ← Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lt)
  have eq : 2^k = 2^(k-r) * 2^r := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  rw [eq, ← Nat.mul_assoc] at h ⊢
  exact Nat.mul_le_mul_right _ ((Nat.mul_lt_mul_right (Nat.pow_pos (by decide))).mp h)

/-- For a power-of-two divisor, if the rounded quotient has a normal
predecessor, its grid value cannot exceed the exact quotient. At the
overflow code this compares the virtual finite successor. -/
theorem power_lower (f : Format) {a y z : Nat}
    (hp : ∃ p : Nat, f.n = 2^p) (hy : 0 < y) (he : y % f.n = 0) (hz : f.n < z)
    (H : round f (value f.n y) (value f.n a * 2^f.q) = z) :
    value f.n y * value f.n z ≤ value f.n a * 2^f.q := by
  obtain ⟨p, hp⟩ := hp
  have power : value f.n y = 2^(p + shift f.n y) := by
    have hn := Nat.le_of_dvd hy (Nat.dvd_of_mod_eq_zero he)
    rw [fields, Nat.pow_add, ← hp]
    simp [mant, he, Nat.ne_of_gt (Nat.div_pos hn f.nt)]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_trans f.nt hz))
  have above : value f.n y * value f.n i < value f.n a * 2^f.q := by
    have hd := Division.positive f.nt hy
    have ⟨bound, cuts⟩ := round_correct f hd (value f.n a * 2^f.q)
    rw [H] at bound cuts
    have cut := (cuts i bound).mp (Nat.lt_succ_self i)
    have := scaled_increasing f hd (show i < i + 1 from Nat.lt_succ_self i)
    unfold Above at cut
    omega
  rw [step f.nt i]
  change value f.n y * (mant f.n i * 2^shift f.n i + 2^shift f.n i) ≤ _
  rw [← Nat.succ_mul]
  rw [fields f.n i] at above
  rw [power, Nat.mul_left_comm, ← Nat.pow_add, fields f.n a, Nat.mul_assoc,
    ← Nat.pow_add] at above ⊢
  exact next_multiple (Nat.lt_of_lt_of_le (Division.mant_lt f.nt a)
    (Nat.mul_le_mul_left _ (Division.normal f.nt (Nat.le_of_lt_succ hz)))) above

end AsIf.Optimizations.ReciprocalCycle
