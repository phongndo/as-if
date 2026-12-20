import AsIf.Float.AddError

/-!
FastTwoSum: when |a| ≥ |b|, s = RN(a+b) and the sum stays finite,
the two subtractions s-a and b-(s-a) are both exact.
-/

namespace AsIf.EFT
open Grid

variable {f : Format} {x a b s t r : Int}

theorem mant_small (f : Format) (i : Nat) :
    (if i/f.n = 0 then 0 else f.n) + i%f.n < 2*f.n := by
  have := Nat.mod_lt i f.nt
  split <;> omega

theorem room (f : Format) (i : Nat) :
    value f.n i + spacing f.n i ≤ 2 * f.n * spacing f.n i := by
  have h := Nat.mul_le_mul_right (spacing f.n i) (Nat.succ_le_of_lt (mant_small f i))
  rw [Nat.succ_mul] at h
  exact h

/-- Rounding cannot go beyond a representable upper bound, even if that
bound requires a larger exponent range. -/
theorem RN.cap (h : RN f x s) {m w : Nat} (hm : m < 2*f.n)
    (upper : x.natAbs ≤ m * 2^w) : s.natAbs ≤ m * 2^w := by
  by_cases fits : m * 2^w ≤ value f.n (f.inf-1)
  · obtain ⟨i,hi,hv⟩ := exists_code_of_mant f hm fits
    have hl := round_mono f (a := x.natAbs) (by decide : 0 < 1) (by decide : 0 < 1)
      (show 1*x.natAbs ≤ 1*(1*value f.n i) by rw [hv]; simpa using upper)
    rw [round_exact f (by decide : 0 < 1) (Nat.le_of_lt hi)] at hl
    rw [← h.mag, ← hv]
    rcases Nat.eq_or_lt_of_le hl with eq|lt
    · rw [eq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (increasing f.nt lt)
  · have := h.fits.bound
    omega

theorem RN.twice (h : RN f x s) (ha : Fits f a)
    (le : x.natAbs ≤ 2*a.natAbs) : s.natAbs ≤ 2*a.natAbs := by
  obtain ⟨i,_,eq⟩ := ha
  rw [← eq, value, spacing, Nat.mul_comm 2, Nat.mul_assoc, ← Nat.pow_succ] at le ⊢
  exact h.cap (mant_small f i) le

theorem RN.difference (h : RN f (a+b) s) (ha : Fits f a) (hb : Fits f b)
    (order : b.natAbs ≤ a.natAbs) : Fits f (s-a) := by
  have ep := h.pos
  have en := h.neg
  have upper := h.twice ha (by omega)
  have cap := ha.bound
  have bound : (s-a).natAbs ≤ a.natAbs := by omega
  rcases Nat.le_total a.natAbs s.natAbs with as'|sa
  · obtain ⟨i,_,eq⟩ := id ha
    have dvd := Int.dvd_sub (h.fits.multiple (i := i) (by omega))
      (ha.multiple (Nat.le_of_eq eq))
    have := magnitude_lt f i
    exact fits_of_multiple dvd (by omega) (by omega)
  · by_cases sb : s.natAbs ≤ b.natAbs
    · rw [h.cancel ha hb sa sb, show a+b-a=b by omega]
      exact hb
    have dvd := Int.dvd_sub (h.fits.multiple (Nat.le_of_eq h.mag))
      (ha.multiple (Nat.le_trans (Nat.le_of_eq h.mag) sa))
    have free := room f (round f 1 (a+b).natAbs)
    rw [h.mag] at free
    have := h.error
    exact fits_of_multiple dvd (by omega) (by omega)

/-- The two residual operations in magnitude-ordered FastTwoSum. -/
theorem fastTwoSum (ha : Fits f a) (hb : Fits f b) (order : b.natAbs ≤ a.natAbs)
    (sum : RN f (a+b) s) (diff : RN f (s-a) t) (error : RN f (b-t) r) :
    t = s-a ∧ s+r = a+b := by
  have eq := diff.exact (sum.difference ha hb order)
  have hr : Fits f (b-t) := by rw [show b-t = a+b-s by omega]; exact sum.residual ha hb
  have := error.exact hr
  omega

end AsIf.EFT
