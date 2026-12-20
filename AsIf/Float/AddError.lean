import AsIf.Float.EFT

/-!
Exact addition errors for finite operands in a binary format. A signed
integer counts units of the smallest subnormal, identifying the two zeros.
The statements require a finite rounded sum. They allow cancellation,
subnormal inputs and gradual underflow.
-/

namespace AsIf.EFT
open Grid

/-- A finite representation exists, with either sign for zero. -/
def Fits (f : Format) (x : Int) := ∃ i < f.inf, value f.n i = x.natAbs

/-- The signed finite result of a nearest-even rounding on this grid. -/
structure RN (f : Format) (x s : Int) : Prop where
  fin : round f 1 x.natAbs < f.inf
  mag : value f.n (round f 1 x.natAbs) = s.natAbs
  pos : 0 ≤ x → 0 ≤ s
  neg : x ≤ 0 → s ≤ 0

variable {f : Format} {a b s x : Int}

theorem Fits.zero (f : Format) : Fits f 0 :=
  ⟨0,f.pos,by simp [value]⟩

theorem Fits.neg (h : Fits f a) : Fits f (-a) := by
  simpa only [Fits, Int.natAbs_neg] using h

theorem Fits.bound (h : Fits f a) : a.natAbs ≤ value f.n (f.inf - 1) := by
  obtain ⟨i,hi,eq⟩ := h
  rcases Nat.eq_or_lt_of_le (show i ≤ f.inf - 1 by omega) with e|lt
  · rw [← eq,e]; exact Nat.le_refl _
  · have := increasing f.nt lt
    omega

theorem RN.fits (h : RN f x s) : Fits f s := ⟨_,h.fin,h.mag⟩

theorem RN.error (h : RN f x s) :
    2 * (x-s).natAbs ≤ spacing f.n (round f 1 x.natAbs) := by
  have e := round_error f (by decide : 0 < 1) _ h.fin
  rw [h.mag, Nat.one_mul, Nat.one_mul] at e
  unfold distance at e
  have := h.pos
  have := h.neg
  omega

theorem RN.best (h : RN f x s) (ha : Fits f a) : (x-s).natAbs ≤ (x-a).natAbs := by
  obtain ⟨i,hi,eq⟩ := ha
  have := h.pos
  have := h.neg
  by_cases e : i = round f 1 x.natAbs
  · rw [e,h.mag] at eq
    omega
  · have le := round_optimal f (by decide : 0 < 1) x.natAbs i (by omega) e
    simp only [Nat.one_mul,h.mag,eq,distance] at le
    omega

theorem RN.exact (h : RN f x s) (hx : Fits f x) : s = x := by
  have := h.best hx
  omega

/-- Every finite value of at least the indicated magnitude lies on
the lattice of its binade, including at the subnormal seam. -/
theorem Fits.multiple (h : Fits f a) {i : Nat} (le : value f.n i ≤ a.natAbs) :
    (spacing f.n i : Int) ∣ a := by
  obtain ⟨j,_,eq⟩ := h
  have lt : i ≤ j := by
    apply Nat.le_of_not_gt
    intro h
    have := increasing f.nt h
    omega
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast, ← eq]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right (Nat.div_le_div_right lt) 1))
    (Nat.dvd_mul_left _ _)

theorem magnitude_lt (f : Format) (i : Nat) :
    value f.n i < 2 * f.n * spacing f.n i := by
  unfold value
  apply (Nat.mul_lt_mul_right (spacing_pos _ _)).mpr
  have := Nat.mod_lt i f.nt
  split <;> omega

theorem fits_of_multiple {i : Nat} (div : (spacing f.n i : Int) ∣ x)
    (small : x.natAbs < 2 * f.n * spacing f.n i)
    (le : x.natAbs ≤ value f.n (f.inf - 1)) : Fits f x := by
  have hd := Int.natAbs_dvd_natAbs.mpr div
  rw [Int.natAbs_natCast] at hd
  obtain ⟨m,hm⟩ := hd
  rw [Nat.mul_comm] at hm
  rw [hm] at small le
  obtain ⟨k,hk,hv⟩ := exists_code_of_mant f
    ((Nat.mul_lt_mul_right (spacing_pos _ _)).mp small) le
  exact ⟨k,hk,hv.trans hm.symm⟩

/-- A rounded result no larger than either operand must be exact.
The error is simultaneously an integer multiple of its spacing and
at most half that spacing. -/
theorem RN.cancel (h : RN f (a+b) s) (ha : Fits f a) (hb : Fits f b)
    (sa : s.natAbs ≤ a.natAbs) (sb : s.natAbs ≤ b.natAbs) : s = a+b := by
  have dv := Int.dvd_sub
    (Int.dvd_add (ha.multiple (Nat.le_trans (Nat.le_of_eq h.mag) sa)) (hb.multiple (Nat.le_trans (Nat.le_of_eq h.mag) sb)))
    (h.fits.multiple (Nat.le_of_eq h.mag))
  have e := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_natCast] at e
  by_cases hz : 0 < (a+b-s).natAbs
  · have := Nat.le_of_dvd hz e
    have := h.error
    omega
  · omega

private theorem smaller (ha : Fits f a) (hb : Fits f b) (h : RN f (a+b) s)
    (ba : b.natAbs ≤ a.natAbs) : Fits f (a+b-s) := by
  by_cases sb : s.natAbs ≤ b.natAbs
  · rw [h.cancel ha hb (Nat.le_trans sb ba) sb, Int.sub_self]
    exact Fits.zero f
  obtain ⟨i,_,eq⟩ := id hb
  have dv := Int.dvd_sub
    (Int.dvd_add (ha.multiple (i := i) (by omega)) (hb.multiple (Nat.le_of_eq eq)))
    (h.fits.multiple (i := i) (by omega))
  have err := h.best ha
  have small := magnitude_lt f i
  have upper := ha.bound
  exact fits_of_multiple dv (by omega) (by omega)

/-- The exact rounding error of a finite binary sum is representable. -/
theorem RN.residual (h : RN f (a+b) s) (ha : Fits f a) (hb : Fits f b) :
    Fits f (a+b-s) := by
  rcases Nat.le_total b.natAbs a.natAbs with le|le
  · exact smaller ha hb h le
  · rw [Int.add_comm] at h ⊢
    exact smaller hb ha h le

end AsIf.EFT
