import AsIf.Float.ProdError

/-!
TwoProductFMA. A finite high product suffices to bound the error of
the expansion by half the least subnormal. Every finite expansion at
this scale lies on the same integer lattice, so no expansion of any
length gives a strictly closer value.
-/

namespace AsIf.EFT.Product
open Grid

variable {f : Format} {a b p e r x : Int}

private theorem uniform (f : Format) {i : Nat} (le : i ≤ f.n) :
    value f.n i = i ∧ spacing f.n i = 1 := by
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · simp [value,spacing,eq,Nat.div_self f.nt]
  · simp [value,spacing,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

/-- The residual is in range. If the exact residual is not
representable, it rounds with spacing one in value units. -/
theorem residual_round (ha : Fits f a) (hb : Fits f b) (hp : Rounded f (a*b) p) :
    let err := a*b - (scale f : Int)*p
    let j := round f (scale f) err.natAbs
    j < f.inf ∧ (scale f * value f.n j = err.natAbs ∨ spacing f.n j = 1) := by
  let err := a*b - (scale f : Int)*p
  let d := scale f
  change round f d err.natAbs < f.inf ∧ _
  rcases residual ha hb hp with ⟨z,⟨i,hi,hv⟩,eq⟩|small
  · have mag : err.natAbs = d * value f.n i := by
      change err = (d : Int) * z at eq
      rw [eq,Int.natAbs_mul,Int.natAbs_natCast,hv]
    have ix : round f d err.natAbs = i := by
      rw [mag, round_exact f (positive f) (Nat.le_of_lt hi)]
    refine ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq ix) hi, Or.inl ?_⟩
    change d * value f.n (round f d err.natAbs) = _
    rw [ix]; exact mag.symm
  · let m := min f.n f.last
    have mn : m ≤ f.n := Nat.min_le_left _ _
    have mf : m < f.inf := Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
      (Nat.sub_lt f.pos (by decide))
    have lim : round f d err.natAbs ≤ m := by
      have h := round_mono f (a := err.natAbs) (b := d * value f.n m)
        (positive f) (positive f) (Nat.mul_le_mul_left d (by rw [(uniform f mn).1]; exact small))
      rw [round_exact f (positive f) (Nat.le_of_lt mf)] at h
      exact h
    exact ⟨Nat.lt_of_le_of_lt lim mf,Or.inr (uniform f (Nat.le_trans lim mn)).2⟩

/-- x counts squared units and z counts units of the least subnormal. -/
def Closest (f : Format) (x z : Int) :=
  2*(x - (scale f : Int)*z).natAbs ≤ scale f

theorem twoProd (ha : Fits f a) (hb : Fits f b) (hp : Rounded f (a*b) p)
    (he : Rounded f (a*b - (scale f : Int)*p) e) :
    Closest f (a*b) (p+e) := by
  let r := a*b - (scale f : Int)*p
  unfold Closest
  rw [Int.mul_add,← Int.sub_sub]
  rcases (residual_round ha hb hp).2 with mag|unit
  · rw [he.mag] at mag
    have h := he.gap
    rw [he.mag,mag] at h
    unfold distance at h
    omega
  · have h := he.bound
    rw [unit,Nat.mul_one] at h
    exact h

/-- A sharper comparator than any particular error algorithm. Even
an unrestricted integer multiple of the unit cannot improve on z. -/
theorem Closest.optimal (h : Closest f x p) (z : Int) :
    (x - (scale f : Int)*p).natAbs ≤ (x - (scale f : Int)*z).natAbs := by
  by_cases eq : p = z
  · rw [eq]; exact Nat.le_refl _
  have pos : 1 ≤ (z-p).natAbs := by omega
  have gap := Nat.mul_le_mul_left (scale f) pos
  rw [Nat.mul_one,← Int.natAbs_natCast (scale f),← Int.natAbs_mul,
    Int.mul_sub,show (scale f : Int)*z - (scale f : Int)*p =
      (x - (scale f : Int)*p) - (x - (scale f : Int)*z) by omega] at gap
  have tri := Int.natAbs_sub_le (x - (scale f : Int)*p) (x - (scale f : Int)*z)
  unfold Closest at h
  omega

theorem Closest.exact_iff (h : Closest f x p) :
    x = (scale f : Int)*p ↔ (scale f : Int) ∣ x := by
  constructor
  · exact fun eq => ⟨p,eq⟩
  · rintro ⟨z,hz⟩
    have := h.optimal z
    omega

end AsIf.EFT.Product
