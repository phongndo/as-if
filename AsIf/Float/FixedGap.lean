import AsIf.Float.FastTwoSum

/-!
Fix an exact difference d in subnormal units and vary the larger
magnitude a. There is a precise cutoff for representability of a-d
as long as it is no larger in magnitude. At the first spacing that
does not divide d, both operands cannot still be on the grid. Below
that boundary the condition is also sufficient, even for subnormals.
-/
namespace AsIf.FixedGap
open Grid EFT

variable {f : Format} {d a : Int} {j : Nat}

private theorem earlier {i : Nat} (hi : i ≤ j) (factor : (spacing f.n j : Int) ∣ d) :
    (spacing f.n i : Int) ∣ d := by
  apply Int.dvd_trans _ factor
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast,Int.natAbs_natCast]
  exact Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right (Nat.div_le_div_right hi) 1)

theorem difference_iff (ha : Fits f a) (h : (a-d).natAbs ≤ a.natAbs)
    (hj : 0 < j) (last : (spacing f.n (j-1) : Int) ∣ d)
    (bad : ¬ (spacing f.n j : Int) ∣ d) :
    Fits f (a-d) ↔ (a-d).natAbs < value f.n j := by
  constructor
  · intro hb
    apply Nat.lt_of_not_ge
    intro big
    apply bad
    have divided := Int.dvd_sub (ha.multiple (Nat.le_trans big h)) (hb.multiple big)
    rwa [show a-(a-d) = d by omega] at divided
  · intro small
    have finite := Nat.le_trans h ha.bound
    by_cases lo : value f.n (j-1) ≤ a.natAbs
    · apply fits_of_multiple (Int.dvd_sub (ha.multiple lo) last) _ finite
      have endp := step f.nt (j-1)
      rw [Nat.sub_add_cancel hj] at endp
      rw [endp] at small
      exact Nat.lt_of_lt_of_le small (room f (j-1))
    · obtain ⟨i,fin,mag⟩ := ha
      have hi : i ≤ j-1 := by
        apply Nat.le_of_not_gt
        intro gt
        have := increasing f.nt gt
        omega
      have ha : Fits f a := ⟨i,fin,mag⟩
      have div := earlier hi last
      apply fits_of_multiple (Int.dvd_sub (ha.multiple (Nat.le_of_eq mag)) div) _ finite
      rw [← mag] at h
      exact Nat.lt_of_le_of_lt h (magnitude_lt f i)

/-- For a positive gap below the cutoff the admissible nonnegative
dominant values form a contiguous interval of codes. -/
theorem interval (ha : Fits f a) (pos : 0 ≤ a) (hd : 0 < d)
    (bound : d < (value f.n j : Int)) (hj : 0 < j)
    (last : (spacing f.n (j-1) : Int) ∣ d) (bad : ¬ (spacing f.n j : Int) ∣ d) :
    (Fits f (a-d) ∧ (a-d).natAbs ≤ a.natAbs) ↔
      d ≤ 2*a ∧ a < d + (value f.n j : Int) := by
  constructor
  · rintro ⟨hb,h⟩
    have := (difference_iff ha h hj last bad).mp hb
    omega
  · intro h
    have le : (a-d).natAbs ≤ a.natAbs := by omega
    exact ⟨(difference_iff ha le hj last bad).mpr (by omega),le⟩

/-- Every ordered pair at positive gap can be obtained from a
nonnegative dominant operand, possibly by reflecting both signs
and exchanging their roles. Equality of magnitudes is the only tie. -/
theorem orient {x y : Int} (hx : Fits f x) (hy : Fits f y) (hd : 0 < d) (diff : x-y=d) :
    ∃ i < f.inf, let z := (value f.n i : Int)
                 Fits f (z-d) ∧ (z-d).natAbs ≤ z.natAbs ∧
                 ((x=z ∧ y=z-d) ∨ (x=d-z ∧ y= -z)) := by
  by_cases h : 0 ≤ x+y
  · obtain ⟨i,fin,mag⟩ := hx
    refine ⟨i,fin,?_⟩
    dsimp only
    rw [show (value f.n i : Int) = x by omega,show x-d = y by omega]
    exact ⟨hy, by omega, Or.inl ⟨rfl,rfl⟩⟩
  · have neg := hy.neg
    obtain ⟨i,fin,mag⟩ := neg
    refine ⟨i,fin,?_⟩
    dsimp only
    rw [show (value f.n i : Int) = -y by omega,show -y-d = -x by omega]
    exact ⟨hx.neg, by omega, Or.inr ⟨by omega,by omega⟩⟩

end AsIf.FixedGap
