import AsIf.Float.TwoProd

/-!
Even at the two endpoints of a least-subnormal tie, the sum of the
stored product and FMA residual picks the even lattice point.
-/

namespace AsIf.EFT.Product
open Grid
variable {f : Format} {x a b p e : Int}

private theorem odd_grid {i : Nat} (odd : value f.n i % 2 = 1) :
    spacing f.n i = 1 ∧ value f.n i = i := by
  have h : i/f.n ≤ 1 := by
    apply Classical.byContradiction
    intro h
    have dv : 2 ∣ spacing f.n i :=
      Nat.pow_dvd_pow 2 (show 1 ≤ i/f.n-1 by omega)
    have := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans dv (show spacing f.n i ∣ value f.n i from Nat.dvd_mul_left _ _))
    omega
  have sp : spacing f.n i = 1 := by rw [spacing,Nat.sub_eq_zero_of_le h,Nat.pow_zero]
  refine ⟨sp,?_⟩
  rw [value,sp,Nat.mul_one]
  have dec := Nat.div_add_mod i f.n
  rcases Nat.eq_zero_or_pos (i/f.n) with e|pos
  · simpa [e] using dec
  · have e := Nat.le_antisymm h pos
    simpa [e] using dec

theorem Rounded.even (h : Rounded f x p)
    (tie : 2*(x - (scale f : Int)*p).natAbs = scale f) : p%2 = 0 := by
  apply Classical.byContradiction
  intro odd
  let k := round f (scale f) x.natAbs
  have o : value f.n k % 2 = 1 := by change value f.n (round f (scale f) _) % 2 = 1; rw [h.mag]; omega
  obtain ⟨sp,v⟩ := odd_grid o
  have cut := (round_correct f (positive f) x.natAbs).2
  have hi : ¬Above (scale f * value f.n k) (scale f * value f.n (k+1)) k x.natAbs :=
    (not_congr (cut k h.fin)).mp (Nat.lt_irrefl k)
  have fin : k < f.inf := h.fin
  have lo := (cut (k-1) (by omega)).mp (show k-1 < k by omega)
  have prev : spacing f.n (k-1) = 1 := by
    have := spacing_mono (n := f.n) (Nat.sub_le k 1)
    have := spacing_pos f.n (k-1)
    omega
  have adj := step f.nt (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega),prev] at adj
  rw [← h.gap] at tie
  change 2*distance (scale f * value f.n k) x.natAbs = scale f at tie
  unfold distance at tie
  unfold Above at hi lo
  rw [step f.nt,sp,Nat.mul_add,Nat.mul_one] at hi
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at lo
  have reduce := congrArg (scale f * ·) adj
  rw [Nat.mul_add,Nat.mul_one] at reduce
  omega

private theorem half_zero (h : Rounded f x p) (small : 2*x.natAbs ≤ scale f) : p = 0 := by
  have z : value f.n 0 = 0 := by simp [value]
  have u : value f.n 1 = 1 := by
    have := f.precision
    simp [value,spacing,Nat.div_eq_of_lt (show 1 < f.n by omega),
      Nat.mod_eq_of_lt (show 1 < f.n by omega)]
  have eq : round f (scale f) x.natAbs = 0 := by
    apply Nat.eq_zero_of_not_pos
    rw [(round_correct f (positive f) _).2 0 f.pos,Above,z,u,Nat.mul_zero,Nat.mul_one]
    omega
  have hm := h.mag
  rw [eq,z] at hm
  omega

theorem even (hp : Rounded f (a*b) p)
    (he : Rounded f (a*b - (scale f : Int)*p) e)
    (tie : 2*(a*b - (scale f : Int)*(p+e)).natAbs = scale f) :
    (p+e)%2 = 0 := by
  by_cases low : e = 0
  · rw [low,Int.add_zero] at tie ⊢
    exact hp.even tie
  have high : p%2 = 0 := by
    apply Classical.byContradiction
    intro odd
    have hm := hp.mag
    have h := hp.bound
    rw [(odd_grid (by rw [hm]; omega : value f.n (round f (scale f) (a*b).natAbs) % 2 = 1)).1,
      Nat.mul_one] at h
    exact low (half_zero he h)
  rw [Int.mul_add,← Int.sub_sub] at tie
  have := he.even tie
  omega

end AsIf.EFT.Product
