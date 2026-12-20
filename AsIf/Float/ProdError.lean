import AsIf.Float.FastTwoSum

/-!
Work in squared units of the least positive subnormal. For finite
binary inputs with finite rounded product, the first rounding error
is either representable after rescaling, or small enough for the FMA
to round on the unit grid. This includes subnormal operands.
-/

namespace AsIf.EFT.Product
open Grid

abbrev scale (f : Format) := 2^f.q

theorem positive (f : Format) : 0 < scale f := Nat.pow_pos (by decide)

variable {f : Format} {a b x p r : Int} {i k : Nat}

/-- A finite nearest-even rounding from the product grid to the value grid. -/
structure Rounded (f : Format) (x p : Int) : Prop where
  fin : round f (scale f) x.natAbs < f.inf
  mag : value f.n (round f (scale f) x.natAbs) = p.natAbs
  pos : 0 ≤ x → 0 ≤ p
  neg : x ≤ 0 → p ≤ 0

theorem Rounded.fits (h : Rounded f x p) : Fits f p := ⟨_,h.fin,h.mag⟩

theorem Rounded.gap (h : Rounded f x p) :
    distance (scale f * value f.n (round f (scale f) x.natAbs)) x.natAbs =
      (x - (scale f : Int)*p).natAbs := by
  have pos : 0 ≤ x → 0 ≤ (scale f : Int)*p :=
    fun hx => Int.mul_nonneg (Int.natCast_nonneg _) (h.pos hx)
  have neg : x ≤ 0 → (scale f : Int)*p ≤ 0 :=
    fun hx => Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h.neg hx)
  rw [h.mag,distance]
  have prod : ((scale f : Int)*p).natAbs = scale f*p.natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
  omega

theorem Rounded.bound (h : Rounded f x p) :
    2 * (x - (scale f : Int)*p).natAbs ≤ scale f * spacing f.n (round f (scale f) x.natAbs) := by
  have e := round_error f (positive f) _ h.fin
  rw [h.gap] at e
  exact e

private theorem factors (ha : Fits f a) (hb : Fits f b) :
    ∃ k : Nat, 2^k ∣ (a*b).natAbs ∧
      (a*b).natAbs ≤ (2*f.n-1)*(2*f.n-1)*2^k := by
  obtain ⟨j,_,ej⟩ := ha
  obtain ⟨l,_,el⟩ := hb
  refine ⟨(j/f.n-1)+(l/f.n-1),?_⟩
  rw [Int.natAbs_mul,← ej,← el,value,value,spacing,spacing,
    Nat.mul_mul_mul_comm,← Nat.pow_add]
  exact ⟨Nat.dvd_mul_left _ _,Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.le_sub_one_of_lt (mant_small f j)) (Nat.le_sub_one_of_lt (mant_small f l)))⟩

private theorem keep_factor (hm : value f.n i = p.natAbs)
    (eq : r = x - (scale f : Int)*p) (small : 2*r.natAbs ≤ scale f * spacing f.n i)
    (div : 2^k ∣ x.natAbs) : 2^k ∣ r.natAbs := by
  let j := f.q + (i/f.n-1)
  have power : scale f * spacing f.n i = 2^j := (Nat.pow_add _ _ _).symm
  have grid : 2^j ∣ ((scale f : Int)*p).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,← hm,← power,value,
      Nat.mul_left_comm (scale f) _ (spacing f.n i)]
    exact Nat.dvd_mul_left _ _
  have both {n : Nat} (h : n ∣ x.natAbs) (g : n ∣ ((scale f : Int)*p).natAbs) :
      n ∣ r.natAbs := by
    rw [eq,← Int.natAbs_natCast n,Int.natAbs_dvd_natAbs]
    exact Int.dvd_sub (Int.natAbs_dvd_natAbs.mp (by simpa using h))
      (Int.natAbs_dvd_natAbs.mp (by simpa using g))
  rcases Nat.le_total k j with le|le
  · exact both div (Nat.dvd_trans (Nat.pow_dvd_pow 2 le) grid)
  · have hd := both (Nat.dvd_trans (Nat.pow_dvd_pow 2 le) div) grid
    rw [power] at small
    rcases Nat.eq_zero_or_pos r.natAbs with zero|pos
    · rw [zero]; exact Nat.dvd_zero _
    · have := Nat.le_of_dvd pos hd
      omega

/-- If the rounded product is normal, the error has at most one
significand of bits above the product's own spacing. -/
private theorem short (hm : value f.n i = p.natAbs) (normal : i/f.n ≠ 0)
    (eq : r = x - (scale f : Int)*p) (small : 2*r.natAbs ≤ scale f * spacing f.n i)
    (cap : x.natAbs ≤ (2*f.n-1)*(2*f.n-1)*2^k) :
    r.natAbs < 2*f.n*2^k ∧ r.natAbs ≤ scale f * p.natAbs := by
  have hn := f.nt
  have lower : f.n * (2*r.natAbs) ≤ scale f * p.natAbs := by
    apply Nat.le_trans (Nat.mul_le_mul_left f.n small)
    rw [Nat.mul_left_comm,← hm,value,ite_eq_right normal]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have upper : scale f * p.natAbs ≤ x.natAbs + r.natAbs := by
    have h := Int.natAbs_sub_le x r
    rw [show x-r = (scale f : Int)*p by omega, Int.natAbs_mul,Int.natAbs_natCast] at h
    exact h
  rw [← Nat.mul_assoc,Nat.mul_comm f.n 2] at lower
  have le := Nat.mul_le_mul_right r.natAbs (show 1 ≤ 2*f.n by omega)
  have t : (2*f.n-1)*r.natAbs ≤ (2*f.n-1)*((2*f.n-1)*2^k) := by
    rw [Nat.mul_sub_right_distrib,Nat.one_mul,← Nat.mul_assoc]
    omega
  refine ⟨Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_left t (by omega)) ?_, by omega⟩
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

/-- Dichotomy for the exact product error, including the lowest binade. -/
theorem residual (ha : Fits f a) (hb : Fits f b) (hp : Rounded f (a*b) p) :
    let err := a*b - (scale f : Int)*p
    (∃ z, Fits f z ∧ err = (scale f : Int)*z) ∨ err.natAbs ≤ scale f * min f.n f.last := by
  let err := a*b - (scale f : Int)*p
  let j := round f (scale f) (a*b).natAbs
  have h : 2*err.natAbs ≤ scale f * spacing f.n j := hp.bound
  have hn := f.nt
  have last := f.last_pos
  have le := Nat.mul_le_mul_left (scale f) (show 1 ≤ min f.n f.last by omega)
  by_cases edge : j/f.n = 0
  · right
    rw [spacing,edge] at h
    simp only [Nat.zero_sub,Nat.pow_zero,Nat.mul_one] at h le
    change err.natAbs ≤ _
    omega
  obtain ⟨k,dvd,cap⟩ := factors ha hb
  obtain ⟨bits,lim⟩ := short hp.mag edge (r := err) rfl h cap
  rcases Nat.lt_or_ge k f.q with lt|ge
  · right
    change err.natAbs ≤ _
    have first : f.n ≤ j := Nat.le_of_not_gt fun hlt => edge (Nat.div_eq_of_lt hlt)
    have ltj : j < f.inf := hp.fin
    rw [Nat.min_eq_left (show f.n ≤ f.last by unfold Format.last; omega)]
    have pow : 2*2^k ≤ scale f := by
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by decide) lt
    rw [Nat.mul_comm 2 f.n,Nat.mul_assoc,Nat.mul_comm f.n] at bits
    exact Nat.le_trans (Nat.le_of_lt bits) (Nat.mul_le_mul_right _ pow)
  left
  obtain ⟨m,em⟩ := keep_factor hp.mag (r := err) rfl h dvd
  rw [Nat.mul_comm] at em
  have hm := (Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0 < 2))).mp
    (show m*2^k < 2*f.n*2^k by rwa [← em])
  have factor : err.natAbs = scale f * (m * 2^(k-f.q)) := by
    rw [em,Nat.mul_left_comm,scale,← Nat.pow_add,Nat.add_sub_of_le ge]
  have bound := Nat.le_trans lim (Nat.mul_le_mul_left _ hp.fits.bound)
  rw [factor] at bound
  obtain ⟨i,hi,hv⟩ := exists_code_of_mant f hm (Nat.le_of_mul_le_mul_left bound (positive f))
  have hd : (scale f : Int) ∣ err := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact ⟨_,factor⟩
  obtain ⟨z,hz⟩ := hd
  refine ⟨z,⟨i,hi,?_⟩,hz⟩
  rw [hz,Int.natAbs_mul,Int.natAbs_natCast] at factor
  exact hv.trans (Nat.eq_of_mul_eq_mul_left (positive f) factor.symm)

end AsIf.EFT.Product
