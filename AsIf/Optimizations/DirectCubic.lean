import AsIf.Optimizations.Round24
import AsIf.Optimizations.MidpointTables
import AsIf.Optimizations.DirectGrid

/-!
The reduced 12-bit-seed reciprocal square root, with every multiplication
and fused multiply-add rounded to 24 significant bits, nearest with ties
to even. Inputs X, G, first iterate Y and result Z are in units of 2⁻²⁵.
The bias C is in units of 2⁻⁷¹. Exponents in the arithmetic model are
unbounded. It has one zero and no exceptional values or flags.

Each definition uses an exact signed integer numerator at the scale of
the indicated operation. In particular the low product is itself rounded.
The two integer divisions that restore the common scale are proved exact.
-/

namespace AsIf.DirectCubic

open Round24 (rn)
open RootError (U)

/-- Rounded high product, in units of 2⁻⁵⁰. -/
def product (X G : Int) := rn (X*G)

/-- First residual using the high product, in units of 2⁻⁷⁵. -/
def residual (X G : Int) := rn (2^75 - product X G * G)

/-- Rounded 1/2 + 3/8·r₀ and g·r₀, in units of 2⁻⁷⁸ and 2⁻¹⁰⁰. -/
def poly (X G : Int) := rn (2^77 + 3 * residual X G)
def scaled (X G : Int) := rn (G * residual X G)

/-- Exact input to the first update rounding, in units of 2⁻¹⁷⁸. -/
def firstArg (X G : Int) := G*2^153 + scaled X G * poly X G
def first (X G : Int) := rn (firstArg X G) / 2^153

/-- The fused low product in units of 2⁻⁵⁰. -/
def low (X Y : Int) := rn (X*Y - product X Y)

/-- Compensated residual, then the biased correction, in units of
2⁻⁷⁵ and 2⁻⁷⁶ respectively. -/
def correction (X Y : Int) := rn (residual X Y - low X Y * Y)
def biased (X Y C : Int) := rn (correction X Y + C*2^5)

/-- Exact input to the final update rounding, in units of 2⁻¹⁰¹. -/
def lastArg (X Y C : Int) := Y*(2^76 + biased X Y C)
def finish (X Y C : Int) := rn (lastArg X Y C) / 2^76
def run (X G C : Int) := finish X (first X G) C

/-- The first and last binary32 coefficients strictly inside
[2⁻⁴⁸, 3/2·2⁻⁴⁸], in units of 2⁻⁷¹. -/
def cmin : Int := 2^23+1
def cmax : Int := 3*2^22-1

/-- The coefficient 0x1.4p-48 used by asif_direct_seed12. -/
def c12 : Int := 5*2^21

theorem c12_spec :
    cmin ≤ c12 ∧ c12 ≤ cmax ∧ (c12 : Rat)/2^71 = 5/2^50 := by decide +kernel

theorem finish_mono {X Y C D : Int} (hy : 0 ≤ Y) (h : C ≤ D) :
    rn (lastArg X Y C) ≤ rn (lastArg X Y D) := by
  have u : biased X Y C ≤ biased X Y D := Round24.mono (by omega)
  exact Round24.mono (Int.mul_le_mul_of_nonneg_left (by omega) hy)

/-- Each retained pair gives j and t = 2A. Compare t·(2j+1)² to 2⁷⁴,
then test both adjacent iterates at both inner interval endpoints. -/
private def check (p : Nat × Nat) : Bool :=
  let (j,t) := p
  let X : Int := ↑(2*t)
  let side := t*(2*j+1)*(2*j+1)
  let Z : Int := if side < 2^74 then ↑(2*(j+1)) else ↑(2*j)
  let good (Y : Int) :=
    rn (lastArg X Y cmin) = Z*2^76 ∧ rn (lastArg X Y cmax) = Z*2^76
  decide (side ≠ 2^74 ∧ good ↑(2*j) ∧ good ↑(2*(j+1)))

private theorem checked : MidpointReplay.hits300.all check = true := by decide +kernel

/-! ### Change of dyadic units and local rounding errors -/

private def val (n : Int) (k : Nat) := (n : Rat)/2^k

private theorem relative (v : Int) (k : Nat) :
    RootError.relative (val v k) (val (rn v) k) :=
  Round24.relative v (Rat.pow_pos (by decide))

private theorem product_spec (X G : Int) :
    RootError.relative (val X 25 * val G 25) (val (product X G) 50) := by
  rw [show val X 25 * val G 25 = val (X*G) 50 by
    unfold val
    rw [Rat.intCast_mul]
    grind]
  exact relative _ _

private theorem residual_spec (X G : Int) :
    RootError.relative (1-val (product X G) 50 * val G 25) (val (residual X G) 75) := by
  rw [show 1-val (product X G) 50 * val G 25 = val (2^75 - product X G * G) 75 by
    simp only [val, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    grind]
  exact relative _ _

private theorem poly_spec (X G : Int) :
    RootError.relative (1/2+3/8 * val (residual X G) 75) (val (poly X G) 78) := by
  rw [show 1/2+3/8 * val (residual X G) 75 = val (2^77 + 3 * residual X G) 78 by
    simp only [val, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    grind]
  exact relative _ _

private theorem scaled_spec (X G : Int) :
    RootError.relative (val G 25 * val (residual X G) 75) (val (scaled X G) 100) := by
  rw [show val G 25 * val (residual X G) 75 = val (G * residual X G) 100 by
    unfold val
    rw [Rat.intCast_mul]
    grind]
  exact relative _ _

private theorem firstArg_spec (X G : Int) :
    val (firstArg X G) 178 = val G 25 + val (scaled X G) 100 * val (poly X G) 78 := by
  simp only [val, firstArg, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
  grind

private theorem correction_spec {X Y : Int} (hx : rn X = X) (hy : rn Y = Y) :
    RootError.relative
      (val (residual X Y) 75 - (val X 25 * val Y 25 - val (product X Y) 50) * val Y 25)
      (val (correction X Y) 75) := by
  have e : low X Y = X*Y - product X Y := Round24.low_product_of_exact hx hy
  rw [show val (residual X Y) 75 - (val X 25 * val Y 25 - val (product X Y) 50) * val Y 25 =
      val (residual X Y - low X Y * Y) 75 by
    simp only [e, val, Rat.intCast_sub, Rat.intCast_mul]
    grind]
  exact relative _ _

private theorem biased_spec (X Y C : Int) :
    RootError.relative (1/2 * val (correction X Y) 75 + val C 71) (val (biased X Y C) 76) := by
  rw [show 1/2 * val (correction X Y) 75 + val C 71 =
      val (correction X Y + C * 2^5) 76 by
    simp only [val, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    grind]
  exact relative _ _

private theorem lastArg_spec (X Y C : Int) :
    val (lastArg X Y C) 101 = val Y 25 + val Y 25 * val (biased X Y C) 76 := by
  simp only [val, lastArg, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
  grind

/-- If the rounded result is at least 2²³ units of 2ᵏ, all k low bits
are zero. Removing them leaves a 24-significant-bit value. -/
private theorem rescale (v : Int) (k : Nat) (h : ↑(2^23 * 2^k : Nat) ≤ rn v) :
    rn v / 2^k * 2^k = rn v ∧ rn (rn v / 2^k) = rn v / 2^k := by
  obtain ⟨a, s, lim, eq⟩ := Round24.repr v
  have rep : (rn v).natAbs = a.natAbs * 2^s := by
    rw [eq, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have le : k ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have bad := Nat.mul_lt_mul_of_pos_right lim (Nat.pow_pos (by decide : 0 < 2) (n := s))
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+1 ≤ k from lt)
    rw [Nat.pow_succ] at pow
    omega
  have dvd : 2^k ∣ rn v := by
    refine ⟨a*2^(s-k), ?_⟩
    rw [eq, Int.mul_comm (2^k), Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel le]
  have back := Int.ediv_mul_cancel dvd
  refine ⟨back, ?_⟩
  have pos : (0 : Int) < 2^k := Int.pow_pos (by decide)
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt pos)
  rw [← Round24.scale, back, Round24.idempotent]

private theorem first_spec {X G : Int} (hx : val X 25 < 4) (hg : 0 < val G 25)
    (hlo : (1-6144*U)^2 ≤ val X 25 * val G 25 * val G 25)
    (hhi : val X 25 * val G 25 * val G 25 ≤ (1+6144*U)^2) :
    first X G * 2^153 = rn (firstArg X G) ∧ rn (first X G) = first X G ∧
    RootError.relative (val G 25 + val (scaled X G) 100 * val (poly X G) 78)
      (val (first X G) 25) ∧
    RootError.nearestReduced (val G 25 + val (scaled X G) 100 * val (poly X G) 78)
      (val (first X G) 25) := by
  have err := relative (firstArg X G) 178
  rw [firstArg_spec] at err
  have h := RootError.cubic_state hlo hhi (product_spec X G) (residual_spec X G)
    (poly_spec X G) (scaled_spec X G) err
  let y := val (rn (firstArg X G)) 178
  have hy : 0 < y := h.1 hg
  have lower : 1/4 ≤ y := by
    apply Classical.byContradiction
    intro bad
    have mul := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hx) (Rat.le_of_lt hy)
    have mul' := Rat.mul_le_mul_of_nonneg_right (show val X 25 * y ≤ 1 by grind)
      (Rat.le_of_lt hy)
    have b : -(4*U) < val X 25 * y * y - 1 := h.2.1
    unfold U at b
    grind
  have large : ↑(2^23 * 2^153 : Nat) ≤ rn (firstArg X G) := by
    rw [← Rat.intCast_le_intCast]
    simp only [Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
    unfold y val at lower
    grind
  obtain ⟨back, exactY⟩ := rescale _ _ large
  have lift : val (first X G) 25 = val (rn (firstArg X G)) 178 := by
    have eq := congrArg (fun z : Int => (z : Rat))
      (show first X G * 2^153 = rn (firstArg X G) from back)
    simp only [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat] at eq
    unfold val
    grind
  refine ⟨back, exactY, lift.symm ▸ err, ?_⟩
  rw [lift, ← firstArg_spec]
  exact Round24.nearestReduced (firstArg X G) 154

/-- The outward midpoints at 1/2 and 1 have spacings U/2 and 2U.
The prefinal bound puts the result strictly between them. -/
private theorem rounded_grid {x : Rat} {v : Int} (hx : 1 ≤ x) (hx' : x < 4)
    (hp : 0 < val v 101)
    (he : -(32*U^2) < x * val v 101 * val v 101 - 1 ∧
      x * val v 101 * val v 101 - 1 < 32*U^2) :
    ∃ k : Nat, 2^23 ≤ k ∧ k ≤ 2^24 ∧ rn v = ↑(2*k) * 2^76 := by
  have lo : 1/2-U/4 < val v 101 := by
    apply Classical.byContradiction
    intro bad
    have sep : val v 101 ≤ 1/2-U/4 ∧ x*(1/2-U/4)*(1/2-U/4) ≤ 1 := by
      unfold U at *
      grind
    have h := RootError.separating_midpoint (by grind) (Rat.le_of_lt hp)
      (by decide +kernel : 0 ≤ 1/2-U/4) he (.inl sep)
    unfold U at h
    grind
  have hi : val v 101 < 1+U := by
    apply Classical.byContradiction
    intro bad
    have sep : 1+U ≤ val v 101 ∧ 1 ≤ x*(1+U)*(1+U) := by
      unfold U at *
      grind
    have h := RootError.separating_midpoint (by grind) (Rat.le_of_lt hp)
      (by decide +kernel : 0 ≤ 1+U) he (.inr sep)
    unfold U at h
    grind
  have a : 2^100 - 2^75 ≤ v := by
    rw [← Rat.intCast_le_intCast]
    simp only [Rat.intCast_sub, Rat.intCast_pow, Rat.intCast_ofNat]
    unfold U val at lo
    grind
  have b : v ≤ 2^101 + 2^77 := by
    rw [← Rat.intCast_le_intCast]
    simp only [Rat.intCast_add, Rat.intCast_pow, Rat.intCast_ofNat]
    unfold U val at hi
    grind
  have l := Round24.mono a
  have u := Round24.mono b
  rw [show rn (2^100 - 2^75) = 2^100 by decide +kernel] at l
  rw [show rn (2^101 + 2^77) = 2^101 by decide +kernel] at u
  have lower : 1/2-U/2 < (rn v : Rat)/2^101 := by
    have z := Rat.intCast_le_intCast.mpr l
    simp only [Rat.intCast_pow, Rat.intCast_ofNat] at z
    unfold U
    grind
  obtain ⟨k, hk⟩ := (Round24.nearestReduced v 77).1 lower
  have eq : rn v = ↑(2*k) * 2^76 := by
    rw [← Rat.intCast_inj]
    simp only [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_natCast, Rat.natCast_mul,
      Rat.natCast_ofNat, Rat.intCast_ofNat]
    change (rn v : Rat)/2^101 = (k : Rat)*U at hk
    unfold U at hk
    grind
  exact ⟨k, by omega, by omega, eq⟩

/-! ### The checked close cases -/

private theorem at_hit {A j : Nat} {Y C : Int}
    (hit : (j, 2*A) ∈ MidpointReplay.hits300)
    (adj : Y = ↑(2*j) ∨ Y = ↑(2*(j+1))) (lc : cmin ≤ C) (hc : C ≤ cmax) :
    let v := A*(2*j+1)*(2*j+1)
    v ≠ 2^73 ∧ rn (lastArg ↑(4*A) Y C) =
      (if v < 2^73 then ↑(2*(j+1)) else ↑(2*j)) * 2^76 := by
  have ok := List.all_eq_true.mp checked _ hit
  simp only [check, decide_eq_true_eq, Nat.mul_assoc] at ok
  rw [show 2 * (2*A) = 4*A by omega] at ok
  let v := A*(2*j+1)*(2*j+1)
  have cmp : 2 * (A * ((2*j+1)*(2*j+1))) < 2^74 ↔ v < 2^73 := by
    unfold v
    rw [Nat.mul_assoc]
    omega
  simp only [cmp] at ok
  refine ⟨?_, ?_⟩
  · have ne := ok.1
    rw [Nat.mul_assoc]
    omega
  · have hy : 0 ≤ Y := by omega
    have left := finish_mono (X := ↑(4*A)) hy lc
    have right := finish_mono (X := ↑(4*A)) hy hc
    rcases adj with rfl | rfl
    · rw [ok.2.1.1] at left
      rw [ok.2.1.2] at right
      exact Int.le_antisymm right left
    · rw [ok.2.2.1] at left
      rw [ok.2.2.2] at right
      exact Int.le_antisymm right left

private theorem input_exact {A : Nat} (h : DirectGrid.Valid A) :
    rn ↑(4*A) = ↑(4*A) := by
  obtain ⟨_, hi, even⟩ := h
  rcases Nat.lt_or_ge A (2^24) with lt | ge
  · rw [show 4*A = A*2^2 by omega]
    exact Round24.exact_point (Nat.le_of_lt lt) _
  · obtain ⟨k, eq⟩ := even ge
    rw [show 4*A = k*2^3 by omega]
    exact Round24.exact_point (by omega) _

private theorem side_rat (A j : Nat) :
    let m := ((2*j+1 : Nat) : Rat)/2^25
    A*(2*j+1)*(2*j+1) < 2^73 ↔ (A : Rat)/2^23*m*m < 1 := by
  rw [← Rat.natCast_lt_natCast]
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  grind

private theorem choose {j k : Nat} {v : Int} (hj : 2^23 ≤ j) (hj' : j < 2^24)
    (eq : rn v = ↑(2*k)*2^76) :
    let p := val v 101
    let m := ((2*j+1 : Nat) : Rat)/2^25
    (j < k ↔ m < p ∨ (m = p ∧ j%2 = 1)) := by
  refine Iff.trans ?_ (Round24.midpoint_rat v 77 hj hj')
  rw [eq, ← Rat.natCast_lt_natCast]
  simp only [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_natCast, Rat.natCast_mul,
    Rat.natCast_ofNat, Rat.intCast_ofNat, U]
  grind

private theorem adjacent_int {Y : Int} {j : Nat}
    (h : val Y 25 = (j : Rat)*U ∨ val Y 25 = ((j+1 : Nat) : Rat)*U) :
    Y = ↑(2*j) ∨ Y = ↑(2*(j+1)) := by
  rw [← Rat.intCast_inj, ← Rat.intCast_inj]
  simp only [val, U, Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_ofNat] at h ⊢
  grind

private theorem cut {A j k : Nat} {Y C : Int} (ha : DirectGrid.Valid A)
    (lc : cmin ≤ C) (hc : C ≤ cmax) (hj : 2^23 ≤ j) (hj' : j < 2^24)
    (eq : rn (lastArg ↑(4*A) Y C) = ↑(2*k)*2^76)
    (filter :
      let x := (A : Rat)/2^23
      let m := ((2*j+1 : Nat) : Rat)/2^25
      let p := val (lastArg ↑(4*A) Y C) 101
      ((p ≤ m ∧ x*m*m ≤ 1) ∨ (m ≤ p ∧ 1 ≤ x*m*m)) →
      (val Y 25 = (j : Rat)*U ∨ val Y 25 = ((j+1 : Nat) : Rat)*U) ∧
      let v := A*(2*j+1)*(2*j+1)
      (if v < 2^73 then 2^73-v else v-2^73) < 2*32*2^24) :
    j < k ↔ A*(2*j+1)*(2*j+1) < 2^73 := by
  let x := (A : Rat)/2^23
  let m := ((2*j+1 : Nat) : Rat)/2^25
  let p := val (lastArg ↑(4*A) Y C) 101
  by_cases sep : (p ≤ m ∧ x*m*m ≤ 1) ∨ (m ≤ p ∧ 1 ≤ x*m*m)
  · obtain ⟨adj, gap⟩ := filter sep
    have mem := (MidpointReplay.Covers.binary32 75 MidpointReplay.cover300 A j).mpr
      ⟨hj, hj', ha.1, ha.2.1, ha.2.2, Nat.lt_trans gap (by decide)⟩
    have res := (at_hit mem (adjacent_int adj) lc hc).2
    rw [eq] at res
    split at res <;> omega
  · have up := choose hj hj' eq
    have down := side_rat A j
    grind

/-! ### Composition -/

private theorem bias_bounds {C : Int} (lc : cmin ≤ C) (hc : C ≤ cmax) :
    U^2 ≤ val C 71 ∧ val C 71 ≤ 3/2*U^2 := by
  have l := Rat.intCast_le_intCast.mpr lc
  have h := Rat.intCast_le_intCast.mpr hc
  simp only [cmin, cmax, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul,
    Rat.intCast_pow, Rat.intCast_ofNat] at l h
  unfold val U
  grind

/-- Correct reduced rounding, both exact changes of units, and exactness
of the computed low product. No representability test is needed on G.
Any positive integer coordinate in the squared seed interval works. -/
theorem specification {A G : Nat} {C : Int}
    (ha : DirectGrid.Valid A) (seed : DirectGrid.Seed A G 6144)
    (lc : cmin ≤ C) (hc : C ≤ cmax) :
    let X : Int := ↑(4*A)
    let Y := first X G
    DirectGrid.Correct A (run X G C) ∧
    Y*2^153 = rn (firstArg X G) ∧
    low X Y = X*Y - product X Y ∧
    finish X Y C * 2^76 = rn (lastArg X Y C) := by
  intro X Y
  have hx : val X 25 = (A : Rat)/2^23 := by
    simp only [val, X, Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_ofNat]
    grind
  have range : 1 ≤ val X 25 ∧ val X 25 < 4 := by
    have lo := Rat.natCast_le_natCast.mpr ha.1
    have hi := Rat.natCast_lt_natCast.mpr ha.2.1
    simp only [Rat.natCast_pow, Rat.natCast_ofNat] at lo hi
    grind
  have hg : 0 < val (↑G) 25 := by
    have pos := Rat.natCast_pos.mpr (seed.pos (by decide))
    simp only [val, Rat.intCast_natCast]
    grind
  have bound := (DirectGrid.seed_iff A G 6144 (by decide)).mp seed
  simp only [Rat.natCast_ofNat, ← hx] at bound
  obtain ⟨back, ey, hy, near⟩ := first_spec range.2 hg bound.1 bound.2
  have ex : rn X = X := input_exact ha
  have b := bias_bounds lc hc
  have pre := RootError.cubic_prefinal bound.1 bound.2 (product_spec X G) (residual_spec X G)
    (poly_spec X G) (scaled_spec X G) hy (product_spec X Y) (residual_spec X Y)
    (correction_spec ex ey) b.1 b.2 (biased_spec X Y C)
  dsimp only at pre
  rw [← lastArg_spec] at pre
  obtain ⟨k, kl, kh, eq⟩ := rounded_grid range.1 range.2 (pre.1 hg) pre.2
  have result : finish X Y C = ↑(2*k) := by
    rw [finish, eq, Int.mul_ediv_cancel _ (by decide)]
  refine ⟨⟨k, kl, kh, result, ?_⟩, back, Round24.low_product_of_exact ex ey, ?_⟩
  · intro j hj hj'
    apply cut ha lc hc hj hj' eq
    dsimp only
    intro sep
    apply RootError.cubic_filter bound.1 bound.2 (product_spec X G) (residual_spec X G)
      (poly_spec X G) (scaled_spec X G) hy (product_spec X Y) (residual_spec X Y)
      (correction_spec ex ey) b.1 b.2 (biased_spec X Y C) hx ha.1 hg hj hj' near
    rw [← lastArg_spec, hx]
    exact sep
  · rw [result, eq]

/-- All binary32 biases strictly inside [2⁻⁴⁸, 3/2·2⁻⁴⁸]. -/
theorem correct {A G : Nat} {C : Int}
    (ha : DirectGrid.Valid A) (seed : DirectGrid.Seed A G 6144)
    (lc : cmin ≤ C) (hc : C ≤ cmax) :
    DirectGrid.Correct A (run ↑(4*A) G C) :=
  (specification ha seed lc hc).1

/-- Rounded reduced result for the deployed bias 5·2⁻⁵⁰. -/
theorem correct12 {A G : Nat} (ha : DirectGrid.Valid A) (seed : DirectGrid.Seed A G 6144) :
    DirectGrid.Correct A (run ↑(4*A) G c12) :=
  correct ha seed c12_spec.1 c12_spec.2.1

/-- The reduced result encoded as a positive binary32 word. G is still
the seed coordinate in units of 2⁻²⁵. -/
def reduced (a G : Nat) : Nat :=
  DirectGrid.word (run ↑(4*DirectGrid.coefficient a) G c12)

open RootReduction

theorem reduced_eq {a G : Nat} (lo : 0x3f800000 ≤ a) (hi : a < 0x40800000)
    (seed : DirectGrid.Seed (DirectGrid.coefficient a) G 6144) : reduced a G = direct a :=
  (correct12 (DirectGrid.coefficient_valid lo hi) seed).word_eq lo hi

/-- Positive finite binary32 inputs, including subnormals under the
scalar normalization. The seed bound applies to the reduced input. -/
theorem positive {x G : Nat} (pos : 0 < x) (fin : x < Format.binary32.inf)
    (seed : DirectGrid.Seed (DirectGrid.coefficient (reduce x)) G 6144) :
    restore x (reduced (reduce x) G) = direct x :=
  (correct12 (DirectGrid.coefficient_valid (reduce_bounds x).1 (reduce_bounds x).2)
    seed).restore_eq pos fin

/-- The high-byte reduction and bitwise restoration in a normal vector
lane. The estimate instruction's seed guarantee remains a premise. -/
theorem normal {u : BitVec 32} {G : Nat} (norm : 0x800000 ≤ u.toNat)
    (fin : u.toNat < Format.binary32.inf)
    (seed : DirectGrid.Seed (DirectGrid.coefficient (fastReduce u).toNat) G 6144) :
    (fastRestore u (BitVec.ofNat 32 (reduced (fastReduce u).toNat G))).toNat =
      direct u.toNat := by
  have bounds := reduce_bounds u.toNat
  rw [← fast_reduce norm fin] at bounds
  exact (correct12 (DirectGrid.coefficient_valid bounds.1 bounds.2) seed).fast_eq norm fin

/-! ### Sharpness of the bias interval -/

private theorem run_mono {X G C D : Int} (hy : 0 ≤ first X G) (le : C ≤ D) :
    run X G C ≤ run X G D := by
  have := finish_mono (X := X) hy le
  unfold run finish
  omega

/-- The seed 0x3f000002 for 0x407ffffe rounds too low at 2⁻⁴⁸. -/
theorem lower_failure {C : Int} (h : C ≤ 2^23) :
    ¬DirectGrid.Correct 33554428 (run (4*33554428) 16777220 C) := by
  have bad : run (4*33554428) 16777220 (2^23) = 16777216 := by decide +kernel
  have le := run_mono (X := 4*33554428) (G := 16777220) (by decide +kernel) h
  rintro ⟨k, _, _, eq, cut⟩
  have := (cut 8388608 (by decide) (by decide)).mpr (by decide +kernel)
  omega

/-- The seed 0x3f16209e for 0x403a18e3 rounds too high at 3/2·2⁻⁴⁸. -/
theorem upper_failure {C : Int} (h : 3*2^22 ≤ C) :
    ¬DirectGrid.Correct 24392134 (run (4*24392134) 19677500 C) := by
  have bad : run (4*24392134) 19677500 (3*2^22) = 19677502 := by decide +kernel
  have le := run_mono (X := 4*24392134) (G := 19677500) (by decide +kernel) h
  rintro ⟨k, _, _, eq, cut⟩
  have := (not_congr (cut 9838750 (by decide) (by decide))).mpr (by decide +kernel)
  omega

/-- Necessary and sufficient for uniform correctness with representable
seeds. The counterexamples meet the same squared seed bound as the proof.
The coefficient C is an arbitrary integer in units of 2⁻⁷¹. -/
theorem bias_iff (C : Int) :
    (∀ A G : Nat, DirectGrid.Valid A → rn G = G → DirectGrid.Seed A G 6144 →
      DirectGrid.Correct A (run ↑(4*A) G C)) ↔ cmin ≤ C ∧ C ≤ cmax := by
  constructor
  · intro all
    unfold cmin cmax
    constructor
    · apply Int.le_of_not_gt
      intro lt
      exact lower_failure (by omega : C ≤ 2^23)
        (all 33554428 16777220 (by unfold DirectGrid.Valid; decide +kernel)
          (by decide +kernel) (by unfold DirectGrid.Seed; decide +kernel))
    · apply Int.le_of_not_gt
      intro gt
      exact upper_failure (by omega : 3*2^22 ≤ C)
        (all 24392134 19677500 (by unfold DirectGrid.Valid; decide +kernel)
          (by decide +kernel) (by unfold DirectGrid.Seed; decide +kernel))
  · rintro ⟨lc, hc⟩ A G ha _ seed
    exact correct ha seed lc hc


/-! ### Numerical exponent range -/

/-- The value v·2⁻ᵏ is zero or its magnitude lies in [2⁻¹²⁶, 2¹²⁷].
The conservative upper limit is strictly below binary32 overflow. -/
def InRange (v : Int) (k : Nat) : Prop :=
  (v = 0 ∨ 2^k ≤ v.natAbs * 2^126) ∧ v.natAbs ≤ 2^k * 2^127

/-- Both the exact input to a rounding and the rounded value. -/
def Node (v : Int) (k : Nat) : Prop := InRange v k ∧ InRange (rn v) k

/-- The variable inputs and all eleven rounded operations. The exact
input to a fused operation includes its addend. -/
def Ranges (X G C : Int) : Prop :=
  let Y := first X G
  InRange X 25 ∧ InRange G 25 ∧ InRange C 71 ∧
  Node (X*G) 50 ∧
  Node (2^75 - product X G * G) 75 ∧
  Node (2^77 + 3 * residual X G) 78 ∧
  Node (G * residual X G) 100 ∧
  Node (firstArg X G) 178 ∧
  Node (X*Y) 50 ∧
  Node (X*Y - product X Y) 50 ∧
  Node (2^75 - product X Y * Y) 75 ∧
  Node (residual X Y - low X Y * Y) 75 ∧
  Node (correction X Y + C*2^5) 76 ∧
  Node (lastArg X Y C) 101

namespace Bound

private theorem const (x : Int) : x.natAbs ≤ x.natAbs := Nat.le_refl _

private theorem mul {x y : Int} {a b : Nat} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x*y).natAbs ≤ a*b := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx hy

private theorem add {x y : Int} {a b : Nat} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x+y).natAbs ≤ a+b :=
  Nat.le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx hy)

private theorem sub {x y : Int} {a b : Nat} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x-y).natAbs ≤ a+b :=
  Nat.le_trans (Int.natAbs_sub_le x y) (Nat.add_le_add hx hy)

private theorem small {v : Int} {k : Nat} (lo : k ≤ 126) (hi : v.natAbs ≤ 2^k * 2^127) :
    InRange v k := by
  refine ⟨?_, hi⟩
  by_cases z : v = 0
  · exact Or.inl z
  have p := Int.natAbs_pos.mpr z
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  exact Or.inr (by omega)

private theorem node (k : Nat) {v : Int} {b : Nat}
    (h : v.natAbs ≤ b) (lo : k ≤ 126) (hi : b*2 ≤ 2^k * 2^127) :
    Node v k ∧ (rn v).natAbs ≤ b*2 := by
  have := Round24.error v
  exact ⟨⟨small lo (by omega), small lo (by omega)⟩, by omega⟩

/-- Only the first fused update uses more than 126 fractional bits.
Its rounded numerator is a multiple of 2¹⁵³. Hence either the exact
input is zero or its magnitude easily clears the lower threshold. -/
private theorem fine {v Y : Int} {b : Nat} (back : Y*2^153 = rn v)
    (h : v.natAbs ≤ b) (hi : b*2 ≤ 2^153 * 2^43) :
    Node v 178 ∧ Y.natAbs ≤ 2^43 := by
  have e := Round24.error v
  have a := congrArg Int.natAbs back
  rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl] at a
  unfold Node InRange
  omega

end Bound

open Bound in
/-- For every admissible seed and coefficient the exact and rounded
nonzero values all lie in the binary32 normal range. This numerical
statement does not assume anything about signed zeros or exception flags. -/
theorem ranges {A G : Nat} {C : Int}
    (ha : DirectGrid.Valid A) (seed : DirectGrid.Seed A G 6144)
    (lc : cmin ≤ C) (hc : C ≤ cmax) : Ranges ↑(4*A) G C := by
  let X : Int := ↑(4*A)
  have x : X.natAbs ≤ 2^27 := by
    have := ha.2.1
    unfold X
    omega
  have g : (G : Int).natAbs ≤ 2^26 := by
    rw [Int.natAbs_natCast]
    apply Nat.le_of_not_gt
    intro bad
    have l := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt bad) (Nat.le_of_lt bad))
      (Nat.mul_le_mul_left 4 ha.1)
    have := seed.2
    omega
  have c : C.natAbs ≤ 2^24 := by
    unfold cmin at lc
    unfold cmax at hc
    omega
  obtain ⟨ns₀, s₀⟩ := node 50 (mul x g) (by decide) (by decide +kernel)
  obtain ⟨nr₀, r₀⟩ := node 75 (sub (const (2^75)) (mul s₀ g)) (by decide) (by decide +kernel)
  obtain ⟨np, p⟩ := node 78 (add (const (2^77)) (mul (const 3) r₀))
    (by decide) (by decide +kernel)
  obtain ⟨nq, q⟩ := node 100 (mul g r₀) (by decide +kernel) (by decide +kernel)
  have back := (specification ha seed lc hc).2.1
  obtain ⟨ny, y⟩ := fine back (add (mul g (const (2^153))) (mul q p)) (by decide +kernel)
  obtain ⟨ns, s⟩ := node 50 (mul x y) (by decide) (by decide +kernel)
  obtain ⟨ne, e⟩ := node 50 (sub (mul x y) s) (by decide) (by decide +kernel)
  obtain ⟨nt, t⟩ := node 75 (sub (const (2^75)) (mul s y)) (by decide) (by decide +kernel)
  obtain ⟨nr, r⟩ := node 75 (sub t (mul e y)) (by decide) (by decide +kernel)
  obtain ⟨nu, u⟩ := node 76 (add r (mul c (const (2^5)))) (by decide +kernel) (by decide +kernel)
  have nz := node 101 (mul y (add (const (2^76)) u)) (by decide +kernel) (by decide +kernel)
  exact ⟨small (by decide) (Nat.le_trans x (by decide +kernel)),
    small (by decide) (Nat.le_trans g (by decide +kernel)),
    small (by decide) (Nat.le_trans c (by decide +kernel)),
    ns₀, nr₀, np, nq, ny, ns, ne, nt, nr, nu, nz.1⟩

end AsIf.DirectCubic
