import AsIf.Optimizations.RoundUp24
import AsIf.Optimizations.MidpointTables

/-!
A single compensated reciprocal-square-root correction, given a
binary32 seed of relative error at most (5/2)·2⁻²⁴. Only the product
of the factor v with the corrected residual r rounds upward.
Every other rounding is nearest with ties to even.
As in `Round24`, zero is unsigned and exponents are unbounded.

An error estimate before the final rounding restricts potentially
separating midpoints to `MidpointReplay.hits600`. The remaining
midpoint and seed checks replay the integer graph in the kernel.

The scaled path checks exponent bounds separately, allowing a
subnormal input. The results concern the arithmetic values. They do
not establish any seed instruction's accuracy or model exception flags.
-/

namespace AsIf.DirectLate

open Round24 (rn ru)
open RootError (Within U one half relative relativeUp residual)

/-- Dyadic numerators. At input denominator 2^d, the denominators
of s, e, t, r, v, u and p are powers of two with exponents
2d, 2d, 3d, 3d, 3d+5, 6d+5 and 7d+5 respectively. -/
structure State where
  s : Int
  e : Int
  t : Int
  r : Int
  v : Int
  u : Int
  p : Int

/-- The final FMA is left unrounded in p. The factor v uses t,
before the low product is subtracted. -/
def evaluate (d : Nat) (x g : Int) : State :=
  let s := rn (x*g)
  let e := rn (x*g-s)
  let t := rn (2^(3*d)-s*g)
  let r := rn (t-e*g)
  let v := rn (2^(3*d+4)+9*t)
  let u := ru (v*r)
  ⟨s, e, t, r, v, u, g*2^(6*d+5) + g*u⟩

/-- Numerator of the exact last FMA in units of 2⁻¹⁸⁰ for x = A/2²³,
g = G/2²⁵. -/
def prefinal (A G : Nat) : Int := (evaluate 25 ↑(4*A : Nat) ↑G).p

/-- Positive result in units of 2⁻²⁵. The correctness theorem shows
that conversion to Nat and the division lose no bits on the domain. -/
def output (A G : Nat) : Nat := (rn (prefinal A G)).toNat / 2^155

/-- The high product error cancels in the compensated residual.
Use the uncorrected t to bound the factor, and charge one full grid
step for the directed product u. -/
private theorem correction {x g s t r v u : Rat}
    (hR : Within (1-x*g*g) (6*U))
    (hs : relative (x*g) s) (ht : relative (1-s*g) t)
    (hr : relative (t-(x*g-s)*g) r) (hv : relative (1/2+9/32*t) v)
    (hu : relativeUp (v*r) u) :
    Within (u-residual x g) (30*U^2) := by
  have w := one.sub hR
  rw [show 1-(1-x*g*g) = g*(x*g) by grind] at w
  have wt := hR.sub (RootError.weighted w hs)
  rw [show 1-x*g*g-g*(s-x*g) = 1-s*g by grind] at wt
  have dt := wt.round ht
  have mt := dt.add wt
  rw [Rat.sub_add_cancel] at mt
  have wr := hR.add dt
  rw [show 1-x*g*g+(t-(1-s*g)) = t-(x*g-s)*g by grind] at wr
  have dr := dt.add (wr.round hr)
  rw [show t-(1-s*g)+(r-(t-(x*g-s)*g)) = r-(1-x*g*g) by grind] at dr
  have mr := dr.add hR
  rw [Rat.sub_add_cancel] at mr
  have coeff : Within (9/32) (9/32) := Within.const (by decide +kernel)
  have term := coeff.mul mt
  have dv := ((half.add term).round hv).add term
  rw [show v-(1/2+9/32*t)+9/32*t = v-1/2 by grind] at dv
  have mv := dv.add half
  rw [Rat.sub_add_cancel] at mv
  obtain ⟨δ, lo, hi, rfl⟩ := hu
  have du := (mv.mul mr).mul (show Within δ (2*U) from ⟨lo, hi⟩)
  rw [show v*r*(1+δ)-residual x g =
    v*r*δ+((v-1/2)*r+1/2*(r-(1-x*g*g))) by unfold residual; grind]
  exact (du.add ((dv.mul mr).add (half.mul dr))).relax (by decide +kernel)

/-- The analytic estimate concerns the exact value before rounding
the last addition and multiplication together. -/
private theorem estimate {x g s t r v u : Rat} (hg : 0 < g)
    (hR : Within (1-x*g*g) (6*U))
    (hs : relative (x*g) s) (ht : relative (1-s*g) t)
    (hr : relative (t-(x*g-s)*g) r) (hv : relative (1/2+9/32*t) v)
    (hu : relativeUp (v*r) u) :
    let p := g+g*u
    0 < p ∧ -(150*U^2) < x*p*p-1 ∧ x*p*p-1 < 150*U^2 := by
  have h := half.mul hR
  rw [show 1/2*(1-x*g*g) = residual x g by unfold residual; grind] at h
  have err := correction hR hs ht hr hv hu
  have mag := err.add h
  rw [Rat.sub_add_cancel] at mag
  have bound := RootError.step h err
  rw [show residual x g + (u-residual x g) = u by grind] at bound
  exact ⟨RootError.update_pos hg mag (by decide +kernel), bound.strict (by decide +kernel)⟩

private theorem input_exact {A : Nat} (hi : A < 2^25) (space : 2^24 ≤ A → 2 ∣ A) :
    rn ↑(4*A : Nat) = ↑(4*A : Nat) := by
  rcases Nat.lt_or_ge A (2^24) with h | h
  · rw [show 4*A = A*2^2 by omega]
    exact Round24.exact_point (Nat.le_of_lt h) _
  · obtain ⟨a, rfl⟩ := space h
    rw [show 4*(2*a) = a*2^3 by omega]
    exact Round24.exact_point (j := a) (by omega) _

/-- A common residual bound in reduced integer units. -/
theorem seed_of_gap {A G : Nat} (gap : (2^75-((4*A*G*G : Nat) : Int)).natAbs ≤ 6*2^51) :
    let x := (A : Rat)/2^23
    let g := (G : Rat)/2^25
    0 < g ∧ Within (1-x*g*g) (6*U) := by
  have pos : G ≠ 0 := by
    intro zero
    rw [zero, Nat.mul_zero] at gap
    omega
  have hg := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero pos)
  have lo := Rat.intCast_le_intCast.mpr
    (show -(6*2^51) ≤ 2^75-((4*A*G*G : Nat) : Int) by omega)
  have hi := Rat.intCast_le_intCast.mpr
    (show 2^75-((4*A*G*G : Nat) : Int) ≤ 6*2^51 by omega)
  simp only [Rat.intCast_neg, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow,
    Rat.intCast_ofNat, Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_ofNat] at lo hi
  unfold Within U
  grind

theorem seed {A G : Nat}
    (hlo : (2^25-5)^2*2^25 ≤ 4*A*G*G) (hhi : 4*A*G*G ≤ (2^25+5)^2*2^25) :
    let x := (A : Rat)/2^23
    let g := (G : Rat)/2^25
    0 < g ∧ Within (1-x*g*g) (6*U) := by
  exact seed_of_gap (by omega)

private theorem graph {X G : Int} (hX : rn X = X) (hG : rn G = G)
    (hg : 0 < (G : Rat)/2^25)
    (hR : Within (1-(X : Rat)/2^25*((G : Rat)/2^25)*((G : Rat)/2^25)) (6*U)) :
    let y := evaluate 25 X G
    let p := (y.p : Rat)/2^180
    let x := (X : Rat)/2^25
    0 < p ∧ -(150*U^2) < x*p*p-1 ∧ x*p*p-1 < 150*U^2 := by
  intro y p x
  let g := (G : Rat)/2^25
  let s := (y.s : Rat)/2^50
  let t := (y.t : Rat)/2^75
  let r := (y.r : Rat)/2^75
  let v := (y.v : Rat)/2^80
  let u := (y.u : Rat)/2^155
  have hp := fun k : Nat => Rat.pow_pos (n := k) (by decide : (0 : Rat) < 2)
  have hs : relative (x*g) s := by
    rw [show x*g = ((X*G : Int) : Rat)/2^50 by
      rw [Rat.intCast_mul]; unfold x g; grind]
    exact Round24.relative _ (hp 50)
  have ht : relative (1-s*g) t := by
    rw [show 1-s*g = ((2^75-y.s*G : Int) : Rat)/2^75 by
      rw [Rat.intCast_sub, Rat.intCast_pow, Rat.intCast_ofNat, Rat.intCast_mul]
      unfold s g
      grind]
    exact Round24.relative _ (hp 75)
  have hr : relative (t-(x*g-s)*g) r := by
    have low : y.e = X*G-y.s := Round24.low_product_of_exact hX hG
    rw [show t-(x*g-s)*g = ((y.t-y.e*G : Int) : Rat)/2^75 by
      simp only [low, Rat.intCast_sub, Rat.intCast_mul]
      unfold t x g s
      grind]
    exact Round24.relative _ (hp 75)
  have hv : relative (1/2+9/32*t) v := by
    rw [show 1/2+9/32*t = ((2^79+9*y.t : Int) : Rat)/2^80 by
      simp only [Rat.intCast_add, Rat.intCast_pow, Rat.intCast_ofNat, Rat.intCast_mul]
      unfold t
      grind]
    exact Round24.relative _ (hp 80)
  have hu : relativeUp (v*r) u := by
    rw [show v*r = ((y.v*y.r : Int) : Rat)/2^155 by
      rw [Rat.intCast_mul]; unfold v r; grind]
    exact Round24.ru_relative _ (hp 155)
  rw [show p = g+g*u by
    change ((G*2^155+G*y.u : Int) : Rat)/2^180 = _
    unfold g u
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    grind]
  exact estimate hg hR hs ht hr hv hu

section Reduced

variable {A G : Nat} (hA' : A < 2^25)
    (hspace : 2^24 ≤ A → 2 ∣ A) (hG : rn ↑G = ↑G)
    (hlo : (2^25-5)^2*2^25 ≤ 4*A*G*G) (hhi : 4*A*G*G ≤ (2^25+5)^2*2^25)

include hA' hspace hG hlo hhi

/-- No local rounding or exact-product hypotheses are needed for
the executed graph. The seed is representable in the specified units. -/
theorem prefinal_bound :
    let p := (prefinal A G : Rat)/2^180
    let x := (A : Rat)/2^23
    0 < p ∧ -(150*U^2) < x*p*p-1 ∧ x*p*p-1 < 150*U^2 := by
  have h := seed hlo hhi
  have scale : ((↑(4*A : Nat) : Int) : Rat)/2^25 = (A : Rat)/2^23 := by
    rw [Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_ofNat]
    grind
  have b := graph (input_exact hA' hspace) hG
    (by rw [Rat.intCast_natCast]; exact h.1)
    (by rw [scale, Rat.intCast_natCast]; exact h.2)
  rw [← scale]
  exact b

end Reduced

theorem input_range {A : Nat} (hA : 2^23 ≤ A) (hA' : A < 2^25) :
    1 ≤ (A : Rat)/2^23 ∧ (A : Rat)/2^23 < 4 := by
  have lo := Rat.natCast_le_natCast.mpr hA
  have hi := Rat.natCast_lt_natCast.mpr hA'
  simp only [Rat.natCast_pow, Rat.natCast_ofNat] at lo hi
  grind

private theorem lower_factor {x y : Rat} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (h : 99/100 ≤ x*y*y) : 99/100 ≤ x*y := by
  rcases (Rat.le_total : y ≤ 1 ∨ 1 ≤ y) with lo | hi
  · have := Rat.mul_le_mul_of_nonneg_left lo (Rat.mul_nonneg (by grind : 0 ≤ x) hy)
    grind
  · have := Rat.mul_le_mul_of_nonneg_right hx hy
    grind

/-- The squared errors divide by x·(g+m), bounded away from zero.
The strict rational bound and a discrete grid leave offsets −6 to 6. -/
theorem window {x : Rat} {G i : Nat} (hx : 1 ≤ x)
    (hR : let g := (G : Rat)/2^25
          Within (1-x*g*g) (6*U))
    (hgap : let m := (i : Rat)/2^25
            (-(150*U^2) < x*m*m-1 ∧ x*m*m-1 < 150*U^2)) :
    i ≤ G+6 ∧ G ≤ i+6 := by
  let g := (G : Rat)/2^25
  let m := (i : Rat)/2^25
  unfold Within U at hR
  unfold U at hgap
  have hg : 0 ≤ (G : Rat) := Rat.natCast_nonneg
  have hm : 0 ≤ (i : Rat) := Rat.natCast_nonneg
  have a := lower_factor (y := g) hx (by unfold g; grind) (by unfold g; grind)
  have b := lower_factor (y := m) hx (by unfold m; grind) (by unfold m; grind)
  have pos : 0 < x*g+x*m := by grind
  have close : -(7/2^25) < g-m ∧ g-m < 7/2^25 := by
    constructor <;> rw [← Rat.mul_lt_mul_left pos] <;> unfold g m at * <;> grind
  have hi : i < G+7 ∧ G < i+7 := by
    rw [← Rat.natCast_lt_natCast, ← Rat.natCast_lt_natCast]
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    unfold g m at close
    grind
  omega

/-- Exclude the outward midpoints at both ends of [1/2,1].
Their spacings differ by a factor of four. -/
theorem inside {x p : Rat} (hx : 1 ≤ x) (hx' : x < 4)
    (hp : 0 < p) (he : -(150*U^2) < x*p*p-1 ∧ x*p*p-1 < 150*U^2) :
    1/2-U/4 < p ∧ p < 1+U := by
  unfold U at he ⊢
  constructor
  · apply Classical.byContradiction
    intro bad
    have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hx') (Rat.le_of_lt hp)
    have b := Rat.mul_le_mul_of_nonneg_right (show x*p ≤ 4*(1/2-1/2^24/4) by grind)
      (Rat.le_of_lt hp)
    grind
  · apply Classical.byContradiction
    intro bad
    have a := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt hp)
    have b := Rat.mul_le_mul_of_nonneg_right (show 1+1/2^24 ≤ x*p by grind)
      (Rat.le_of_lt hp)
    grind

theorem grid {v : Int}
    (h : 1/2-U/4 < (v : Rat)/2^180 ∧ (v : Rat)/2^180 < 1+U) :
    ∃ k : Nat, rn v = ↑(k*2^156 : Nat) ∧ 2^23 ≤ k ∧ k ≤ 2^24 := by
  unfold U at h
  have a : ↑((2*(2^24-1)+1)*2^155 : Nat) < 2*v := by
    rw [← Rat.intCast_lt_intCast, Rat.intCast_natCast, Rat.intCast_mul, Rat.intCast_ofNat]
    rw [show 2^24-1 = 16777215 by decide]
    simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
    grind
  have b : 2*v < ↑((2*2^23+1)*2^157 : Nat) := by
    rw [← Rat.intCast_lt_intCast, Rat.intCast_natCast, Rat.intCast_mul, Rat.intCast_ofNat]
    simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
    grind
  have lo : ↑(2^23*2^156 : Nat) ≤ rn v := by
    have cut := Round24.midpoint_cut v 155 (j := 2^24-1) (by decide) (by decide)
    omega
  have hi : rn v ≤ ↑(2^24*2^156 : Nat) := by
    have cut := Round24.midpoint_cut v 157 (j := 2^23) (by decide) (by decide)
    omega
  let k := (rn v).toNat / 2^156
  have lk : 2^23 ≤ k := by unfold k; omega
  have hk : k ≤ 2^24 := by unfold k; omega
  refine ⟨k, ?_, lk, hk⟩
  rcases Nat.lt_or_eq_of_le hk with lt | eq
  · have cut := (Round24.midpoint_cut v 156 lk lt).2
    unfold k at cut ⊢
    omega
  · unfold k at eq ⊢
    omega

theorem separated {A j : Nat} {v : Int} (hj : 2^23 ≤ j) (hj' : j < 2^24)
    (bad : ¬ (↑(j*2^156 : Nat) < rn v ↔ A*(2*j+1)^2 < 2^73)) :
    let x := (A : Rat)/2^23
    let m := ((2*j+1 : Nat) : Rat)/2^25
    let p := (v : Rat)/2^180
    (p ≤ m ∧ x*m*m ≤ 1) ∨ (m ≤ p ∧ 1 ≤ x*m*m) := by
  rw [(Round24.midpoint_cut v 156 hj hj').1, ← Rat.intCast_lt_intCast,
    ← Rat.intCast_inj, ← Rat.natCast_lt_natCast] at bad
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_ofNat, Rat.natCast_pow,
    Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at bad ⊢
  grind

/-- For each retained midpoint use a two-sided window on the 2⁻²⁵
grid, including the finer seed binade immediately below 1/2. -/
def seeds (j A : Nat) : List Nat :=
  ((List.range 13).map fun d => 2*j+1-6+d).filter fun G =>
    decide (rn ↑G = ↑G ∧ (2^25-5)^2*2^25 ≤ 4*A*G*G ∧ 4*A*G*G ≤ (2^25+5)^2*2^25)

open MidpointReplay (hits600 cover600)

/-- The 107 retained midpoints give 371 seed checks after the
representability and squared-error filters. -/
theorem pair_count :
    (hits600.flatMap fun p => seeds p.1 (p.2/2)).length = 371 := by decide +kernel

private theorem replay :
    hits600.all (fun p =>
      (seeds p.1 (p.2/2)).all fun G =>
        decide (↑(p.1*2^156 : Nat) < rn (prefinal (p.2/2) G) ↔
          (p.2/2)*(2*p.1+1)^2 < 2^73)) = true := by decide +kernel

private theorem passes {A j G : Nat} (hit : (j,2*A) ∈ hits600) (mem : G ∈ seeds j A) :
    ↑(j*2^156 : Nat) < rn (prefinal A G) ↔ A*(2*j+1)^2 < 2^73 := by
  have h := List.all_eq_true.mp replay _ hit
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  exact decide_eq_true_iff.mp (List.all_eq_true.mp h G mem)

/-- An incorrect cut inside the output range is one of the retained
midpoints and has a seed in its thirteen-point window. This argument
only needs the error bounds on the seed and on the last exact FMA. -/
theorem candidate {A G j : Nat} {v : Int}
    (hA : 2^23 ≤ A) (hA' : A < 2^25) (hspace : 2^24 ≤ A → 2 ∣ A)
    (hR : Within (1-(A : Rat)/2^23*((G : Rat)/2^25)*((G : Rat)/2^25)) (6*U))
    (b : let p := (v : Rat)/2^180
         let x := (A : Rat)/2^23
         0 < p ∧ -(150*U^2) < x*p*p-1 ∧ x*p*p-1 < 150*U^2)
    (hj : 2^23 ≤ j) (hj' : j < 2^24)
    (bad : ¬ (↑(j*2^156 : Nat) < rn v ↔ A*(2*j+1)^2 < 2^73)) :
    (j,2*A) ∈ hits600 ∧ G ∈ (List.range 13).map (fun d => 2*j+1-6+d) := by
  have hx := (input_range hA hA').1
  have hm : 0 ≤ ((2*j+1 : Nat) : Rat)/2^25 := by
    have h : 0 ≤ ((2*j+1 : Nat) : Rat) := Rat.natCast_nonneg
    grind
  have gap := RootError.separating_midpoint (by grind : 0 ≤ (A : Rat)/2^23)
    (Rat.le_of_lt b.1) hm b.2 (separated hj hj' bad)
  constructor
  · apply (MidpointReplay.Covers.binary32 150 cover600 A j).mpr
    exact ⟨hj, hj', hA, hA', hspace, (RootError.midpoint_gap_iff A (2*j+1) 150).mp gap⟩
  · have w := window hx hR gap
    exact List.mem_map.mpr ⟨G-(2*j+1-6), List.mem_range.mpr (by omega), by omega⟩

section Correct

variable {A G : Nat} (hA : 2^23 ≤ A) (hA' : A < 2^25)
    (hspace : 2^24 ≤ A → 2 ∣ A) (hG : rn ↑G = ↑G)
    (hlo : (2^25-5)^2*2^25 ≤ 4*A*G*G) (hhi : 4*A*G*G ≤ (2^25+5)^2*2^25)

include hA hA' hspace hG hlo hhi

/-- Any wrong decision, including an exact tie of the last FMA, would
land in the finite replay by both the input and the seed filters. -/
theorem midpoint {j : Nat} (hj : 2^23 ≤ j) (hj' : j < 2^24) :
    ↑(j*2^156 : Nat) < rn (prefinal A G) ↔ A*(2*j+1)^2 < 2^73 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨hit, mem⟩ := candidate hA hA' hspace (seed hlo hhi).2
    (prefinal_bound hA' hspace hG hlo hhi) hj hj' bad
  exact bad (passes hit (List.mem_filter.mpr ⟨mem, decide_eq_true ⟨hG,hlo,hhi⟩⟩))

/-- Correct rounding of the reduced graph for x in [1,4) and every
binary32 seed g with |g·√x−1| ≤ (5/2)·2⁻²⁴. The integer condition
squares this bound at scale 2²⁵. The last nearest-even operation
returns an exact multiple of 2⁻²⁴. -/
theorem correct_raw :
    ∃ k : Nat, rn (prefinal A G) = ↑(k*2^156 : Nat) ∧ 2^23 ≤ k ∧ k ≤ 2^24 ∧
      ∀ j : Nat, 2^23 ≤ j → j < 2^24 → (j < k ↔ A*(2*j+1)^2 < 2^73) := by
  have hx := input_range hA hA'
  have b := prefinal_bound hA' hspace hG hlo hhi
  obtain ⟨k, eq, lo, hi⟩ := grid (inside hx.1 hx.2 b.1 b.2)
  refine ⟨k, eq, lo, hi, fun j hj hj' => ?_⟩
  rw [← midpoint hA hA' hspace hG hlo hhi hj hj', eq]
  omega

/-- Output numerator in the seed's 2⁻²⁵ units. Every midpoint
comparison agrees with the exact reciprocal square root. -/
theorem correct :
    ∃ k : Nat, output A G = 2*k ∧ 2^23 ≤ k ∧ k ≤ 2^24 ∧
      ∀ j : Nat, 2^23 ≤ j → j < 2^24 → (j < k ↔ A*(2*j+1)^2 < 2^73) := by
  obtain ⟨k, eq, rest⟩ := correct_raw hA hA' hspace hG hlo hhi
  refine ⟨k, ?_, rest⟩
  rw [output, eq]
  omega

end Correct

private theorem mul_scale (x y : Int) (a b : Nat) :
    (x*2^a)*(y*2^b) = x*y*2^(a+b) := by rw [Int.pow_add]; grind

/-- Increasing d by n and the numerator exponents by a and b
preserves x·g² when a+2b = 3n. The high and low product scale
together. Both residuals and both correction factors are invariant
in value, and the last FMA scales with the seed. -/
theorem evaluate_scale (X G : Int) (a b n : Nat) (balance : a+2*b = 3*n) :
    let y := evaluate 25 X G
    evaluate (25+n) (X*2^a) (G*2^b) =
      ⟨y.s*2^(a+b), y.e*2^(a+b), y.t*2^(3*n), y.r*2^(3*n),
       y.v*2^(3*n), y.u*2^(6*n), y.p*2^(b+6*n)⟩ := by
  have c : (2 : Int)^(3*(25+n)) = 2^(3*25)*2^(3*n) := by
    rw [← Int.pow_add, show 3*(25+n) = 3*25+3*n by omega]
  have h : (2 : Int)^(3*(25+n)+4) = 2^(3*25+4)*2^(3*n) := by
    rw [← Int.pow_add, show 3*(25+n)+4 = 3*25+4+3*n by omega]
  have f : (2 : Int)^(6*(25+n)+5) = 2^(6*25+5)*2^(6*n) := by
    rw [← Int.pow_add, show 6*(25+n)+5 = 6*25+5+6*n by omega]
  simp only [evaluate, mul_scale, c, h, f, show a+b+b = 3*n by omega,
    show 3*n+3*n = 6*n by omega, ← Int.sub_mul, ← Int.add_mul,
    ← Int.mul_assoc (9 : Int), Round24.scale, Round24.ru_scale]

/-- A common denominator of 2¹⁷⁵ covers x·2^(2q) and g·2^(-q)
throughout the full range of input exponents, including subnormals. -/
def scaled (A G : Nat) (q : Int) : State :=
  evaluate 175 (↑(4*A : Nat)*2^(150+2*q).toNat) (↑G*2^(150-q).toNat)

/-- Scaling the inputs by powers of two preserves representability.
The low part computed by the fused subtraction is exact. -/
theorem scaled_inputs {A G : Nat} (hA' : A < 2^25) (hspace : 2^24 ≤ A → 2 ∣ A)
    (hG : rn ↑G = ↑G) (q : Int) :
    let x := (↑(4*A : Nat) : Int)*2^(150+2*q).toNat
    let g := (G : Int)*2^(150-q).toNat
    let y := scaled A G q
    rn x = x ∧ rn g = g ∧ y.e = x*g-y.s := by
  intro x g y
  have hx : rn x = x := by unfold x; rw [Round24.scale, input_exact hA' hspace]
  have hg : rn g = g := by unfold g; rw [Round24.scale, hG]
  exact ⟨hx, hg, Round24.low_product_of_exact hx hg⟩

theorem scaled_result (A G : Nat) {q : Int} (lo : -75 ≤ q) (hi : q ≤ 63) :
    rn (scaled A G q).p = rn (prefinal A G)*2^(1050-q).toNat := by
  have h := evaluate_scale ↑(4*A : Nat) ↑G (150+2*q).toNat (150-q).toNat 150 (by omega)
  unfold scaled prefinal
  rw [show 175 = 25+150 by decide, h]
  dsimp only
  rw [Round24.scale, show (150-q).toNat+6*150 = (1050-q).toNat by omega]

/-- A numerator v at scale 2^e is zero or has a normal binary32
exponent. Precision and sign are independent of this range check. -/
def InRange (v e : Int) : Prop :=
  v = 0 ∨ (-126 ≤ e + v.natAbs.log2 ∧ e + v.natAbs.log2 < 128)

theorem in_range {v e : Int} {a b : Nat}
    (lo : v = 0 ∨ 2^a ≤ v.natAbs) (hi : v.natAbs < 2^b)
    (low : -126 ≤ e+a) (high : e+b ≤ 128) : InRange v e := by
  by_cases z : v = 0
  · exact .inl z
  have nz : v.natAbs ≠ 0 := by omega
  have := (Nat.le_log2 nz).mpr (lo.resolve_left z)
  have := (Nat.log2_lt nz).mpr hi
  exact .inr (by omega)

/-- For denominators through 2¹²⁶, a nonzero integer numerator
already excludes underflow. -/
theorem small {v e : Int} {b : Nat} (hi : v.natAbs < 2^b)
    (low : -126 ≤ e) (high : e+b ≤ 128) : InRange v e :=
  in_range (a := 0) (by omega) hi (by omega) high

theorem in_range_scale (v e : Int) (k : Nat) :
    InRange (v*2^k) e ↔ InRange v (e+k) := by
  by_cases z : v = 0
  · simp [InRange, z]
  have nz : v.natAbs ≠ 0 := by omega
  have h : (v.natAbs*2^k).log2 = v.natAbs.log2+k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2,
        Nat.log2_two_mul (Nat.mul_ne_zero nz (Nat.ne_of_gt (Nat.pow_pos (by decide)))),
        ih, Nat.add_assoc]
  have nonzero : v*2^k ≠ 0 := Int.mul_ne_zero z (Int.ne_of_gt (Int.pow_pos (by decide)))
  simp only [InRange, Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl, h]
  omega

private theorem prod_lt {v w : Int} {a b : Nat}
    (hv : v.natAbs < 2^a) (hw : w.natAbs < 2^b) : (v*w).natAbs < 2^(a+b) := by
  rw [Int.natAbs_mul, Nat.pow_add]
  exact Nat.mul_lt_mul'' hv hw

private theorem prod_ge {v w : Int} {a : Nat} (hv : 2^a ≤ v.natAbs) :
    v*w = 0 ∨ 2^a ≤ (v*w).natAbs := by
  by_cases z : w = 0
  · simp [z]
  rw [Int.natAbs_mul]
  exact .inr (Nat.le_trans hv (Nat.le_mul_of_pos_right _ (by omega)))

private theorem high_rn {v : Int} {b : Nat} (h : v.natAbs < 2^b) :
    (rn v).natAbs < 2^(b+1) := by
  have := Round24.error v
  rw [Nat.pow_succ]
  omega

private theorem low_rn {v : Int} {a : Nat} (h : 2^(a+1) ≤ v.natAbs) :
    2^a ≤ (rn v).natAbs := by
  have := Round24.error v
  rw [Nat.pow_succ] at h
  omega

private theorem ru_bounds {v : Int} (h : v = 0 ∨ 2^77 ≤ v.natAbs)
    (h' : v.natAbs < 2^140) : (ru v = 0 ∨ 2^76 ≤ (ru v).natAbs) ∧ (ru v).natAbs < 2^141 := by
  have := Round24.le_ru v
  have := Round24.ru_error v
  omega

/-- Check g and each arithmetic step before and after rounding.
The input x itself can be subnormal. Units for x and g are 2^(2q−d)
and 2^(−q−d). -/
def Safe (d : Nat) (X G q : Int) : Prop :=
  let y := evaluate d X G
  let de := (d : Int)
  let s := q-2*de
  let t := -(3*de)
  let v := t-5
  let u := -(6*de+5)
  let z := u-de-q
  InRange G (-q-de) ∧
  InRange (X*G) s ∧ InRange y.s s ∧
  InRange (X*G-y.s) s ∧ InRange y.e s ∧
  InRange (2^(3*d)-y.s*G) t ∧ InRange y.t t ∧
  InRange (y.t-y.e*G) t ∧ InRange y.r t ∧
  InRange (2^(3*d+4)+9*y.t) v ∧ InRange y.v v ∧
  InRange (y.v*y.r) u ∧ InRange y.u u ∧
  InRange y.p z ∧ InRange (rn y.p) z

private theorem safe_scale (X G : Int) (a b n : Nat) (balance : a+2*b = 3*n) :
    Safe (25+n) (X*2^a) (G*2^b) 0 ↔ Safe 25 X G ((n : Int)-b) := by
  have c : (2 : Int)^(3*(25+n)) = 2^(3*25)*2^(3*n) := by
    rw [← Int.pow_add, show 3*(25+n) = 3*25+3*n by omega]
  have h : (2 : Int)^(3*(25+n)+4) = 2^(3*25+4)*2^(3*n) := by
    rw [← Int.pow_add, show 3*(25+n)+4 = 3*25+4+3*n by omega]
  simp only [Safe, evaluate_scale X G a b n balance, mul_scale, c, h,
    show a+b+b = 3*n by omega, show 3*n+3*n = 6*n by omega,
    ← Int.sub_mul, ← Int.add_mul, ← Int.mul_assoc (9 : Int), Round24.scale,
    in_range_scale]
  grind

/-- The residuals have a coarse enough grid to exclude underflow
directly. For the finer grids of u and p, bound v and 1+u away
from zero, then use integrality of the other factor. -/
private theorem safe_graph {X G q : Int} (low : -75 ≤ q) (high : q ≤ 63)
    (hx : X.natAbs < 2^27) (hg : G.natAbs < 2^26)
    (diff : (2^75-X*G*G).natAbs < 2^54) : Safe 25 X G q := by
  let y := evaluate 25 X G
  have hXG : (X*G).natAbs < 2^53 := prod_lt hx hg
  have hs : y.s.natAbs < 2^54 := high_rn hXG
  have he₀ : (X*G-y.s).natAbs < 2^29 := by
    have err : (y.s-X*G).natAbs * 2^24 ≤ (X*G).natAbs := Round24.error _
    omega
  have he : y.e.natAbs < 2^30 := high_rn he₀
  have ht₀ : (2^75-y.s*G).natAbs < 2^56 := by
    have err := prod_lt he₀ hg
    rw [show 2^75-y.s*G = 2^75-X*G*G+(X*G-y.s)*G by grind]
    omega
  have ht : y.t.natAbs < 2^57 := high_rn ht₀
  have hr₀ : (y.t-y.e*G).natAbs < 2^58 := by
    have err := prod_lt he hg
    omega
  have hr : y.r.natAbs < 2^59 := high_rn hr₀
  have hv₀ : (2^79+9*y.t).natAbs < 2^80 := by omega
  have hv : y.v.natAbs < 2^81 := high_rn hv₀
  have lv : 2^77 ≤ y.v.natAbs :=
    low_rn (v := 2^79+9*y.t) (by omega)
  have hu₀ : (y.v*y.r).natAbs < 2^140 := prod_lt hv hr
  have lu₀ := prod_ge (w := y.r) lv
  have hu : (y.u = 0 ∨ 2^76 ≤ y.u.natAbs) ∧ y.u.natAbs < 2^141 := ru_bounds lu₀ hu₀
  have p : y.p = (2^155+y.u)*G := by
    change G*2^155+G*y.u = _
    grind
  have lp : y.p = 0 ∨ 2^154 ≤ y.p.natAbs := by
    rw [p]
    exact prod_ge (by omega)
  have hp : y.p.natAbs < 2^182 := by
    rw [p]
    exact prod_lt (a := 156) (by omega) hg
  have lz : rn y.p = 0 ∨ 2^153 ≤ (rn y.p).natAbs := by
    rcases lp with z | big
    · exact .inl (by rw [z]; decide +kernel)
    · exact .inr (low_rn big)
  exact ⟨small hg (by omega) (by omega),
    small hXG (by omega) (by omega), small hs (by omega) (by omega),
    small he₀ (by omega) (by omega), small he (by omega) (by omega),
    small ht₀ (by decide) (by decide), small ht (by decide) (by decide),
    small hr₀ (by decide) (by decide), small hr (by decide) (by decide),
    small hv₀ (by decide) (by decide), small hv (by decide) (by decide),
    in_range lu₀ hu₀ (by decide) (by decide), in_range hu.1 hu.2 (by decide) (by decide),
    in_range lp hp (by omega) (by omega), in_range lz (high_rn hp) (by omega) (by omega)⟩

/-- The range checks on the shared prefix only need this coarse
bound on the seed residual, in units of 2⁻⁷⁵. -/
theorem scaled_range_of_gap {A G : Nat} {q : Int} (low : -75 ≤ q) (high : q ≤ 63)
    (hA : 2^23 ≤ A) (hA' : A < 2^25)
    (gap : (2^75-((4*A*G*G : Nat) : Int)).natAbs < 2^54) :
    Safe 175 (↑(4*A : Nat)*2^(150+2*q).toNat) (↑G*2^(150-q).toNat) 0 := by
  have hg : G < 2^26 := by
    apply Nat.lt_of_not_ge
    intro big
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA) big) big
    omega
  rw [Int.natCast_mul _ G, Int.natCast_mul _ G] at gap
  rw [show 175 = 25+150 by decide, safe_scale _ _ _ _ _ (by omega),
    show (↑(150 : Nat) : Int)-↑(150-q).toNat = q by omega]
  exact safe_graph low high (by omega) (by omega) gap

/-- Every nonzero intermediate is in the normal exponent range
before and after rounding on the scaled path. This also covers q = −75
where the product and its low part use units as small as 2⁻¹²⁵. -/
theorem scaled_range {A G : Nat} {q : Int} (low : -75 ≤ q) (high : q ≤ 63)
    (hA : 2^23 ≤ A) (hA' : A < 2^25)
    (hlo : (2^25-5)^2*2^25 ≤ 4*A*G*G) (hhi : 4*A*G*G ≤ (2^25+5)^2*2^25) :
    Safe 175 (↑(4*A : Nat)*2^(150+2*q).toNat) (↑G*2^(150-q).toNat) 0 := by
  exact scaled_range_of_gap low high hA hA' (by omega)

/-- The common input denominator 2¹⁷⁵ gives output units of 2⁻¹²³⁰.
Thus k·2^(1206−q) represents the correctly scaled k·2^(−24−q). -/
theorem scaled_correct {A G : Nat} {q : Int} (low : -75 ≤ q) (high : q ≤ 63)
    (hA : 2^23 ≤ A) (hA' : A < 2^25)
    (hspace : 2^24 ≤ A → 2 ∣ A) (hG : rn ↑G = ↑G)
    (hlo : (2^25-5)^2*2^25 ≤ 4*A*G*G) (hhi : 4*A*G*G ≤ (2^25+5)^2*2^25) :
    ∃ k : Nat, rn (scaled A G q).p = ↑(k*2^(1206-q).toNat : Nat) ∧ 2^23 ≤ k ∧ k ≤ 2^24 ∧
      ∀ j : Nat, 2^23 ≤ j → j < 2^24 → (j < k ↔ A*(2*j+1)^2 < 2^73) := by
  obtain ⟨k, eq, rest⟩ := correct_raw hA hA' hspace hG hlo hhi
  refine ⟨k, ?_, rest⟩
  rw [scaled_result A G low high, eq, show (1206-q).toNat = 156+(1050-q).toNat by omega,
    Nat.pow_add, ← Nat.mul_assoc, Int.natCast_mul _ (2^(1050-q).toNat), Int.natCast_pow]
  rfl

end AsIf.DirectLate
