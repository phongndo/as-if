import AsIf.Optimizations.DirectCubic
import AsIf.Optimizations.DirectLate

/-!
A compensated reciprocal square root with one correction, using
roundTiesToEven throughout. The factor uses the first residual t,
while the product with the seed uses the compensated residual r.
The unbounded-exponent graph is checked at every admissible reduced
input and seed. HalleyIEEE handles the binary32 exponent limits.
-/

namespace AsIf.DirectHalley

open Round24 (rn)
open RootError (U Within half relative residual)
open MidpointReplay (hits600)

/-- Exact input to the factor FMA, in units of 2⁻⁸⁰. The coefficient
7/16 is written as 14/32 to reuse the final grid of DirectLate. -/
def factor (A G : Nat) : Int :=
  2^79 + 14 * DirectCubic.residual ↑(4*A : Nat) ↑G

/-- Exact product of the seed and compensated residual in units of 2⁻¹⁰⁰. -/
def product (A G : Nat) : Int :=
  ↑G * DirectCubic.correction ↑(4*A : Nat) ↑G

/-- Exact input to the last FMA in units of 2⁻¹⁸⁰. -/
def prefinal (A G : Nat) : Int :=
  rn (factor A G) * rn (product A G) + ↑G*2^155

/-- The low product cancels the first product's rounding error in r.
Keep g factored out of the rounding error in g·r to bound the
perturbation of the Newton correction. -/
private theorem estimate {x g s t r v u : Rat} (hg : 0 < g)
    (hR : Within (1-x*g*g) (6*U))
    (hs : relative (x*g) s) (ht : relative (1-s*g) t)
    (hr : relative (t-(x*g-s)*g) r)
    (hv : relative (1/2+7/16*t) v) (hu : relative (g*r) u) :
    let p := g+v*u
    0 < p ∧ -(150*U^2) < x*p*p-1 ∧ x*p*p-1 < 150*U^2 := by
  obtain ⟨dt, err⟩ := RootError.product_residual hR hs ht
  have mt := err.add hR
  rw [Rat.sub_add_cancel] at mt
  have B := hR.add dt
  rw [show 1-x*g*g+(t-(1-s*g)) = t-(x*g-s)*g by grind] at B
  have dr := dt.add (B.round hr)
  rw [show t-(1-s*g)+(r-(t-(x*g-s)*g)) = r-(1-x*g*g) by grind] at dr
  have mr := dr.add hR
  rw [Rat.sub_add_cancel] at mr
  have coeff : Within (7/16) (7/16) := Within.const (by decide +kernel)
  have term := coeff.mul mt
  have dv := ((half.add term).round hv).add term
  rw [show v-(1/2+7/16*t)+7/16*t = v-1/2 by grind] at dv
  have mv := dv.add half
  rw [Rat.sub_add_cancel] at mv
  obtain ⟨δ, lo, hi, rfl⟩ := hu
  let d := v*r*(1+δ)
  have f : Within (d-residual x g) (32*U^2) := by
    rw [show d-residual x g =
      v*r*δ+((v-1/2)*r+1/2*(r-(1-x*g*g))) by unfold d residual; grind]
    have du := (mv.mul mr).mul (show Within δ U from ⟨lo, hi⟩)
    exact (du.add ((dv.mul mr).add (half.mul dr))).relax (by decide +kernel)
  have h := half.mul hR
  rw [show 1/2*(1-x*g*g) = residual x g by unfold residual; grind] at h
  have mag := f.add h
  rw [Rat.sub_add_cancel] at mag
  have bound := RootError.step h f
  rw [show residual x g + (d-residual x g) = d by grind] at bound
  rw [show g+v*(g*r*(1+δ)) = g+g*d by unfold d; grind]
  exact ⟨RootError.update_pos hg mag (by decide +kernel), bound.strict (by decide +kernel)⟩

/-- The first forbidden upper squared product in units of 2⁻⁷⁵.
The symmetric open interval around one contains every seed strictly
below the sharp uniform radius established in HalleyIEEE. -/
def threshold : Nat := 4*24392134*19677504^2

/-- DirectLate.window bounds all possible offsets by six. The
wider squared-product filter admits 19 more seeds than the 2.5U one. -/
def seeds (j A : Nat) : List Nat :=
  ((List.range 13).map fun d => 2*j+1-6+d).filter fun G =>
    decide (rn ↑G = ↑G ∧ 2^76-threshold < 4*A*G*G ∧ 4*A*G*G < threshold)

theorem pair_count :
    (hits600.flatMap fun p => seeds p.1 (p.2/2)).length = 390 := by decide +kernel

/-- Check the 390 retained pairs at the same 107 midpoints as DirectLate. -/
private theorem replay :
    hits600.all (fun p =>
      (seeds p.1 (p.2/2)).all fun G =>
        decide (↑(p.1*2^156 : Nat) < rn (prefinal (p.2/2) G) ↔
          (p.2/2)*(2*p.1+1)^2 < 2^73)) = true := by decide +kernel

section Reduced

variable {A G : Nat} (valid : DirectGrid.Valid A) (exactG : rn ↑G = ↑G)
    (lower : 2^76-threshold < 4*A*G*G) (upper : 4*A*G*G < threshold)

include lower upper

theorem gap : (2^75-((4*A*G*G : Nat) : Int)).natAbs ≤ 6*2^51 := by
  unfold threshold at lower upper
  omega

include valid exactG

/-- Only input and seed hypotheses are needed for the error bound. -/
theorem prefinal_bound :
    let p := (prefinal A G : Rat)/2^180
    let x := (A : Rat)/2^23
    0 < p ∧ -(150*U^2) < x*p*p-1 ∧ x*p*p-1 < 150*U^2 := by
  let X : Int := ↑(4*A : Nat)
  have seed := DirectLate.seed_of_gap (gap lower upper)
  have eq : (X : Rat)/2^25 = (A : Rat)/2^23 := by
    simp only [X, Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_ofNat]
    grind
  have eg : ((G : Int) : Rat)/2^25 = (G : Rat)/2^25 := by rw [Rat.intCast_natCast]
  rw [← eq, ← eg] at seed
  have hv := Round24.relative (factor A G) (D := 2^80) (by decide +kernel)
  have hu := Round24.relative (product A G) (D := 2^100) (by decide +kernel)
  rw [show (factor A G : Rat)/2^80 =
      1/2+7/16*((DirectCubic.residual X G : Rat)/2^75) by
    simp only [X, factor, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    grind] at hv
  rw [show (product A G : Rat)/2^100 =
      ((G : Int) : Rat)/2^25*((DirectCubic.correction X G : Rat)/2^75) by
    simp only [X, product, Rat.intCast_mul]
    grind] at hu
  have b := estimate (by exact seed.1) (by exact seed.2)
    (DirectCubic.product_spec X G) (DirectCubic.residual_spec X G)
    (DirectCubic.correction_spec (DirectCubic.input_exact valid) exactG) hv hu
  rw [show (prefinal A G : Rat)/2^180 =
      ((G : Int) : Rat)/2^25 + (rn (factor A G) : Rat)/2^80 * ((rn (product A G) : Rat)/2^100) by
    simp only [prefinal, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    grind, ← eq]
  exact b

/-- A disagreeing cut would be among the checked pairs, including
when the final FMA is exactly at the midpoint. -/
theorem midpoint {j : Nat} (hj : 2^23 ≤ j) (hj' : j < 2^24) :
    ↑(j*2^156 : Nat) < rn (prefinal A G) ↔ A*(2*j+1)^2 < 2^73 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨hit, w⟩ := DirectLate.candidate valid.1 valid.2.1 valid.2.2
    (DirectLate.seed_of_gap (gap lower upper)).2 (prefinal_bound valid exactG lower upper)
    hj hj' bad
  have mem : G ∈ seeds j A := List.mem_filter.mpr ⟨w, decide_eq_true ⟨exactG, lower, upper⟩⟩
  have h := List.all_eq_true.mp replay _ hit
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  exact bad (decide_eq_true_iff.mp (List.all_eq_true.mp h G mem))

/-- Correct nearest-even rounding throughout the open squared-product
interval. The output is k·2⁻²⁴. -/
theorem correct_of_lt :
    ∃ k : Nat, rn (prefinal A G) = ↑(k*2^156 : Nat) ∧ 2^23 ≤ k ∧ k ≤ 2^24 ∧
      DirectGrid.Correct A ↑(2*k : Nat) := by
  have hx := DirectLate.input_range valid.1 valid.2.1
  have b := prefinal_bound valid exactG lower upper
  obtain ⟨k, eq, lo, hi⟩ := DirectLate.grid (DirectLate.inside hx.1 hx.2 b.1 b.2)
  refine ⟨k, eq, lo, hi, k, lo, hi, rfl, fun j hj hj' => ?_⟩
  rw [Nat.mul_assoc, ← Nat.pow_two, ← midpoint valid exactG lower upper hj hj', eq]
  omega

/-- Magnitude bounds for the two operations after the compensated
residual. The product may be zero. No positive lower bound on its
nonzero values is needed. -/
theorem limits :
    2^23 ≤ G ∧ 2^78 ≤ factor A G ∧ factor A G < 2^80 ∧
      (product A G).natAbs < 2^84 := by
  unfold threshold at lower upper
  have lo : 2^23 ≤ G := by
    apply Nat.le_of_not_lt
    intro bad
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4
      (Nat.le_of_lt valid.2.1)) (Nat.le_of_lt bad)) (Nat.le_of_lt bad)
    omega
  have hi : G < 2^26 := by
    apply Nat.lt_of_not_ge
    intro big
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 valid.1) big) big
    omega
  let X : Int := ↑(4*A : Nat)
  let s := DirectCubic.product X G
  let e := DirectCubic.low X G
  let t := DirectCubic.residual X G
  let r := DirectCubic.correction X G
  have sq : X*G*G = ↑(4*A*G*G : Nat) := by simp only [X, Int.natCast_mul]
  have low : e = X*G-s := Round24.low_product_of_exact (DirectCubic.input_exact valid) exactG
  have weighted : (e*G).natAbs * 2^24 ≤ (X*G*G).natAbs := by
    have err : (s-X*G).natAbs * 2^24 ≤ (X*G).natAbs := Round24.error _
    rw [Int.natAbs_mul, Nat.mul_right_comm, Int.natAbs_mul (X*G)]
    rw [low, ← Int.natAbs_neg (X*G-s), Int.neg_sub]
    exact Nat.mul_le_mul_right _ err
  have dt : (t-(2^75-s*G)).natAbs * 2^24 ≤ (2^75-s*G).natAbs := Round24.error _
  have dr : (r-(t-e*G)).natAbs * 2^24 ≤ (t-e*G).natAbs := Round24.error _
  have sum : 2^75-s*G = 2^75-X*G*G+e*G := by rw [low]; grind
  have small : r.natAbs < 2^58 := by omega
  refine ⟨lo, ?_, ?_, ?_⟩
  · change 2^78 ≤ 2^79 + 14*t
    omega
  · change 2^79 + 14*t < 2^80
    omega
  · change ((G : Int)*r).natAbs < 2^26 * 2^58
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_lt_mul'' hi small

end Reduced

/-- In particular, every reduced binary32 input A·2⁻²³ in [1,4)
and every binary32 seed G·2⁻²⁵ with relative error at most (5/2)·2⁻²⁴
give the correctly rounded output. -/
theorem correct {A G : Nat} (valid : DirectGrid.Valid A) (exactG : rn ↑G = ↑G)
    (lower : (2^25-5)^2*2^25 ≤ 4*A*G*G) (upper : 4*A*G*G ≤ (2^25+5)^2*2^25) :
    ∃ k : Nat, rn (prefinal A G) = ↑(k*2^156 : Nat) ∧ 2^23 ≤ k ∧ k ≤ 2^24 ∧
      DirectGrid.Correct A ↑(2*k : Nat) :=
  correct_of_lt valid exactG (by unfold threshold; omega) (by unfold threshold; omega)

end AsIf.DirectHalley
