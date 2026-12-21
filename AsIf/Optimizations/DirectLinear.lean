import AsIf.Optimizations.DirectCubic
import AsIf.Optimizations.DirectLate

/-!
The compensated linear reciprocal-square-root update in the Linear arm
of tests/colab/direct.cu. The input X and seed G have units of 2⁻²⁵.
The update is the last part of DirectCubic, starting directly at the
supplied seed. Each arithmetic operation rounds to nearest, ties to even.

For every binary32 seed within (5/2)·2⁻²⁴ relative error, the midpoint
cover leaves just nine exceptional reduced input and seed pairs. Each
returns one step too low. LinearIEEE transfers the classification to
the full input and output words.
-/

namespace AsIf.DirectLinear

open Round24 (rn)
open RootError (U Within half relative residual)
open DirectCubic (c12 lastArg)
open MidpointReplay (hits600 cover600)

/-- The last unrounded FMA in the 2⁻¹⁸⁰ units used by DirectLate.
The factor 2⁷⁹ is exact, including after nearest-even rounding. -/
def prefinal (A G : Nat) : Int := lastArg ↑(4*A : Nat) ↑G c12 * 2^79

/-- Subtracting the low product cancels the high-product rounding error.
The bias 5·2⁻⁵⁰ and the final correction rounding both contribute to
the perturbation of the exact Newton correction. -/
private theorem estimate {x g s t r u : Rat} (hg : 0 < g)
    (hR : Within (1-x*g*g) (6*U))
    (hs : relative (x*g) s) (ht : relative (1-s*g) t)
    (hr : relative (t-(x*g-s)*g) r)
    (hu : relative (1/2*r+5/2^50) u) :
    let p := g+g*u
    0 < p ∧ -(150*U^2) < x*p*p-1 ∧ x*p*p-1 < 150*U^2 := by
  have dt := (RootError.product_residual hR hs ht).1
  have B := hR.add dt
  rw [show 1-x*g*g+(t-(1-s*g)) = t-(x*g-s)*g by grind] at B
  have dr := dt.add (B.round hr)
  rw [show t-(1-s*g)+(r-(t-(x*g-s)*g)) = r-(1-x*g*g) by grind] at dr
  have mag := dr.add hR
  rw [Rat.sub_add_cancel] at mag
  have bias : Within (5/2^50) (5/2^50) := Within.const (by decide +kernel)
  have du := ((half.mul mag).add bias).round hu
  have err : Within (u-residual x g) (11*U^2) := by
    rw [show u-residual x g =
      u-(1/2*r+5/2^50)+(1/2*(r-(1-x*g*g))+5/2^50) by unfold residual; grind]
    exact (du.add ((half.mul dr).add bias)).relax (by decide +kernel)
  have h := half.mul hR
  rw [show 1/2*(1-x*g*g) = residual x g by unfold residual; grind] at h
  have update := err.add h
  rw [Rat.sub_add_cancel] at update
  have bound := RootError.step h err
  rw [show residual x g + (u-residual x g) = u by grind] at bound
  exact ⟨RootError.update_pos hg update (by decide +kernel), bound.strict (by decide +kernel)⟩

section Reduced

variable {A G : Nat} (valid : DirectGrid.Valid A) (exactG : rn ↑G = ↑G)
    (lower : (2^25-5)^2*2^25 ≤ 4*A*G*G) (upper : 4*A*G*G ≤ (2^25+5)^2*2^25)

include valid exactG lower upper

/-- The final FMA is evaluated exactly here. The bound on its
squared residual permits the same midpoint cover as the late update. -/
theorem prefinal_bound :
    let p := (prefinal A G : Rat)/2^180
    let x := (A : Rat)/2^23
    0 < p ∧ -(150*U^2) < x*p*p-1 ∧ x*p*p-1 < 150*U^2 := by
  let X : Int := ↑(4*A : Nat)
  have seed := DirectLate.seed lower upper
  have eq : (X : Rat)/2^25 = (A : Rat)/2^23 := by
    simp only [X, Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_ofNat]
    grind
  have eg : ((G : Int) : Rat)/2^25 = (G : Rat)/2^25 := by rw [Rat.intCast_natCast]
  have step := DirectCubic.biased_spec X G c12
  change relative (_ + (c12 : Rat)/2^71) _ at step
  rw [DirectCubic.c12_spec.2.2] at step
  rw [← eq, ← eg] at seed
  have b := estimate (by exact seed.1) (by exact seed.2)
    (DirectCubic.product_spec X G) (DirectCubic.residual_spec X G)
    (DirectCubic.correction_spec (DirectCubic.input_exact valid) exactG) step
  dsimp only at b
  rw [← DirectCubic.lastArg_spec] at b
  have scale : (prefinal A G : Rat)/2^180 = (lastArg X G c12 : Rat)/2^101 := by
    unfold prefinal X
    rw [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    grind
  rw [scale, ← eq]
  exact b

end Reduced

/-- Reduced pairs (A,G), with input A·2⁻²³ and seed G·2⁻²⁵.
The second seed at a given input need not have the same sign of error. -/
def exceptions : List (Nat × Nat) :=
  [(12200505,27823130), (12200505,27823124), (14346562,25657892),
   (33554428,16777215), (15544880,24649108), (15544880,24649102),
   (18079856,22855852), (18079856,22855846), (21422326,20997204)]

theorem exception_count : exceptions.length = 9 ∧ exceptions.Nodup := by decide +kernel

/-- Number of output steps below the correctly rounded reciprocal root. -/
def deficit (A G : Nat) : Nat := if (A,G) ∈ exceptions then 1 else 0

/-- Every entry is admissible and one step below the late correction. -/
theorem losses :
    exceptions.all (fun p =>
      let (A,G) := p
      decide (2^23 ≤ A ∧ A < 2^25 ∧ (2^24 ≤ A → 2 ∣ A) ∧ rn ↑G = ↑G ∧
        (2^25-5)^2*2^25 ≤ 4*A*G*G ∧ 4*A*G*G ≤ (2^25+5)^2*2^25 ∧
        rn (prefinal A G) + 2^156 = rn (DirectLate.prefinal A G))) = true := by
  decide +kernel

/-- Check every candidate in the late correction's seed window.
The nine listed exceptions are checked separately by losses. -/
private theorem replay :
    hits600.all (fun p =>
      (DirectLate.seeds p.1 (p.2/2)).all fun G =>
        decide ((p.2/2,G) ∈ exceptions ∨
          (↑(p.1*2^156 : Nat) < rn (prefinal (p.2/2) G) ↔
            (p.2/2)*(2*p.1+1)^2 < 2^73))) = true := by
  decide +kernel

section Classification

variable {A G : Nat} (valid : DirectGrid.Valid A) (exactG : rn ↑G = ↑G)
    (lower : (2^25-5)^2*2^25 ≤ 4*A*G*G) (upper : 4*A*G*G ≤ (2^25+5)^2*2^25)

include valid exactG lower upper

/-- Outside the table, every inward midpoint cut agrees with the
exact root. A separating midpoint must belong to the checked cover. -/
private theorem midpoint (good : (A,G) ∉ exceptions)
    {j : Nat} (hj : 2^23 ≤ j) (hj' : j < 2^24) :
    ↑(j*2^156 : Nat) < rn (prefinal A G) ↔ A*(2*j+1)^2 < 2^73 := by
  apply Classical.byContradiction
  intro bad
  have b := prefinal_bound valid exactG lower upper
  obtain ⟨start, stop, space⟩ := valid
  have hx := (DirectLate.input_range start stop).1
  have hm : 0 ≤ ((2*j+1 : Nat) : Rat)/2^25 := by
    have h : 0 ≤ ((2*j+1 : Nat) : Rat) := Rat.natCast_nonneg
    grind
  have gap := RootError.separating_midpoint (by grind : 0 ≤ (A : Rat)/2^23)
    (Rat.le_of_lt b.1) hm b.2 (DirectLate.separated hj hj' bad)
  have hit : (j,2*A) ∈ hits600 :=
    (MidpointReplay.Covers.binary32 150 cover600 A j).mpr
      ⟨hj, hj', start, stop, space, (RootError.midpoint_gap_iff A (2*j+1) 150).mp gap⟩
  have mem : G ∈ DirectLate.seeds j A := by
    have w := DirectLate.window hx (DirectLate.seed lower upper).2 gap
    rw [DirectLate.seeds, List.mem_filter, List.mem_map]
    exact ⟨⟨G-(2*j+1-6), List.mem_range.mpr (by omega), by omega⟩,
      decide_eq_true ⟨exactG,lower,upper⟩⟩
  have h := List.all_eq_true.mp replay _ hit
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  exact bad ((decide_eq_true_iff.mp (List.all_eq_true.mp h G mem)).resolve_left good)

/-- The rounded output k belongs to [2²³,2²⁴] in units of 2⁻²⁴.
Adding the tabulated deficit gives the exact reciprocal-root answer
at every midpoint, including ties in the final FMA. -/
theorem classify :
    ∃ k : Nat, rn (prefinal A G) = ↑(k*2^156 : Nat) ∧ 2^23 ≤ k ∧ k ≤ 2^24 ∧
      DirectGrid.Correct A ↑(2*(k+deficit A G) : Nat) := by
  have hx := DirectLate.input_range valid.1 valid.2.1
  have b := prefinal_bound valid exactG lower upper
  obtain ⟨k, eq, lo, hi⟩ := DirectLate.grid (DirectLate.inside hx.1 hx.2 b.1 b.2)
  refine ⟨k, eq, lo, hi, ?_⟩
  by_cases hit : (A,G) ∈ exceptions
  · obtain ⟨_, _, _, _, _, _, delta⟩ := decide_eq_true_iff.mp (List.all_eq_true.mp losses _ hit)
    obtain ⟨l, late, low, high, cuts⟩ :=
      DirectLate.correct_raw valid.1 valid.2.1 valid.2.2 exactG lower upper
    change rn (prefinal A G) + 2^156 = rn (DirectLate.prefinal A G) at delta
    rw [deficit, ite_eq_left hit, show k+1 = l by omega]
    refine ⟨l, low, high, rfl, fun j hj hj' => ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_two]
    exact cuts j hj hj'
  · rw [deficit, ite_eq_right hit, Nat.add_zero]
    refine ⟨k, lo, hi, rfl, fun j hj hj' => ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_two, ← midpoint valid exactG lower upper hit hj hj', eq]
    omega

end Classification

open DirectLate (InRange in_range in_range_scale small)

/-- Exact numerator of 1/2·r + 5·2⁻⁵⁰ in units of 2⁻⁷⁶. -/
def argument (A G : Nat) : Int := DirectCubic.correction ↑(4*A : Nat) ↑G + c12*2^5

/-- The common prefix scales as in DirectLate. In particular the
compensated residual r is unchanged in value. -/
theorem residual_scale (A G : Nat) {q : Int} (low : -75 ≤ q) (high : q ≤ 63) :
    (DirectLate.scaled A G q).r = DirectCubic.correction ↑(4*A : Nat) ↑G * 2^450 := by
  have h := DirectLate.evaluate_scale ↑(4*A : Nat) ↑G (150+2*q).toNat (150-q).toNat 150
    (by omega)
  unfold DirectLate.scaled
  rw [show 175 = 25+150 by decide, h]
  rfl

/-- The bias and the residual share a coarse grid in the reduced
coordinates. The last FMA stays close to the root before rounding.
These bounds rule out both underflow and overflow in the two final
operations at every allowed scale. -/
theorem tail_range {A G : Nat} {q : Int} (low : -75 ≤ q) (high : q ≤ 63)
    (valid : DirectGrid.Valid A) (exactG : rn ↑G = ↑G)
    (lower : (2^25-5)^2*2^25 ≤ 4*A*G*G) (upper : 4*A*G*G ≤ (2^25+5)^2*2^25)
    (hr : InRange (DirectLate.scaled A G q).r (-525)) :
    let u := argument A G * 2^979
    let p := prefinal A G * 2^(1050-q).toNat
    InRange u (-1055) ∧ InRange (rn u) (-1055) ∧
    InRange p (-1230) ∧ InRange (rn p) (-1230) := by
  rw [residual_scale A G low high, in_range_scale] at hr
  have mag : (DirectCubic.correction ↑(4*A : Nat) ↑G).natAbs < 2^203 := by
    rcases hr with z | ⟨_, lim⟩
    · rw [z]; decide
    · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have u : (argument A G).natAbs < 2^204 ∧ (rn (argument A G)).natAbs < 2^204 := by
    have := Round24.error (argument A G)
    unfold argument c12 at *
    omega
  have hx := DirectLate.input_range valid.1 valid.2.1
  have b := prefinal_bound valid exactG lower upper
  have pos := DirectLate.inside hx.1 hx.2 b.1 b.2
  have p : 2^178 ≤ prefinal A G ∧ prefinal A G < 2^181 := by
    rw [← Rat.intCast_le_intCast, ← Rat.intCast_lt_intCast]
    simp only [Rat.intCast_pow, Rat.intCast_ofNat]
    unfold U at pos
    grind
  have := Round24.error (prefinal A G)
  dsimp only
  rw [Round24.scale, Round24.scale, in_range_scale, in_range_scale, in_range_scale, in_range_scale]
  exact ⟨small u.1 (by decide) (by decide), small u.2 (by decide) (by decide),
    in_range (a := 178) (b := 181) (by omega) (by omega) (by omega) (by omega),
    in_range (a := 177) (b := 182) (by omega) (by omega) (by omega) (by omega)⟩

end AsIf.DirectLinear
