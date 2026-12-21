import Init.Grind.Ordered.Rat

/-!
Squared residuals of two reciprocal square root refinements.

The error analysis uses rationals. Each rounding hypothesis is local to the
indicated operation. It preserves exact zero and requires a relative
error bound whenever the exact value is nonzero. The second step uses
the exact square residual. The last multiply-add is observed *before* rounding.

`prefinal` and `prefinal14` cover the shifted first step. `prefinal_up`
covers an unshifted first step followed by a quadratic correction.
`separating_midpoint` transfers the bounds to any intervening midpoint.
`seed_iff` and `midpoint_gap_iff` convert the hypotheses and the filter
to integer arithmetic. The instruction-level rounding obligations remain separate.
-/

namespace AsIf.RootError

/-- Unit roundoff for binary32 nearest rounding. -/
def U : Rat := 1 / 2^24

/-- A local relative-error model, including exact zero. -/
def relative (ideal rounded : Rat) : Prop :=
  ∃ δ : Rat, -U ≤ δ ∧ δ ≤ U ∧ rounded = ideal * (1 + δ)

/-- A local model for a directed rounding. Only the magnitude of the
relative error is used, so either direction is allowed. -/
def relativeUp (ideal rounded : Rat) : Prop :=
  ∃ δ : Rat, -(2*U) ≤ δ ∧ δ ≤ 2*U ∧ rounded = ideal * (1 + δ)

/-- The Newton correction for an exact square. -/
def residual (x y : Rat) : Rat := (1 - x*y*y) / 2

private def Within (a A : Rat) : Prop := -A ≤ a ∧ a ≤ A

namespace Within

variable {a b A B : Rat}

private theorem nonneg (h : Within a A) : 0 ≤ A := by unfold Within at h; grind

private theorem const (h : 0 ≤ a) : Within a a := by unfold Within; grind

private theorem relax (ha : Within a A) (h : A ≤ B) : Within a B :=
  ⟨Rat.le_trans (Rat.neg_le_neg h) ha.1, Rat.le_trans ha.2 h⟩

private theorem strict (ha : Within a A) (h : A < B) : -B < a ∧ a < B := by
  unfold Within at ha
  grind

private theorem neg (ha : Within a A) : Within (-a) A :=
  ⟨Rat.neg_le_neg ha.2, Rat.neg_le_iff.mpr ha.1⟩

private theorem add (ha : Within a A) (hb : Within b B) : Within (a+b) (A+B) := by
  unfold Within at *
  grind

private theorem sub (ha : Within a A) (hb : Within b B) : Within (a-b) (A+B) := by
  rw [Rat.sub_eq_add_neg]
  exact ha.add hb.neg

private theorem scale (ha : Within a A) (hb : 0 ≤ b) : Within (a*b) (A*b) := by
  refine ⟨?_, Rat.mul_le_mul_of_nonneg_right ha.2 hb⟩
  rw [← Rat.neg_mul]
  exact Rat.mul_le_mul_of_nonneg_right ha.1 hb

private theorem mul (ha : Within a A) (hb : Within b B) : Within (a*b) (A*B) := by
  rcases Rat.nonneg_total b with pos | neg
  · exact (ha.scale pos).relax (Rat.mul_le_mul_of_nonneg_left hb.2 ha.nonneg)
  · have h := (ha.scale neg).relax (Rat.mul_le_mul_of_nonneg_left hb.neg.2 ha.nonneg)
    rw [Rat.mul_neg] at h
    simpa only [Rat.neg_neg] using h.neg

private theorem round {y : Rat} (ha : Within a A) (hy : relative a y) : Within (y-a) (A*U) := by
  obtain ⟨δ, lo, hi, rfl⟩ := hy
  rw [show a * (1+δ) - a = a * δ by grind]
  exact ha.mul ⟨lo, hi⟩

end Within

private theorem one : Within 1 1 := Within.const (by decide)
private theorem two : Within 2 2 := Within.const (by decide)
private theorem three : Within 3 3 := Within.const (by decide)
private theorem half : Within (1/2) (1/2) := Within.const (by decide +kernel)
private theorem unit : Within U U := Within.const (by decide +kernel)

/-- Error envelope after one update with an additive perturbation to
the Newton correction. The linear term in the residual cancels. -/
private def envelope (R F : Rat) : Rat :=
  (3+2*R)*R*R + (1+2*R)*(2+2*R+F)*F

private theorem step {x y f R F : Rat}
    (hr : Within (residual x y) R) (hf : Within f F) :
    let p := y + y * (residual x y + f)
    Within (x*p*p-1) (envelope R F) := by
  intro p
  let r := residual x y
  have prod : x*y*y = 1-2*r := by unfold r residual; grind
  have eq : x*p*p-1 = -((3+2*r)*r*r) + (1-2*r)*(2+2*r+f)*f := by
    unfold p
    grind
  rw [eq]
  have h₂ := two.mul hr
  exact ((((three.add h₂).mul hr).mul hr).neg).add
      (((one.sub h₂).mul ((two.add h₂).add hf)).mul hf)

/-- Bound the weighted rounding error directly. Keeping x/2 attached
to the square avoids a spurious factor of four from maximizing x and
the squared seed independently. -/
private theorem weighted {h a b A : Rat}
    (ha : Within (h*a) A) (hb : relative a b) : Within (h*(b-a)) (A*U) := by
  obtain ⟨δ, lo, hi, rfl⟩ := hb
  rw [show h * (a * (1+δ) - a) = h*a*δ by grind]
  exact ha.mul ⟨lo, hi⟩

/-- If |x·l/2 - c| ≤ B and |x·l/2| ≤ 5U/2, the absolute error in d
includes the scaled rounding of g²−l and the rounding of d itself. -/
private def dError (R B : Rat) : Rat :=
  let E := B + (1/2 + R + 5/2*U)*U
  (E + R)*U + E

private theorem first_correction {x g l c a d R B : Rat}
    (bias : Within (x/2*l - c) B) (factor : Within (x/2*l) (5/2*U))
    (hg : Within (residual x g) R)
    (ha : relative (g*g - l) a) (hd : relative (1/2 - c - x/2*a) d) :
    Within (d - residual x g) (dError R B) := by
  have sq : x/2*(g*g - l) = 1/2 - residual x g - x/2*l := by
    unfold residual
    grind
  have w := (half.sub hg).sub factor
  rw [← sq] at w
  let D := 1/2 - c - x/2*a
  have diff : D - residual x g = (x/2*l - c) - x/2*(a - (g*g - l)) := by
    unfold D residual
    grind
  have hdiff := bias.sub (weighted w ha)
  rw [← diff] at hdiff
  have hD := hdiff.add hg
  rw [Rat.sub_add_cancel] at hD
  rw [show d - residual x g = d - D + (D - residual x g) by grind]
  exact (hD.round hd).add hdiff

/-- Absorb the final rounding of g+g·d into the perturbation of d.
This retains the cancellation of the linear term in the seed error. -/
private def updateError (R B : Rat) : Rat :=
  dError R B + (1 + (dError R B + R))*U

private theorem first {x g l c a d y R B : Rat}
    (bias : Within (x/2*l - c) B) (factor : Within (x/2*l) (5/2*U))
    (hg : Within (residual x g) R)
    (ha : relative (g*g - l) a) (hd : relative (1/2 - c - x/2*a) d)
    (hy : relative (g + g*d) y) :
    Within d (dError R B + R) ∧
    Within (residual x y) (envelope R (updateError R B) * (1/2)) := by
  have corr := first_correction bias factor hg ha hd
  have delta := corr.add hg
  rw [Rat.sub_add_cancel] at delta
  refine ⟨delta, ?_⟩
  obtain ⟨δ, lo, hi, rfl⟩ := hy
  let f := (d - residual x g) + (1+d)*δ
  have hf : Within f (updateError R B) := corr.add ((one.add delta).mul ⟨lo, hi⟩)
  have eq : (g + g*d)*(1+δ) = g + g*(residual x g + f) := by unfold f; grind
  rw [eq]
  have h := (step hg hf).neg.mul half
  rw [Rat.neg_sub] at h
  simpa only [residual, Rat.div_def, Rat.one_mul] using h

private theorem shifted_first {x g L a d y R : Rat}
    (hx : 1 ≤ x) (hx' : x < 4) (hl : 1 ≤ L) (hl' : L ≤ 5/4)
    (hg : Within (residual x g) R)
    (ha : relative (g*g - L*U) a) (hd : relative (1/2 - 3*U/2 - x/2*a) d)
    (hy : relative (g + g*d) y) :
    Within d (dError R U + R) ∧
    Within (residual x y) (envelope R (updateError R U) * (1/2)) := by
  have hlo := Rat.mul_le_mul_of_nonneg_right hx (show 0 ≤ L by grind)
  have hhi := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hx') (show 0 ≤ L by grind)
  have factor : Within (x/2*(L*U)) (5/2*U) := by
    rw [← Rat.mul_assoc]
    exact Within.mul (by unfold Within; grind) unit
  have bias : Within (x/2*(L*U) - 3*U/2) U := by
    rw [show x/2*(L*U) - 3*U/2 = (x/2*L - 3/2)*U by grind]
    have h : Within (x/2*L - 3/2) 1 := by unfold Within; grind
    simpa only [Rat.one_mul] using h.mul unit
  exact first bias factor hg ha hd hy

private theorem unshifted_first {x g a d y R : Rat}
    (hg : Within (residual x g) R)
    (ha : relative (g*g) a) (hd : relative (1/2 - x/2*a) d)
    (hy : relative (g + g*d) y) :
    Within d (dError R 0 + R) ∧
    Within (residual x y) (envelope R (updateError R 0) * (1/2)) := by
  have bias : Within (x/2*0 - 0) 0 := by unfold Within; grind
  have factor : Within (x/2*0) (5/2*U) := by
    rw [Rat.mul_zero]
    unfold Within
    decide +kernel
  rw [show g*g = g*g - 0 by grind] at ha
  rw [show (1/2 : Rat) = 1/2 - 0 by grind] at hd
  exact first bias factor hg ha hd hy

/-- The rounding error in t and its contribution to the corrected r. -/
private def compensated (R : Rat) : Rat :=
  let T := (R + (1/2 + R)*U)*U
  T + (R + T)*U

private theorem correction {x y s t r R : Rat}
    (hy : Within (residual x y) R)
    (hs : relative (y*y) s) (ht : relative (1/2 - x/2*s) t)
    (hr : relative (t - x/2*(y*y-s)) r) :
    Within (r - residual x y) (compensated R) := by
  have sq : x/2*(y*y) = 1/2 - residual x y := by unfold residual; grind
  have w := half.sub hy
  rw [← sq] at w
  have ws := weighted w hs
  let T := 1/2 - x/2*s
  let B := t - x/2*(y*y-s)
  have eqT : T = residual x y - x/2*(s - y*y) := by unfold T residual; grind
  have eqB : B = residual x y + (t - T) := by unfold B T residual; grind
  have hT := hy.sub ws
  rw [← eqT] at hT
  have err := hT.round ht
  have hB := hy.add err
  rw [← eqB] at hB
  rw [show r - residual x y = (t-T) + (r-B) by grind]
  exact err.add (hB.round hr)

/-- The compensated multiply-add is left unrounded. -/
private theorem second {x y s t r R : Rat}
    (hy : Within (residual x y) R)
    (hs : relative (y*y) s) (ht : relative (1/2 - x/2*s) t)
    (hr : relative (t - x/2*(y*y-s)) r) :
    let p := y + y*r
    Within (x*p*p-1) (envelope R (compensated R)) := by
  have h := step hy (correction hy hs ht hr)
  rw [show residual x y + (r-residual x y) = r by grind] at h
  exact h

private theorem update_pos {g d D : Rat} (hg : 0 < g) (hd : Within d D) (bound : D < 1) :
    0 < g + g*d := by
  have := hd.strict bound
  rw [show g + g*d = g*(1+d) by grind]
  exact Rat.mul_pos hg (by grind)

private theorem rounded_pos {a y : Rat} (ha : 0 < a) (hy : relative a y) : 0 < y := by
  obtain ⟨δ, lo, hi, rfl⟩ := hy
  have u : U < 1 := by decide +kernel
  exact Rat.mul_pos ha (by grind)

section Shifted

variable {x g L a d y s t r : Rat}
    (hx : 1 ≤ x) (hx' : x < 4) (hl : 1 ≤ L) (hl' : L ≤ 5/4)
    (hlo : (1-1/2^12)^2 ≤ x*g*g) (hhi : x*g*g ≤ (1+1/2^12)^2)
    (ha : relative (g*g - L*U) a) (hd : relative (1/2 - 3*U/2 - x/2*a) d)
    (hy : relative (g + g*d) y) (hs : relative (y*y) s)
    (ht : relative (1/2 - x/2*s) t) (hr : relative (t - x/2*(y*y-s)) r)

include hx hx' hl hl' hlo hhi ha hd hy

/-- The first step preserves positive seeds and bounds the residual.
The shift interval includes both endpoints. -/
theorem shifted_state :
    (0 < g → 0 < y) ∧ -(401/100*U) ≤ residual x y ∧ residual x y ≤ 401/100*U := by
  have seed : Within (residual x g) (4097*U) := by
    unfold Within residual U
    grind
  have ⟨delta, h₁⟩ := shifted_first hx hx' hl hl' seed ha hd hy
  exact ⟨fun hg => rounded_pos (update_pos hg delta (by decide +kernel)) hy,
    h₁.relax (B := 401/100*U) (by decide +kernel)⟩

include hs ht hr

/-- A seed within 2⁻¹² of the real reciprocal square root in relative
error suffices for this *squared* error bound. The squared seed
conditions alone allow either sign. -/
theorem prefinal :
    let p := y + y*r
    (-(66*U^2) < x*p*p-1 ∧ x*p*p-1 < 66*U^2) := by
  have h := shifted_state hx hx' hl hl' hlo hhi ha hd hy
  exact (second (R := 401/100*U) h.2 hs ht hr).strict (by decide +kernel)

/-- The shifted graph has positive prefinal result for a positive seed. -/
theorem prefinal_pos (hg : 0 < g) : 0 < y + y*r := by
  have h := shifted_state hx hx' hl hl' hlo hhi ha hd hy
  have hy' : Within (residual x y) (401/100*U) := h.2
  have mag := (correction hy' hs ht hr).add hy'
  rw [Rat.sub_add_cancel] at mag
  exact update_pos (h.1 hg) mag (by decide +kernel)

end Shifted

/-- With a 2⁻¹⁴ seed the same graph has a tighter midpoint filter. -/
theorem prefinal14 {x g L a d y s t r : Rat}
    (hx : 1 ≤ x) (hx' : x < 4) (hl : 1 ≤ L) (hl' : L ≤ 5/4)
    (hlo : (1-1/2^14)^2 ≤ x*g*g) (hhi : x*g*g ≤ (1+1/2^14)^2)
    (ha : relative (g*g - L*U) a) (hd : relative (1/2 - 3*U/2 - x/2*a) d)
    (hy : relative (g + g*d) y) (hs : relative (y*y) s)
    (ht : relative (1/2 - x/2*s) t) (hr : relative (t - x/2*(y*y-s)) r) :
    let p := y + y*r
    (-(32*U^2) < x*p*p-1 ∧ x*p*p-1 < 32*U^2) := by
  have seed : Within (residual x g) (1025*U) := by
    unfold Within residual U
    grind
  have ⟨_, h₁⟩ := shifted_first hx hx' hl hl' seed ha hd hy
  have h₂ := second (h₁.relax (B := 13/5*U) (by decide +kernel)) hs ht hr
  exact h₂.strict (by decide +kernel)

/-- The extra quadratic correction can be rounded with twice the local
relative error. Factor r²−R² before applying the error bound on r−R. -/
private theorem quadratic_error {x y s t r u : Rat}
    (hy : Within (residual x y) (4*U))
    (hs : relative (y*y) s) (ht : relative (1/2 - x/2*s) t)
    (hr : relative (t - x/2*(y*y-s)) r) (hu : relativeUp (r + r*r) u) :
    Within (u - (residual x y + residual x y * residual x y)) (83/5*U^2) := by
  let R := residual x y
  have diff := correction hy hs ht hr
  have mag := diff.add hy
  rw [Rat.sub_add_cancel] at mag
  obtain ⟨δ, lo, hi, rfl⟩ := hu
  have eq : (r + r*r)*(1+δ) - (R + R*R) =
      (r-R) + (r-R)*(r+R) + (r + r*r)*δ := by grind
  rw [eq]
  have err := diff.add (diff.mul (mag.add hy))
  exact (err.add ((mag.add (mag.mul mag)).mul ⟨lo, hi⟩)).relax (by decide +kernel)

/-- The ideal update uses R+R². Its squared error is
−R²(1+4R+3R²+2R³) before perturbing the correction. -/
private theorem quadratic_step {x y u : Rat}
    (hy : Within (residual x y) (4*U))
    (hf : Within (u - (residual x y + residual x y * residual x y)) (83/5*U^2)) :
    let p := y + y*u
    (-(50*U^2) < x*p*p-1 ∧ x*p*p-1 < 50*U^2) := by
  intro p
  let R := residual x y
  let f := u - (R + R*R)
  have prod : x*y*y = 1 - 2*R := by unfold R residual; grind
  have eq : x*p*p-1 = -((1 + R*(4 + R*(3 + 2*R)))*R*R) +
      (1-2*R)*(2 + 2*(R + R*R) + f)*f := by
    unfold p f
    grind
  rw [eq]
  have four : Within 4 4 := Within.const (by decide)
  have base := one.add (hy.mul (four.add (hy.mul (three.add (two.mul hy)))))
  have pert := (two.add (two.mul (hy.add (hy.mul hy)))).add hf
  have err := ((base.mul hy).mul hy).neg.add (((one.sub (two.mul hy)).mul pert).mul hf)
  exact err.strict (by decide +kernel)

section Unshifted

variable {x g a d y s t r u : Rat}
    (hlo : (1-5043*U)^2 ≤ x*g*g) (hhi : x*g*g ≤ (1+5043*U)^2)
    (ha : relative (g*g) a) (hd : relative (1/2 - x/2*a) d)
    (hy : relative (g + g*d) y) (hs : relative (y*y) s)
    (ht : relative (1/2 - x/2*s) t) (hr : relative (t - x/2*(y*y-s)) r)
    (hu : relativeUp (r + r*r) u)

include hlo hhi ha hd hy

/-- The unshifted first step reduces the squared seed uncertainty to
a residual of at most 3.8U in magnitude. -/
theorem unshifted_state :
    (0 < g → 0 < y) ∧ -(19/5*U) ≤ residual x y ∧ residual x y ≤ 19/5*U := by
  have seed : Within (residual x g) (5044*U) := by
    unfold U at hlo hhi
    unfold Within residual U
    grind
  have ⟨delta, h₁⟩ := unshifted_first seed ha hd hy
  exact ⟨fun hg => rounded_pos (update_pos hg delta (by decide +kernel)) hy,
    h₁.relax (B := 19/5*U) (by decide +kernel)⟩

/-- The squared interval checked by the exact seed replay. -/
theorem unshifted_interval : (1-4*U)^2 ≤ x*y*y ∧ x*y*y ≤ (1+4*U)^2 := by
  have h := (unshifted_state hlo hhi ha hd hy).2
  unfold residual U at h
  unfold U
  grind

include hs ht hr hu

/-- Unshifted first step, then an extra directed rounding of r+r².
The two squared seed inequalities express a relative radius of 5043U.
No separate input range is needed for the algebra in this graph. -/
theorem prefinal_up :
    let p := y + y*u
    (-(50*U^2) < x*p*p-1 ∧ x*p*p-1 < 50*U^2) := by
  have h : Within (residual x y) (19/5*U) := (unshifted_state hlo hhi ha hd hy).2
  have h₂ := h.relax (B := 4*U) (by decide +kernel)
  exact quadratic_step h₂ (quadratic_error h₂ hs ht hr hu)

/-- The unshifted graph also preserves positivity through its last update. -/
theorem prefinal_up_pos (hg : 0 < g) : 0 < y + y*u := by
  have h := unshifted_state hlo hhi ha hd hy
  have h₁ : Within (residual x y) (19/5*U) := h.2
  have h₂ := h₁.relax (B := 4*U) (by decide +kernel)
  have mag := (quadratic_error h₂ hs ht hr hu).add (h₂.add (h₂.mul h₂))
  rw [Rat.sub_add_cancel] at mag
  exact update_pos (h.1 hg) mag (by decide +kernel)

end Unshifted

private theorem monotone {x p m : Rat} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpm : p ≤ m) :
    x*p*p ≤ x*m*m :=
  Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hpm hx) hp)
    (Rat.mul_le_mul_of_nonneg_left hpm (Rat.mul_nonneg hx (Rat.le_trans hp hpm)))

/-- Any nonnegative midpoint between p and the exact reciprocal square
root inherits the squared error bound, including p itself at a tie. -/
theorem separating_midpoint {x p m B : Rat} (hx : 0 ≤ x) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (he : -B < x*p*p-1 ∧ x*p*p-1 < B)
    (hsep : (p ≤ m ∧ x*m*m ≤ 1) ∨ (m ≤ p ∧ 1 ≤ x*m*m)) :
    -B < x*m*m-1 ∧ x*m*m-1 < B := by
  rcases hsep with ⟨hpm, _⟩ | ⟨hmp, _⟩
  · have := monotone hx hp hpm
    grind
  · have := monotone hx hm hmp
    grind

/-- Exact integer form of the seed condition used by the replay.
Both x and g use units of 2⁻²⁵, so the product has denominator 2⁷⁵. -/
theorem seed_iff (X G B : Nat) (hB : B ≤ 2^24) :
    let x := (X : Rat) / 2^25
    let g := (G : Rat) / 2^25
    ((1-(B : Rat)*U)^2 ≤ x*g*g ∧ x*g*g ≤ (1+(B : Rat)*U)^2) ↔
      (2^24-B)^2 * 4 * 2^25 ≤ G*G*X ∧ G*G*X ≤ (2^24+B)^2 * 4 * 2^25 := by
  intro x g
  have diff : ((2^24-B : Nat) : Rat) = (2^24 : Rat) - B := by
    have h := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel hB)
    simp only [Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat] at h
    grind
  rw [← Rat.natCast_le_natCast, ← Rat.natCast_le_natCast]
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, diff]
  unfold x g U
  grind

/-- Convert the rational midpoint filter to the integer gap test. For
the reduced binary32 input A·2⁻²³, use i = 2j±1 for midpoints next to
j·2⁻²⁴ that lie inside [1/2,1]. This uses only the inward midpoint at
each endpoint. At K = 75 the threshold is 150·2²⁴. -/
theorem midpoint_gap_iff (A i K : Nat) :
    let x := (A : Rat) / 2^23
    let m := (i : Rat) / 2^25
    (-((K : Rat)*U^2) < x*m*m - 1 ∧ x*m*m - 1 < (K : Rat)*U^2) ↔
      (if A*i*i < 2^73 then 2^73 - A*i*i else A*i*i - 2^73) < 2*K*2^24 := by
  intro x m
  have gap : (if A*i*i < 2^73 then 2^73 - A*i*i else A*i*i - 2^73) < 2*K*2^24 ↔
      (2^73 < A*i*i + 2*K*2^24 ∧ A*i*i < 2^73 + 2*K*2^24) := by
    split <;> omega
  rw [gap, ← Rat.natCast_lt_natCast, ← Rat.natCast_lt_natCast]
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  unfold x m U
  grind

end AsIf.RootError
