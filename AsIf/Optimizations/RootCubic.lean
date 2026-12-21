import AsIf.Optimizations.RootError

/-!
Error bounds for the cubic reciprocal square root refinement in
`asif_direct_seed12`. The two stages share a rounded product followed by
a fused subtraction. In the second stage the low part of the product
is assumed exact. The final multiply-add is observed before rounding.

The squared bounds require the local `relative` hypotheses only.
`cubic_adjacent` and `cubic_filter` also assume `nearestReduced` for
the rounded first update. Instruction semantics and the last rounding
decision at the retained midpoints remain separate obligations.
-/

namespace AsIf.RootError

/-- In both stages, keep the product rounding error weighted by the
second factor. The compensated stage needs just the first bound. -/
private theorem product_residual {x y s t R : Rat}
    (hy : Within (1-x*y*y) R) (hs : relative (x*y) s) (ht : relative (1-s*y) t) :
    let E := (1+R)*U
    let T := (R+E)*U
    Within (t-(1-s*y)) T ∧ Within (t-(1-x*y*y)) (T+E) := by
  have w := one.sub hy
  rw [show 1-(1-x*y*y) = y*(x*y) by grind] at w
  have ws := weighted w hs
  have h := hy.sub ws
  rw [show 1-x*y*y-y*(s-x*y) = 1-s*y by grind] at h
  have err := h.round ht
  refine ⟨err, ?_⟩
  rw [show t-(1-x*y*y) = t-(1-s*y)-y*(s-x*y) by grind]
  exact err.sub ws

private theorem three_eighths : Within (3/8) (3/8) := Within.const (by decide +kernel)

/-- Absorb the rounding of g·r₀ into r₀, keeping g factored out.
Bound the two perturbations of the ideal product separately. -/
private theorem cubic_correction {x g s₀ r₀ p q : Rat}
    (hR : Within (1-x*g*g) (12291*U))
    (hs₀ : relative (x*g) s₀) (hr₀ : relative (1-s₀*g) r₀)
    (hp : relative (1/2+3/8*r₀) p) (hq : relative (g*r₀) q) :
    let R := 1-x*g*g
    ∃ d, g+q*p = g+g*d ∧ Within (d-R*(1/2+3/8*R)) (5021/10000*U) := by
  intro R
  have err := (product_residual hR hs₀ hr₀).2
  have mag := err.add hR
  rw [Rat.sub_add_cancel] at mag
  have P := half.add (three_eighths.mul mag)
  have dp := P.round hp
  have mp := dp.add P
  rw [Rat.sub_add_cancel] at mp
  obtain ⟨δ, lo, hi, rfl⟩ := hq
  refine ⟨r₀*(1+δ)*p, by grind, ?_⟩
  have dr := err.add (mag.mul (show Within δ U from ⟨lo, hi⟩))
  have diff := (dr.mul mp).add (hR.mul (dp.add (three_eighths.mul err)))
  rw [show r₀*(1+δ)*p-R*(1/2+3/8*R) =
        (r₀-R+r₀*δ)*p+R*((p-(1/2+3/8*r₀))+3/8*(r₀-R)) by grind]
  exact diff.relax (by decide +kernel)

/-- The linear and quadratic terms in R cancel for the ideal update.
Keep the additive perturbation f separate from the cubic remainder. -/
private theorem cubic_step {x g d : Rat}
    (hR : Within (1-x*g*g) (12291*U))
    (hf : Within (d-(1-x*g*g)*(1/2+3/8*(1-x*g*g))) (5021/10000*U)) :
    let N := g+g*d
    (0 < g → 0 < N) ∧ -(101/100*U) < x*N*N-1 ∧ x*N*N-1 < 101/100*U := by
  intro N
  let R := 1-x*g*g
  let D := R*(1/2+3/8*R)
  let f := d-D
  have hD := hR.mul (half.add (three_eighths.mul hR))
  have mag := hf.add hD
  rw [Rat.sub_add_cancel] at mag
  refine ⟨fun hg => update_pos hg mag (by decide +kernel), ?_⟩
  have eq : x*N*N-1 =
      -((5/8+R*(15/64+R*(9/64)))*R*R*R) + (1-R)*(2+2*D+f)*f := by
    unfold N f D R
    grind
  rw [eq]
  have a : Within (5/8) (5/8) := Within.const (by decide +kernel)
  have b : Within (15/64) (15/64) := Within.const (by decide +kernel)
  have c : Within (9/64) (9/64) := Within.const (by decide +kernel)
  have coeff := a.add (hR.mul (b.add (hR.mul c)))
  have ideal := (((coeff.mul hR).mul hR).mul hR).neg
  have pert := ((one.sub hR).mul ((two.add (two.mul hD)).add hf)).mul hf
  exact (ideal.add pert).strict (by decide +kernel)

private theorem round_square {x N y : Rat}
    (hN : Within (x*N*N-1) (101/100*U)) (hy : relative N y) :
    -(4*U) < x*y*y-1 ∧ x*y*y-1 < 4*U := by
  obtain ⟨δ, lo, hi, rfl⟩ := hy
  have hd : Within δ U := ⟨lo, hi⟩
  have prod := hN.add one
  rw [Rat.sub_add_cancel] at prod
  rw [show x*(N*(1+δ))*(N*(1+δ))-1 = (x*N*N-1)+x*N*N*(2+δ)*δ by grind]
  exact (hN.add ((prod.mul (two.add hd)).mul hd)).strict (by decide +kernel)

/-- The exact low product x·y−s cancels the first product rounding.
The remaining perturbation includes the additive bias and its rounding. -/
private theorem biased_correction {x y s t r c u : Rat}
    (hy : Within (1-x*y*y) (4*U))
    (hs : relative (x*y) s) (ht : relative (1-s*y) t)
    (hr : relative (t-(x*y-s)*y) r) (hc : U^2 ≤ c) (hc' : c ≤ 3/2*U^2)
    (hu : relative (1/2*r+c) u) :
    Within (u-residual x y) (9*U^2) := by
  have err := (product_residual hy hs ht).1
  have B := hy.add err
  rw [show 1-x*y*y+(t-(1-s*y)) = t-(x*y-s)*y by grind] at B
  have dr := err.add (B.round hr)
  rw [show t-(1-s*y)+(r-(t-(x*y-s)*y)) = r-(1-x*y*y) by grind] at dr
  have mag := dr.add hy
  rw [Rat.sub_add_cancel] at mag
  have bias : Within c (3/2*U^2) := ⟨Rat.le_trans (by decide +kernel) hc, hc'⟩
  have du := ((half.mul mag).add bias).round hu
  rw [show u-residual x y = u-(1/2*r+c)+(1/2*(r-(1-x*y*y))+c) by unfold residual; grind]
  exact (du.add ((half.mul dr).add bias)).relax (by decide +kernel)

/-- For x ≥ 1 and v near the target, x·v is bounded below whether
v is above or below one. This avoids taking square roots in Rat. -/
private theorem factor_lower {x v : Rat} (hx : 1 ≤ x) (hv : 0 ≤ v)
    (he : 199/200 ≤ x*v*v) : 199/200 ≤ x*v := by
  rcases (Rat.le_total : v ≤ 1 ∨ 1 ≤ v) with low | high
  · have := Rat.mul_le_mul_of_nonneg_left low (Rat.mul_nonneg (by grind : 0 ≤ x) hv)
    grind
  · have := Rat.mul_le_mul_of_nonneg_right hx hv
    grind

/-- For any midpoint in the error filter, the exact input to the first
update rounding lies less than 0.51U away. -/
private theorem near_midpoint {x N m : Rat} (hx : 1 ≤ x) (hN : 0 ≤ N) (hm : 0 ≤ m)
    (h₁ : -(101/100*U) < x*N*N-1 ∧ x*N*N-1 < 101/100*U)
    (h₂ : -(75*U^2) < x*m*m-1 ∧ x*m*m-1 < 75*U^2) :
    -(51/100*U) < N-m ∧ N-m < 51/100*U := by
  unfold U at *
  have a := factor_lower hx hN (by grind)
  have b := factor_lower hx hm (by grind)
  have pos : 0 < x*N+x*m := by grind
  constructor <;> rw [← Rat.mul_lt_mul_left pos] <;> grind

/-- Facts about nearest binary32 rounding used at reduced midpoints.
The predecessor of 1/2 is 1/2−U/2. Above it all finite positive values
are multiples of U. Only comparisons with grid points in [1/2,1] are
required, and ties are allowed in either direction. -/
def nearestReduced (N y : Rat) : Prop :=
  (1/2-U/2 < y → ∃ k : Nat, y = (k : Rat)*U) ∧
  ∀ k : Nat, 2^23 ≤ k → k ≤ 2^24 → (N-y)^2 ≤ (N-(k : Rat)*U)^2

private theorem nearest_pair {j : Nat} {N y : Rat}
    (hj : 2^23 ≤ j) (hj' : j < 2^24) (hr : nearestReduced N y)
    (hd : let m := ((2*j+1 : Nat) : Rat)/2^25
          (-(51/100*U) < N-m ∧ N-m < 51/100*U)) :
    y = (j : Rat)*U ∨ y = ((j+1 : Nat) : Rat)*U := by
  have low := hr.2 j hj (Nat.le_of_lt hj')
  have high := hr.2 (j+1) (by omega) hj'
  have hjr := Rat.natCast_le_natCast.mpr hj
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, U]
    at hd high hjr
  unfold U at low
  have lo : (j : Rat)*U-U/2 < y := by
    unfold U
    apply Classical.byContradiction
    intro bad
    have h := Rat.mul_pos (show 0 < (j : Rat)*(1/2^24)-y by grind)
      (show 0 < 2*N-(j : Rat)*(1/2^24)-y by grind)
    grind
  have hi : y < ((j+1 : Nat) : Rat)*U+U/2 := by
    simp only [Rat.natCast_add, Rat.natCast_ofNat, U]
    apply Classical.byContradiction
    intro bad
    have h := Rat.mul_pos (show 0 < y-((j : Rat)+1)*(1/2^24) by grind)
      (show 0 < y+((j : Rat)+1)*(1/2^24)-2*N by grind)
    grind
  obtain ⟨k, rfl⟩ := hr.1 (by unfold U at lo ⊢; grind)
  have range : j < k+1 ∧ k < j+2 := by
    simp only [Rat.natCast_add, Rat.natCast_ofNat, U] at lo hi
    rw [← Rat.natCast_lt_natCast, ← Rat.natCast_lt_natCast]
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind
  have : k = j ∨ k = j+1 := by omega
  rcases this with rfl | rfl <;> simp

private theorem midpoint_nonneg (j : Nat) : 0 ≤ ((2*j+1 : Nat) : Rat)/2^25 := by
  have h : 0 ≤ ((2*j+1 : Nat) : Rat) := Rat.natCast_nonneg
  grind

section Cubic

variable {x g s₀ r₀ p q y s t r c u : Rat}
    (hlo : (1-6144*U)^2 ≤ x*g*g) (hhi : x*g*g ≤ (1+6144*U)^2)
    (hs₀ : relative (x*g) s₀) (hr₀ : relative (1-s₀*g) r₀)
    (hp : relative (1/2+3/8*r₀) p) (hq : relative (g*r₀) q)
    (hy : relative (g+q*p) y) (hs : relative (x*y) s) (ht : relative (1-s*y) t)
    (hr : relative (t-(x*y-s)*y) r) (hc : U^2 ≤ c) (hc' : c ≤ 3/2*U^2)
    (hu : relative (1/2*r+c) u)

include hlo hhi hs₀ hr₀ hp hq

/-- Squared error before the first update rounds. The relative seed
radius 6144U equals 1.5·2⁻¹². The algebra needs no input range. -/
theorem cubic_unrounded :
    let N := g+q*p
    (0 < g → 0 < N) ∧ -(101/100*U) < x*N*N-1 ∧ x*N*N-1 < 101/100*U := by
  have hR : Within (1-x*g*g) (12291*U) := by
    unfold U at hlo hhi
    unfold Within U
    grind
  obtain ⟨d, heq, hf⟩ := cubic_correction hR hs₀ hr₀ hp hq
  rw [heq]
  exact cubic_step hR hf

/-- The unrounded first update is within 0.51U of any nonnegative
midpoint passing the radius-75 filter, including either input binade. -/
theorem cubic_near {m : Rat} (hx : 1 ≤ x) (hg : 0 < g) (hm : 0 ≤ m)
    (hgap : -(75*U^2) < x*m*m-1 ∧ x*m*m-1 < 75*U^2) :
    -(51/100*U) < g+q*p-m ∧ g+q*p-m < 51/100*U := by
  have h := cubic_unrounded hlo hhi hs₀ hr₀ hp hq
  exact near_midpoint hx (Rat.le_of_lt (h.1 hg)) hm h.2 hgap

/-- At any reduced midpoint in the radius-75 filter, the first update
rounds to one of the two neighbors. This statement only needs the
first stage and the two nearest-rounding properties in `nearestReduced`. -/
theorem cubic_adjacent {j : Nat} (hx : 1 ≤ x) (hg : 0 < g)
    (hj : 2^23 ≤ j) (hj' : j < 2^24) (hnear : nearestReduced (g+q*p) y)
    (hgap : let m := ((2*j+1 : Nat) : Rat)/2^25
            (-(75*U^2) < x*m*m-1 ∧ x*m*m-1 < 75*U^2)) :
    y = (j : Rat)*U ∨ y = ((j+1 : Nat) : Rat)*U := by
  exact nearest_pair hj hj' hnear
    (cubic_near hlo hhi hs₀ hr₀ hp hq hx hg (midpoint_nonneg j) hgap)

include hy

/-- The first rounded update preserves positivity and has squared
error strictly below 4U. -/
theorem cubic_state :
    (0 < g → 0 < y) ∧ -(4*U) < x*y*y-1 ∧ x*y*y-1 < 4*U := by
  have h := cubic_unrounded hlo hhi hs₀ hr₀ hp hq
  exact ⟨fun hg => rounded_pos (h.1 hg) hy,
    round_square ⟨Rat.le_of_lt h.2.1, Rat.le_of_lt h.2.2⟩ hy⟩

include hs ht hr hc hc' hu

/-- Error and positivity before the final FMA rounds. Use the exact
low product in the fused subtraction. The bias interval is closed for
this bound, which alone does not decide the rounding at a close midpoint. -/
theorem cubic_prefinal :
    let z := y+y*u
    (0 < g → 0 < z) ∧ -(32*U^2) < x*z*z-1 ∧ x*z*z-1 < 32*U^2 := by
  have h := cubic_state hlo hhi hs₀ hr₀ hp hq hy
  have w : Within (x*y*y-1) (4*U) := ⟨Rat.le_of_lt h.2.1, Rat.le_of_lt h.2.2⟩
  have hR := w.neg
  rw [Rat.neg_sub] at hR
  have hhalf := half.mul hR
  rw [show 1/2*(1-x*y*y) = residual x y by unfold residual; grind] at hhalf
  have f := biased_correction hR hs ht hr hc hc' hu
  have mag := f.add hhalf
  rw [Rat.sub_add_cancel] at mag
  have bound := step hhalf f
  rw [show residual x y+(u-residual x y) = u by grind] at bound
  exact ⟨fun hg => update_pos (h.1 hg) mag (by decide +kernel), bound.strict (by decide +kernel)⟩

/-- Any nonnegative midpoint separating the exact target from the last
unrounded FMA, including a tie, inherits the same squared error bound. -/
theorem cubic_midpoint {m : Rat} (hx : 0 ≤ x) (hg : 0 < g) (hm : 0 ≤ m)
    (hsep : (y+y*u ≤ m ∧ x*m*m ≤ 1) ∨ (m ≤ y+y*u ∧ 1 ≤ x*m*m)) :
    -(32*U^2) < x*m*m-1 ∧ x*m*m-1 < 32*U^2 := by
  have h := cubic_prefinal hlo hhi hs₀ hr₀ hp hq hy hs ht hr hc hc' hu
  exact separating_midpoint hx (Rat.le_of_lt (h.1 hg)) hm h.2 hsep

/-- The integer filter for the reduced input A·2⁻²³. A separating
midpoint has a small integer gap, and the rounded first iterate is
one of its two neighbors. The remaining check can examine both choices
without enumerating seeds. -/
theorem cubic_filter {A j : Nat} (hx : x = (A : Rat)/2^23) (hA : 2^23 ≤ A)
    (hg : 0 < g) (hj : 2^23 ≤ j) (hj' : j < 2^24) (hnear : nearestReduced (g+q*p) y)
    (hsep : let m := ((2*j+1 : Nat) : Rat)/2^25
            (y+y*u ≤ m ∧ x*m*m ≤ 1) ∨ (m ≤ y+y*u ∧ 1 ≤ x*m*m)) :
    (y = (j : Rat)*U ∨ y = ((j+1 : Nat) : Rat)*U) ∧
    let v := A*(2*j+1)*(2*j+1)
    (if v < 2^73 then 2^73-v else v-2^73) < 2*32*2^24 := by
  have hx' : 1 ≤ x := by
    have h := Rat.natCast_le_natCast.mpr hA
    simp only [Rat.natCast_pow, Rat.natCast_ofNat] at h
    grind
  have hm := midpoint_nonneg j
  have h := cubic_midpoint hlo hhi hs₀ hr₀ hp hq hy hs ht hr hc hc' hu
    (by grind) hg hm hsep
  constructor
  · apply cubic_adjacent hlo hhi hs₀ hr₀ hp hq hx' hg hj hj' hnear
    unfold U at h ⊢
    grind
  · rw [hx] at h
    exact (midpoint_gap_iff A (2*j+1) 32).mp h

end Cubic
end AsIf.RootError
