import AsIf.MathCore.TanpiDiv
import AsIf.MathCore.AtanOps

/-!
The division of two pairs when the numerator may cancel: `X` only bounds it. `u` is about `2^-24`.
-/

namespace AsIf.Atan
open MathCore Real32 Model EFT.Lane Alg Tanpi

set_option exponentiation.threshold 500

variable {X : Rat}

/-- `Tanpi.step_near` for a divisor up to `2^45`. -/
theorem step_wide {ah al bh bl : W} {L : Rat} (f1 : finite ah) (f2 : finite al) (f3 : finite bh)
    (f4 : finite bl) (hx : Within (rv ah) X) (hl : Within (rv al) L) (L0 : 0 ≤ L) (LX : L ≤ X)
    (x0 : 1/2^70 ≤ X) (x1 : X ≤ 2^21) (hy : Within (rv bh) (2^45))
    (away : 1/2^40 ≤ rv bh ∨ rv bh ≤ -(1/2^40)) (lb : 2^24*(val bl).natAbs ≤ (val bh).natAbs) :
    let q := fdiv ah bh
    let p := asif_df_mul_f ⟨bh, bl⟩ q
    let r := asif_df_add ⟨ah, al⟩ ⟨fneg p.hi, fneg p.lo⟩
    finite q ∧ finite r.hi ∧ finite r.lo ∧
      Within (rv bh*rv q - rv ah) (1001/1000*u*X) ∧ Within (rv bl*rv q) (1001/1000*u*X) ∧
      Within (rv r.hi) (71/10*u*X + 101/100*L) ∧ Within (rv r.lo) (185/10*u^2*X + 61/10*u*L) ∧
      Within (rv r.hi + rv r.lo + (rv bh*rv q + rv bl*rv q) - (rv ah + rv al))
        (92/10*u^2*X + 201/100*u*L) := by
  dsimp only
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^79*(1/2^70) := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨g1, n1⟩ := quot_near f1 f3 hx hy (by grind) away
  generalize fdiv ah bh = q at *
  have prod : Within (rv bh*rv q) (X*(1+1/2^22)) := by unfold Within at *; constructor <;> grind
  have prodl : Within (rv bl*rv q) (X*(1+1/2^22)/2^24) := by
    have := thin_word lb (rv q) (B := X*(1+1/2^22)) (by rw [Rat.mul_comm]; exact prod)
    rwa [Rat.mul_comm] at this
  have m := mulf_near f3 f4 g1 prod prodl (by grind) (by grind)
  dsimp only at m
  generalize asif_df_mul_f ⟨bh, bl⟩ q = p at *
  obtain ⟨m1, m2, m3, m4, m5⟩ := m
  have nh : rv (fneg p.hi) = -rv p.hi := rv_neg _
  have nl : rv (fneg p.lo) = -rv p.lo := rv_neg _
  generalize rv bh*rv q = P at *
  generalize rv bl*rv q = Q at *
  have s := sum_near (Z := 602/100*u*X) (T := L + 102/100*u*X) f1 f2 (finite_neg m1) (finite_neg m2)
    (hx.mono (by grind)) (hl.mono (by grind))
    (by
      change Within (rv (fneg p.hi)) _
      rw [nh]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by
      change Within (rv (fneg p.lo)) _
      rw [nl]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by
      change Within (_ + rv (fneg p.hi)) _
      rw [nh]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by
      change Within (_ + rv (fneg p.lo)) _
      rw [nl]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind)
  change let r := asif_df_add ⟨ah, al⟩ ⟨fneg p.hi, fneg p.lo⟩
    finite r.hi ∧ finite r.lo ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo - (rv ah + rv al + rv (fneg p.hi) + rv (fneg p.lo))) _ at s
  dsimp only at s
  rw [nh, nl] at s
  generalize asif_df_add ⟨ah, al⟩ ⟨fneg p.hi, fneg p.lo⟩ = r at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  rw [hu] at *
  refine ⟨g1, s1, s2, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Within at * <;> constructor <;> grind

/-- The sum of three digits, each much smaller than the one before. -/
theorem join_near {q1 q2 q3 : W} {S T V : Rat} (f1 : finite q1) (f2 : finite q2) (f3 : finite q3)
    (h1 : Within (rv q1) S) (h2 : Within (rv q2) T) (h3 : Within (rv q3) V) (T0 : 0 ≤ T) (V0 : 0 ≤ V)
    (TS : T ≤ S/2^10) (VS : V ≤ S/2^20) (S0 : 1/2^70 ≤ S) (S1 : S ≤ 2^40) :
    let r := asif_df_add_f (asif_df_fast2sum q1 q2) q3
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi + rv r.lo - (rv q1 + rv q2 + rv q3))
      (u*T + 82/10*u^2*S) ∧ Within (rv r.lo) (1002/1000*u*S) := by
  have hu : u = 8388609 / 140737488355328 := rfl
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^79*(1/2^70) := by decide +kernel
  have r := fast_near (S := S + T) (T := T) f1 f2 (by unfold Within at *; constructor <;> grind) h2
    (by grind) (by grind) T0
  dsimp only [asif_df_add_f]
  dsimp only at r
  generalize asif_df_fast2sum q1 q2 = s at *
  obtain ⟨g1, g2, n1, n2, n3⟩ := r
  have r := two_near (S := S + 2*T + V + u*S + tiny) g1 f3
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
  dsimp only at r
  generalize asif_df_2sum s.hi q3 = t at *
  obtain ⟨k1, k2, k3, k4⟩ := r
  obtain ⟨m1, m2⟩ := add_near (B := 2004/1000*u*S) k2 g2
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fadd t.lo s.lo = d at *
  have r := fast_near (S := 10011/10000*S) (T := 2005/1000*u*S) k1 m1
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu]; grind) (by grind) (by rw [hu]; grind)
  dsimp only at r
  generalize asif_df_fast2sum t.hi d = r at *
  obtain ⟨w1, w2, w3, w4, w5⟩ := r
  refine ⟨w1, w2, ?_, ?_⟩ <;> rw [hu] at * <;> unfold Within at * <;> constructor <;> grind

theorem Within.scale {y x B : Rat} (y0 : 0 ≤ y) (h : Within x B) : Within (y*x) (y*B) := by
  have a := Rat.mul_le_mul_of_nonneg_left h.1 y0
  have b := Rat.mul_le_mul_of_nonneg_left h.2 y0
  constructor <;> grind

/-- `y*x ≤ y*B` for a positive `y`. -/
theorem Within.unscale {y x B Z : Rat} (y0 : 0 < y) (h : Within (y*x) B) (e : B = y*Z) : Within x Z := by
  subst e
  constructor <;> apply Rat.le_of_mul_le_mul_left _ y0
  · have := h.1; grind
  · exact h.2

/-- The quotient of a pair and a normalized pair that is at least 1. -/
theorem div_wide {a b : DF} {L : Rat} (f1 : finite a.hi) (f2 : finite a.lo) (f3 : finite b.hi)
    (f4 : finite b.lo) (hx : Within (rv a.hi) X) (hl : Within (rv a.lo) L) (L0 : 0 ≤ L)
    (LX : L ≤ X/2^15) (x0 : 1/2^20 ≤ X) (x1 : X ≤ 2^20) (hy : Within (rv b.hi) (2^45))
    (y1 : 1 ≤ rv b.hi) (lb : 2^24*(val b.lo).natAbs ≤ (val b.hi).natAbs) :
    let r := asif_df_div a b
    finite r.hi ∧ finite r.lo ∧ Within ((rv r.hi + rv r.lo)*(rv b.hi + rv b.lo) -
      (rv a.hi + rv a.lo)) (X*25/2^48 + 31/10*u*L) ∧
      Within (rv b.hi*rv r.lo) (101/100*u*X) := by
  obtain ⟨ah, al⟩ := a
  obtain ⟨bh, bl⟩ := b
  dsimp only at *
  have hu : u = 8388609 / 140737488355328 := rfl
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^79*(1/2^70) := by decide +kernel
  have away : 1/2^40 ≤ rv bh ∨ rv bh ≤ -(1/2^40) := .inl (by grind)
  have s := step_wide f1 f2 f3 f4 hx hl L0 (by grind) (by grind) (by grind) hy away lb
  dsimp only [asif_df_div]
  dsimp only at s
  generalize fdiv ah bh = q1 at *
  generalize asif_df_mul_f ⟨bh, bl⟩ q1 = p1 at *
  generalize asif_df_add ⟨ah, al⟩ ⟨fneg p1.hi, fneg p1.lo⟩ = r1 at *
  obtain ⟨g1, s1, s2, s3, s3', s4, s5, s6⟩ := s
  obtain ⟨R, hR⟩ : ∃ R, R = 71/10*u*X + 101/100*L := ⟨_, rfl⟩
  rw [← hR] at s4
  have s := step_wide (X := R) (L := 185/10*u^2*X + 61/10*u*L) s1 s2 f3 f4 s4 s5
    (by rw [hu]; grind) (by rw [hR, hu]; grind) (by rw [hR, hu]; grind) (by rw [hR, hu]; grind) hy away lb
  dsimp only at s
  change let q := fdiv r1.hi bh
    let p := asif_df_mul_f ⟨bh, bl⟩ q
    let r := asif_df_add r1 ⟨fneg p.hi, fneg p.lo⟩
    finite q ∧ finite r.hi ∧ finite r.lo ∧
      Within (rv bh*rv q - rv r1.hi) _ ∧ Within (rv bl*rv q) _ ∧
      Within (rv r.hi) _ ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo + (rv bh*rv q + rv bl*rv q) - (rv r1.hi + rv r1.lo)) _ at s
  dsimp only at s
  generalize fdiv r1.hi bh = q2 at *
  generalize asif_df_mul_f ⟨bh, bl⟩ q2 = p2 at *
  generalize asif_df_add r1 ⟨fneg p2.hi, fneg p2.lo⟩ = r2 at *
  obtain ⟨g2, t1', t2, t3, t3', t4, t5, t6⟩ := s
  obtain ⟨V, hV⟩ : ∃ V, V = 72/10*u*R + 19*u^2*X + 62/10*u*L := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR, hu]; grind
  have q := quot_near (X := V) t1' f3
    (t4.mono (by rw [hV, hu]; grind)) hy (by rw [hV, hR, hu]; grind) away
  generalize fdiv r2.hi bh = q3 at *
  obtain ⟨g3, n3⟩ := q
  have y0 : 0 < rv bh := by grind
  -- The bounds divided by the divisor.
  obtain ⟨S, hS⟩ : ∃ S, S = 1001/1000*X/rv bh := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1001/1000*R/rv bh := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 1001/1000*V/rv bh := ⟨_, rfl⟩
  have eS : 1001/1000*X = rv bh*S := by rw [hS]; grind
  have eT : 1001/1000*R = rv bh*T := by rw [hT]; grind
  have eU : 1001/1000*V = rv bh*U := by rw [hU]; grind
  have b1 := Within.unscale y0 (x := rv q1) (B := 1001/1000*X)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) eS
  have b2 := Within.unscale y0 (x := rv q2) (B := 1001/1000*R)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) eT
  have b3 := Within.unscale y0 (x := rv q3) (B := 1001/1000*V)
    (by rw [hu, hR, hV] at *; unfold Within at *; constructor <;> grind) eU
  have low : S*(1/2^20) ≥ U ∧ S*(1/2^10) ≥ T := by
    constructor <;> apply Rat.le_of_mul_le_mul_left _ y0
    · rw [show rv bh*(S*(1/2^20)) = 1001/1000*X*(1/2^20) by rw [eS]; grind, ← eU, hV, hR, hu]; grind
    · rw [show rv bh*(S*(1/2^10)) = 1001/1000*X*(1/2^10) by rw [eS]; grind, ← eT, hR, hu]; grind
  have S0 : 1/2^70 ≤ S := by
    apply Rat.le_of_mul_le_mul_left _ y0
    rw [← eS]; have := hy.2; grind
  have S1 : S ≤ 2^40 := by
    have : rv bh*S ≤ rv bh*2^40 := by rw [← eS]; grind
    exact Rat.le_of_mul_le_mul_left this y0
  have T0 : 0 ≤ T := by apply Rat.le_of_mul_le_mul_left _ y0; rw [← eT]; grind
  have U0 : 0 ≤ U := by apply Rat.le_of_mul_le_mul_left _ y0; rw [← eU, hV, hu]; grind
  have j := join_near g1 g2 g3 b1 b2 b3 T0 U0 (by grind) (by grind) S0 S1
  dsimp only at j
  generalize asif_df_add_f (asif_df_fast2sum q1 q2) q3 = r at *
  obtain ⟨d1, d2, d3, d4⟩ := j
  have d3 := Within.scale (Rat.le_of_lt y0) d3
  have d4 := Within.scale (Rat.le_of_lt y0) d4
  rw [show rv bh*(u*T + 82/10*u^2*S) = u*(rv bh*T) + 82/10*u^2*(rv bh*S) by grind, ← eT, ← eS] at d3
  rw [show rv bh*(1002/1000*u*S) = 1002/1000*u*(rv bh*S) by grind, ← eS] at d4
  refine ⟨d1, d2, ?_, d4.mono (by rw [hu]; grind)⟩
  -- The low word of the divisor times the rest of the quotient.
  have low : Within (((rv r.hi + rv r.lo) - (rv q1 + rv q2))*rv bl) (2*V/2^24) :=
    thin_word lb _ (by
      rw [show ((rv r.hi + rv r.lo) - (rv q1 + rv q2))*rv bh =
        rv bh*(rv r.hi + rv r.lo - (rv q1 + rv q2 + rv q3)) + rv bh*rv q3 by grind]
      rw [hV, hR, hu] at *; unfold Within at *; constructor <;> grind)
  have e : (rv r.hi + rv r.lo)*(rv bh + rv bl) = rv bh*(rv r.hi + rv r.lo - (rv q1 + rv q2 + rv q3)) +
      rv bh*rv q1 + rv bh*rv q2 + rv bh*rv q3 +
      ((rv r.hi + rv r.lo) - (rv q1 + rv q2))*rv bl + rv bl*rv q1 + rv bl*rv q2 := by grind
  rw [e]
  clear e s3' t3' s4 t4 s3 t3 hx x1 hy away lb hS hT hU eS eT eU b1 b2 b3 d4 S0 S1 T0 U0
  generalize ((rv r.hi + rv r.lo) - (rv q1 + rv q2))*rv bl = W at *
  generalize rv bh*(rv r.hi + rv r.lo - (rv q1 + rv q2 + rv q3)) = V' at *
  generalize rv bh*rv q1 = P1 at *
  generalize rv bh*rv q2 = P2 at *
  generalize rv bh*rv q3 = P3 at *
  generalize rv bl*rv q1 = Q1 at *
  generalize rv bl*rv q2 = Q2 at *
  rw [hV, hR, hu] at *
  unfold Within at *
  constructor <;> grind

end AsIf.Atan
