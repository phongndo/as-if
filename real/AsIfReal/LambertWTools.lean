import AsIfReal.Hypot1

/-!
The operations on pairs of words that `lambert_w0f` uses for corrections. Only their size matters
there, so the bounds are crude, but they hold for every sum that cancels, also to zero. All errors are
relative to a scale of the operands, and the scale is at least `2^-80`.
-/

namespace AsIfReal.LambertW
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {a b q : W} {r s : DF} {M P : ℝ}

/-- A pair on the scale `M`. -/
structure Fair (r : DF) (M : ℝ) : Prop where
  hi : finite r.hi
  lo : finite r.lo
  top : |real r.hi| ≤ M
  low : |real r.lo| ≤ 1/2^18 * M

theorem Fair.neg (h : Fair r M) : Fair ⟨fneg r.hi, fneg r.lo⟩ M :=
  ⟨finite_neg h.hi, finite_neg h.lo, by dsimp only; rw [real_neg, abs_neg]; exact h.top,
    by dsimp only; rw [real_neg, abs_neg]; exact h.low⟩

theorem dv_neg (r : DF) : dv ⟨fneg r.hi, fneg r.lo⟩ = -dv r := by
  unfold dv; dsimp only; rw [real_neg, real_neg]; ring

theorem Fair.mono (h : Fair r M) (le : M ≤ P) : Fair r P :=
  ⟨h.hi, h.lo, h.top.trans le, h.low.trans (by linarith)⟩

theorem Fair.nonneg (h : Fair r M) : 0 ≤ M := (abs_nonneg _).trans h.top

theorem Fair.size (h : Fair r M) : |dv r| ≤ (1 + 1/2^18) * M := by
  have := abs_add_le (real r.hi) (real r.lo)
  have := h.top; have := h.low
  unfold dv; linarith

theorem fair_of_ok (h : Ok r) (le : |real r.hi| ≤ M) : Fair r M :=
  ⟨h.hi, h.lo, le, by
    have := h.small
    have := abs_nonneg (real r.hi)
    linarith⟩

theorem Fair.add (hr : Fair r M) (hs : Fair s M) (h : M ≤ 2^90) :
    finite (asif_df_add r s).hi ∧ finite (asif_df_add r s).lo ∧
    |dv (asif_df_add r s) - (dv r + dv s)| ≤ 1/2^36 * M ∧
    |real (asif_df_add r s).lo| ≤ 1/2^22 * |dv r + dv s| + 1/2^36 * M :=
  add_crude hr.hi hr.lo hs.hi hs.lo hr.top hr.low hs.top hs.low h

/-- `asif_df_add_f` -/
theorem Fair.addw (hr : Fair r M) (hq : finite q) (qs : |real q| ≤ M) (h : M ≤ 2^90) :
    Fair (asif_df_add_f r q) (3*M) ∧ |dv (asif_df_add_f r q) - (dv r + real q)| ≤ 1/2^36 * M := by
  have M0 := hr.nonneg
  have r1 := hr.top; have r2 := hr.low
  obtain ⟨o, e⟩ := two_real hr.hi hq (by crunch)
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have Ss := o.small
  have Sh : |real S.hi| ≤ (2 + 1/2^20) * M := by
    have t := abs_add_le (dv S) (-real S.lo)
    rw [abs_neg, show dv S + -real S.lo = real S.hi by unfold dv; ring, e] at t
    have := abs_add_le (real r.hi) (real q)
    crunch
  have t1 := abs_add_le (real S.lo) (real r.lo)
  obtain ⟨f1, d1⟩ := add_real o.lo hr.lo (by crunch)
  have n1 := abs_near d1
  generalize fadd S.lo r.lo = L at *
  have l1 : |real L| ≤ 1/2^17 * M := by crunch
  obtain ⟨g1, g2, d2, h2, l2⟩ := fast_crude o.hi f1 (by crunch)
  have t2 := abs_add_le (real S.hi) (real L)
  generalize asif_df_fast2sum S.hi L = V at *
  refine ⟨⟨g1, g2, by crunch, by crunch⟩, ?_⟩
  have a1 := abs_add_le (dv V - (real S.hi + real L)) (real L - (real S.lo + real r.lo))
  rw [show dv V - (real S.hi + real L) + (real L - (real S.lo + real r.lo)) =
    dv V - (dv r + real q) by
      have : dv S = real S.hi + real S.lo := rfl
      have : dv r = real r.hi + real r.lo := rfl
      linarith] at a1
  crunch

/-- `asif_df_mul_f` -/
theorem Fair.mulw {R : ℝ} (hr : Fair r R) (hq : finite q) (h : R * |real q| ≤ P) (low : 1/2^100 ≤ P)
    (top : P ≤ 2^90) : Fair (asif_df_mul_f r q) ((1 + 1/2^15) * P) ∧
      |dv (asif_df_mul_f r q) - dv r * real q| ≤ 1/2^36 * P := by
  have q0 := abs_nonneg (real q)
  have p1 : |real r.hi * real q| ≤ P := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hr.top q0).trans h
  have p2 : |real r.lo * real q| ≤ 1/2^18 * P := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hr.low q0).trans ?_
    rw [mul_assoc]; gcongr
  obtain ⟨f1, f2, e1, e2, e3⟩ := prod_real hr.hi hq (by crunch)
  unfold asif_df_mul_f
  dsimp only
  generalize asif_df_2prod r.hi q = p at *
  have n2 := abs_near e2
  have t1 := abs_add_le (real r.lo * real q) (real p.lo)
  obtain ⟨g, d⟩ := fma_real hr.lo hq f2 (by crunch)
  have n := abs_near d
  generalize fmaf r.lo q p.lo = L at *
  have l1 : |real L| ≤ 1/2^17 * P := by crunch
  obtain ⟨g1, g2, d2, h2, l2⟩ := fast_crude f1 g (by crunch)
  have t2 := abs_add_le (real p.hi) (real L)
  generalize asif_df_fast2sum p.hi L = V at *
  refine ⟨⟨g1, g2, by crunch, by crunch⟩, ?_⟩
  have a1 := abs_add_le (dv V - (real p.hi + real L)) (real L - (real r.lo * real q + real p.lo))
  have a2 := abs_add_le (dv V - (real p.hi + real L) + (real L - (real r.lo * real q + real p.lo)))
    (dv p - real r.hi * real q)
  rw [show dv V - (real p.hi + real L) + (real L - (real r.lo * real q + real p.lo)) +
    (dv p - real r.hi * real q) = dv V - dv r * real q by unfold dv; ring] at a2
  crunch

/-- `asif_df_mul` -/
theorem Fair.mul {R : ℝ} (hr : Fair r R) (hs : Fair s M) (h : R * M ≤ P) (low : 1/2^100 ≤ P)
    (top : P ≤ 2^90) : Fair (asif_df_mul r s) ((1 + 1/2^15) * P) ∧
      |dv (asif_df_mul r s) - dv r * dv s| ≤ 1/2^34 * P := by
  have R0 := hr.nonneg
  have M0 := hs.nonneg
  have p1 : |real r.hi * real s.hi| ≤ P := by
    rw [abs_mul]; exact (mul_le_mul hr.top hs.top (abs_nonneg _) R0).trans h
  have p2 : |real r.lo * real s.hi| ≤ 1/2^18 * P := by
    rw [abs_mul]
    refine (mul_le_mul hr.low hs.top (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]; gcongr
  have p3 : |real r.hi * real s.lo| ≤ 1/2^18 * P := by
    rw [abs_mul]
    refine (mul_le_mul hr.top hs.low (abs_nonneg _) R0).trans ?_
    rw [mul_left_comm]; gcongr
  have p4 : |real r.lo * real s.lo| ≤ 1/2^36 * P := by
    rw [abs_mul]
    refine (mul_le_mul hr.low hs.low (abs_nonneg _) (by positivity)).trans ?_
    rw [show 1/2^18*R*(1/2^18*M) = 1/2^36*(R*M) by ring]; gcongr
  obtain ⟨f1, f2, e1, e2, e3⟩ := prod_real hr.hi hs.hi (by crunch)
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = p at *
  have n2 := abs_near e2
  have t1 := abs_add_le (real r.lo * real s.hi) (real p.lo)
  obtain ⟨g, d⟩ := fma_real hr.lo hs.hi f2 (by crunch)
  have n := abs_near d
  generalize fmaf r.lo s.hi p.lo = K at *
  have t3 := abs_add_le (real r.hi * real s.lo) (real K)
  obtain ⟨g', d'⟩ := fma_real hr.hi hs.lo g (by crunch)
  have n' := abs_near d'
  generalize fmaf r.hi s.lo K = L at *
  have l1 : |real L| ≤ 1/2^16 * P := by crunch
  obtain ⟨g1, g2, d2, h2, l2⟩ := fast_crude f1 g' (by crunch)
  have t2 := abs_add_le (real p.hi) (real L)
  generalize asif_df_fast2sum p.hi L = V at *
  refine ⟨⟨g1, g2, by crunch, by crunch⟩, ?_⟩
  have a1 := abs_add_le (dv V - (real p.hi + real L)) (real L - (real r.hi * real s.lo + real K))
  have a2 := abs_add_le (dv V - (real p.hi + real L) + (real L - (real r.hi * real s.lo + real K)))
    (real K - (real r.lo * real s.hi + real p.lo))
  have a3 := abs_add_le (dv V - (real p.hi + real L) + (real L - (real r.hi * real s.lo + real K)) +
    (real K - (real r.lo * real s.hi + real p.lo))) (dv p - real r.hi * real s.hi)
  have a4 := abs_sub (dv V - (real p.hi + real L) + (real L - (real r.hi * real s.lo + real K)) +
    (real K - (real r.lo * real s.hi + real p.lo)) + (dv p - real r.hi * real s.hi))
    (real r.lo * real s.lo)
  rw [show dv V - (real p.hi + real L) + (real L - (real r.hi * real s.lo + real K)) +
    (real K - (real r.lo * real s.hi + real p.lo)) + (dv p - real r.hi * real s.hi) -
      real r.lo * real s.lo = dv V - dv r * dv s by unfold dv; ring] at a4
  crunch

/-- A divisor: positive, and neither tiny nor large. -/
structure Base (b : DF) : Prop where
  hi : finite b.hi
  lo : finite b.lo
  least : 1/2^14 ≤ real b.hi
  most : real b.hi ≤ 2^10
  low : |real b.lo| ≤ 1/2^18 * real b.hi

theorem Base.fair {b : DF} (h : Base b) : Fair b (real b.hi) :=
  ⟨h.hi, h.lo, by rw [abs_of_pos (lt_of_lt_of_le (by positivity) h.least)], h.low⟩

/-- A quotient of words, multiplied by the divisor. -/
theorem Base.quotient {b : DF} (hb : Base b) (ha : finite a) (h : |real a| ≤ M) (low : 1/2^110 ≤ M)
    (top : M ≤ 2^60) : finite (fdiv a b.hi) ∧ |real b.hi * real (fdiv a b.hi) - real a| ≤ 1/2^23 * M ∧
      real b.hi * |real (fdiv a b.hi)| ≤ (1 + 1/2^23) * M := by
  have l := hb.least
  have m := hb.most
  have pos : 0 < real b.hi := lt_of_lt_of_le (by positivity) l
  have pb : |real b.hi| = real b.hi := abs_of_pos pos
  obtain ⟨f, e⟩ := div_real ha hb.hi (ne_of_gt pos) (by
    rw [pb]
    have : 1/2^14*(2:ℝ)^100 ≤ real b.hi*2^100 := by gcongr
    crunch)
  rw [pb, mul_add, ← mul_assoc, mul_comm (real b.hi) (1/2^24), mul_assoc] at e
  have n : real b.hi * |real (fdiv a b.hi)| = |real b.hi * real (fdiv a b.hi)| := by rw [abs_mul, pb]
  rw [n] at e ⊢
  have t := abs_near e
  have k : real b.hi*(1/2^150) ≤ 1/2^30 * M := by
    calc _ ≤ (2:ℝ)^10*(1/2^150) := by gcongr
      _ ≤ 1/2^30*(1/2^110) := by norm_num
      _ ≤ _ := by gcongr
  generalize real b.hi*(1/2^150) = u at *
  refine ⟨f, by crunch, by crunch⟩

set_option maxHeartbeats 2000000 in
/-- `asif_df_div` -/
theorem Base.div {b : DF} (hb : Base b) (ha : Fair r M) (low : 1/2^80 ≤ M) (top : M ≤ 2^60) :
    finite (asif_df_div r b).hi ∧ finite (asif_df_div r b).lo ∧
    |dv b * dv (asif_df_div r b) - dv r| ≤ 1/2^32 * M ∧
    Fair (asif_df_div r b) (4*(M/real b.hi)) := by
  have pos : 0 < real b.hi := lt_of_lt_of_le (by positivity) hb.least
  have pb : |real b.hi| = real b.hi := abs_of_pos pos
  have M0 := ha.nonneg
  have a1 := ha.top
  have a2 := ha.low
  unfold asif_df_div
  dsimp only
  -- The first quotient.
  obtain ⟨f1, e1, m1⟩ := hb.quotient ha.hi a1 (by crunch) top
  generalize fdiv r.hi b.hi = q1 at *
  obtain ⟨F1, d1⟩ := hb.fair.mulw f1 m1 (by crunch) (by crunch)
  generalize asif_df_mul_f b q1 = p1 at *
  have lowq1 : |real b.lo * real q1| ≤ 1/2^17 * M := by
    rw [abs_mul]
    calc _ ≤ 1/2^18*real b.hi*|real q1| := by have := hb.low; gcongr
      _ = 1/2^18*(real b.hi*|real q1|) := by ring
      _ ≤ 1/2^18*((1 + 1/2^23)*M) := by gcongr
      _ ≤ _ := by crunch
  have big : (1 + 1/2^15)*((1 + 1/2^23)*M) ≤ (1 + 1/2^14)*M := by
    have : (1 + 1/2^15)*(1 + 1/2^23) ≤ (1:ℝ) + 1/2^14 := by norm_num
    rw [← mul_assoc]; gcongr
  obtain ⟨g1, g2, d2, l2⟩ := (ha.mono (P := (1 + 1/2^14)*M) (by crunch)).add
    ((F1.mono big).neg) (by crunch)
  rw [dv_neg] at d2 l2
  generalize asif_df_add r ⟨fneg p1.hi, fneg p1.lo⟩ = r1 at *
  -- The remainder is small.
  have s1 : |dv r + -dv p1| ≤ 1/2^16 * (1 + 1/2^4) * M := by
    have t1 := abs_sub (real r.lo) (real b.lo * real q1)
    have t2 := abs_add_le (-(real b.hi * real q1 - real r.hi)) (real r.lo - real b.lo * real q1)
    have t3 := abs_sub (-(real b.hi * real q1 - real r.hi) + (real r.lo - real b.lo * real q1))
      (dv p1 - dv b * real q1)
    rw [abs_neg] at t2
    rw [show -(real b.hi * real q1 - real r.hi) + (real r.lo - real b.lo * real q1) -
      (dv p1 - dv b * real q1) = dv r + -dv p1 by unfold dv; ring] at t3
    crunch
  have s2 := abs_near d2
  have s3 : |real r1.hi| ≤ 1/2^16 * (1 + 1/2^3) * M := by
    have t := abs_add_le (dv r1) (-real r1.lo)
    rw [abs_neg, show dv r1 + -real r1.lo = real r1.hi by unfold dv; ring] at t
    crunch
  have s4 : |real r1.lo| ≤ 1/2^35 * M := by crunch
  -- The second quotient.
  obtain ⟨f2, e2, m2⟩ := hb.quotient g1 s3 (by crunch) (by crunch)
  generalize fdiv r1.hi b.hi = q2 at *
  obtain ⟨F2, d3⟩ := hb.fair.mulw f2 m2 (by crunch) (by crunch)
  generalize asif_df_mul_f b q2 = p2 at *
  have lowq2 : |real b.lo * real q2| ≤ 1/2^33 * M := by
    rw [abs_mul]
    calc _ ≤ 1/2^18*real b.hi*|real q2| := by have := hb.low; gcongr
      _ = 1/2^18*(real b.hi*|real q2|) := by ring
      _ ≤ 1/2^18*((1 + 1/2^23)*(1/2^16 * (1 + 1/2^3) * M)) := by gcongr
      _ ≤ _ := by crunch
  have big2 : (1 + 1/2^15)*((1 + 1/2^23)*(1/2^16 * (1 + 1/2^3) * M)) ≤ 1/2^15*M := by
    have : (1 + 1/2^15)*((1 + 1/2^23)*(1/2^16 * (1 + 1/2^3))) ≤ (1:ℝ)/2^15 := by norm_num
    calc _ = (1 + 1/2^15)*((1 + 1/2^23)*(1/2^16 * (1 + 1/2^3)))*M := by ring
      _ ≤ _ := by gcongr
  obtain ⟨h1, h2, d4, l4⟩ := (show Fair r1 (1/2^15*M) from ⟨g1, g2, by crunch, by crunch⟩).add
    ((F2.mono big2).neg) (by crunch)
  rw [dv_neg] at d4 l4
  generalize asif_df_add r1 ⟨fneg p2.hi, fneg p2.lo⟩ = r2 at *
  have s5 : |dv r1 + -dv p2| ≤ 1/2^32 * M := by
    have t1 := abs_sub (real r1.lo) (real b.lo * real q2)
    have t2 := abs_add_le (-(real b.hi * real q2 - real r1.hi)) (real r1.lo - real b.lo * real q2)
    have t3 := abs_sub (-(real b.hi * real q2 - real r1.hi) + (real r1.lo - real b.lo * real q2))
      (dv p2 - dv b * real q2)
    rw [abs_neg] at t2
    rw [show -(real b.hi * real q2 - real r1.hi) + (real r1.lo - real b.lo * real q2) -
      (dv p2 - dv b * real q2) = dv r1 + -dv p2 by unfold dv; ring] at t3
    crunch
  have s6 := abs_near d4
  have s7 : |real r2.hi| ≤ 1/2^20 * M := by
    have t := abs_add_le (dv r2) (-real r2.lo)
    rw [abs_neg, show dv r2 + -real r2.lo = real r2.hi by unfold dv; ring] at t
    crunch
  have s8 : |real r2.lo| ≤ 1/2^50 * M := by crunch
  -- The third quotient.
  obtain ⟨f3, e3, m3⟩ := hb.quotient h1 s7 (by crunch) (by crunch)
  generalize fdiv r2.hi b.hi = q3 at *
  have lowq3 : |real b.lo * real q3| ≤ 1/2^37 * M := by
    rw [abs_mul]
    calc _ ≤ 1/2^18*real b.hi*|real q3| := by have := hb.low; gcongr
      _ = 1/2^18*(real b.hi*|real q3|) := by ring
      _ ≤ 1/2^18*((1 + 1/2^23)*(1/2^20 * M)) := by gcongr
      _ ≤ _ := by crunch
  -- The scale of the quotient.
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = M/real b.hi := ⟨_, rfl⟩
  have BQ : real b.hi*Q = M := by rw [hQ]; field_simp
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have Qt : Q ≤ 2^74 := by
    rw [hQ, div_le_iff₀ pos]
    calc M ≤ 2^74*(1/2^14) := by crunch
      _ ≤ _ := by have := hb.least; gcongr
  have cancel {y c : ℝ} (h : real b.hi*y ≤ c*M) : y ≤ c*Q := by
    rw [← BQ, mul_left_comm] at h; exact le_of_mul_le_mul_left h pos
  have k1 : |real q1| ≤ (1 + 1/2^23)*Q := cancel m1
  have k2 : |real q2| ≤ 1/2^15*Q := cancel (m2.trans (by crunch))
  have k3 : |real q3| ≤ 1/2^19*Q := cancel (m3.trans (by crunch))
  rw [← hQ]
  clear m1 m2 m3 cancel hQ lowq1 lowq2 F1 F2 big big2
  obtain ⟨u1, u2, d5, h5, l5⟩ := fast_crude f1 f2 (by crunch)
  have t5 := abs_add_le (real q1) (real q2)
  generalize asif_df_fast2sum q1 q2 = S at *
  obtain ⟨F3, d6⟩ := (show Fair S ((1 + 1/2^10)*Q) from ⟨u1, u2, by crunch, by crunch⟩).addw f3
    (by crunch) (by crunch)
  generalize asif_df_add_f S q3 = Z at *
  refine ⟨F3.hi, F3.lo, ?_, F3.mono (by crunch)⟩
  have z1 : |dv Z - (real q1 + real q2 + real q3)| ≤ 1/2^35*Q := by
    have t := abs_add_le (dv Z - (dv S + real q3)) (dv S - (real q1 + real q2))
    rw [show dv Z - (dv S + real q3) + (dv S - (real q1 + real q2)) =
      dv Z - (real q1 + real q2 + real q3) by ring] at t
    crunch
  have z2 : |dv b*(dv Z - (real q1 + real q2 + real q3))| ≤ 1/2^34*M := by
    rw [abs_mul, ← BQ]
    have s := hb.fair.size
    calc _ ≤ (1 + 1/2^18)*real b.hi*(1/2^35*Q) := by gcongr
      _ = (1 + 1/2^18)*(1/2^35)*(real b.hi*Q) := by ring
      _ ≤ _ := by gcongr; norm_num
  have b1 := abs_add_le (dv b*(dv Z - (real q1 + real q2 + real q3))) (-(dv p1 - dv b*real q1))
  have b2 := abs_add_le (dv b*(dv Z - (real q1 + real q2 + real q3)) + -(dv p1 - dv b*real q1))
    (-(dv p2 - dv b*real q2))
  have b3 := abs_add_le (dv b*(dv Z - (real q1 + real q2 + real q3)) + -(dv p1 - dv b*real q1) +
    -(dv p2 - dv b*real q2)) ((dv r1 - (dv r + -dv p1)))
  have b4 := abs_add_le (dv b*(dv Z - (real q1 + real q2 + real q3)) + -(dv p1 - dv b*real q1) +
    -(dv p2 - dv b*real q2) + (dv r1 - (dv r + -dv p1))) ((dv r2 - (dv r1 + -dv p2)))
  have b5 := abs_add_le (dv b*(dv Z - (real q1 + real q2 + real q3)) + -(dv p1 - dv b*real q1) +
    -(dv p2 - dv b*real q2) + (dv r1 - (dv r + -dv p1)) + (dv r2 - (dv r1 + -dv p2)))
    (real b.hi*real q3 - real r2.hi)
  have b6 := abs_add_le (dv b*(dv Z - (real q1 + real q2 + real q3)) + -(dv p1 - dv b*real q1) +
    -(dv p2 - dv b*real q2) + (dv r1 - (dv r + -dv p1)) + (dv r2 - (dv r1 + -dv p2)) +
    (real b.hi*real q3 - real r2.hi)) (real b.lo*real q3)
  have b7 := abs_sub (dv b*(dv Z - (real q1 + real q2 + real q3)) + -(dv p1 - dv b*real q1) +
    -(dv p2 - dv b*real q2) + (dv r1 - (dv r + -dv p1)) + (dv r2 - (dv r1 + -dv p2)) +
    (real b.hi*real q3 - real r2.hi) + real b.lo*real q3) (real r2.lo)
  rw [show dv b*(dv Z - (real q1 + real q2 + real q3)) + -(dv p1 - dv b*real q1) +
    -(dv p2 - dv b*real q2) + (dv r1 - (dv r + -dv p1)) + (dv r2 - (dv r1 + -dv p2)) +
    (real b.hi*real q3 - real r2.hi) + real b.lo*real q3 - real r2.lo = dv b*dv Z - dv r by
      unfold dv; ring] at b7
  rw [abs_neg] at b1 b2
  generalize |dv b*dv Z - dv r| = G at *
  crunch

end AsIfReal.LambertW
