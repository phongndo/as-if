import AsIfReal.Stirling
import AsIfReal.AtOver
import AsIfReal.Rsqrt1p
import AsIfReal.Asin

/-!
Sums, products and quotients of pairs as statements about real numbers: `Is r y E` says that the
normalized pair `r` is within `E` of `y`.
-/

namespace AsIfReal.Stirling
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real
open AsIfReal.Softsign
open AsIfReal.AtOver (sub_cancel_real addf_pair)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

variable {r s p d : DF} {a b : W} {x y z A B E : ℝ}

/-- `AtOver.quotient_wide` for a divisor down to `2^-46`. -/
theorem quotient_low (ha : finite a) (hb : finite b) (lo : 1/2^46 ≤ real b) (hi : real b ≤ 2^58)
    (h : |real a| ≤ 2^50) : finite (fdiv a b) ∧
      |real b * real (fdiv a b) - real a| ≤ 1/2^24 * |real b * real (fdiv a b)| + 1/2^92 := by
  have b0 : 0 < real b := lt_of_lt_of_le (by positivity) lo
  have pb : |real b| = real b := abs_of_pos b0
  obtain ⟨f, e⟩ := div_real ha hb b0.ne' (by rw [pb]; norm_num at *; linarith)
  refine ⟨f, e.trans ?_⟩
  rw [mul_add, abs_mul, ← mul_assoc, mul_comm |real b| (1/2^24), mul_assoc, pb]
  norm_num at *; linarith

set_option maxHeartbeats 2000000 in
/-- `AtOver.df_div_pair` for a divisor down to `2^-46`. -/
theorem df_div_low (hr : Ok r) (hd : Ok d) (dl : 1/2^46 ≤ real d.hi) (dh : real d.hi ≤ 2^58)
    (xl : 1/2^4 ≤ |real r.hi|) (xh : |real r.hi| ≤ 4) :
    Ok (asif_df_div r d) ∧ (∃ x, Pair x (asif_df_div r d)) ∧
      |dv d * dv (asif_df_div r d) - dv r| ≤ (7/2^48 + 1/2^53) * |real r.hi| := by
  have ds := hd.small
  have rs := hr.small
  have Bp : 0 < real d.hi := by linarith
  have Ba : |real d.hi| = real d.hi := abs_of_pos Bp
  unfold asif_df_div
  dsimp only
  obtain ⟨A, hA⟩ : ∃ A, |real r.hi| = A := ⟨_, rfl⟩
  -- The first quotient.
  obtain ⟨f1, e1⟩ := quotient_low hr.hi hd.hi dl dh (by crunch)
  have n1 := abs_near e1
  have m1 := abs_near (x := real r.hi) (y := real d.hi * real (fdiv r.hi d.hi))
    (le_of_eq_of_le (abs_sub_comm _ _) e1)
  rw [hA] at rs xl xh n1 m1 ⊢
  generalize fdiv r.hi d.hi = q1 at *
  obtain ⟨⟨_, pair⟩, h1, g1⟩ := mulf_real hd f1 (by crunch) (by crunch)
  have sum1 := pair.sum
  have c1 : |real (asif_df_mul_f d q1).hi - real r.hi| ≤ 1/2^20 * A := by
    have := abs_add_le (real (asif_df_mul_f d q1).hi - real d.hi * real q1) (real d.hi * real q1 - real r.hi)
    rw [sub_add_sub_cancel] at this
    crunch
  have own : Pair (val (asif_df_mul_f d q1).hi + val (asif_df_mul_f d q1).lo) (asif_df_mul_f d q1) := by
    rw [sum1]; exact pair
  generalize asif_df_mul_f d q1 = p1 at *
  obtain ⟨o1, o1', v1, R1l⟩ := sub_cancel_real hr own hA (by linarith) (by linarith) c1
  generalize asif_df_add r ⟨fneg p1.hi, fneg p1.lo⟩ = R1 at *
  -- The first remainder.
  have b1 := mul_small (z := real q1) ds
  have w1 : |dv r - dv p1| ≤ 7/2^25 * A := by
    have a1 := abs_add_le (-(dv p1 - dv d * real q1)) (-(real d.hi * real q1 - real r.hi))
    have a2 := abs_add_le (-(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real r.hi))
      (-(real d.lo * real q1))
    have a3 := abs_add_le (-(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real r.hi) +
      -(real d.lo * real q1)) (real r.lo)
    rw [show -(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real r.hi) + -(real d.lo * real q1) +
      real r.lo = dv r - dv p1 by unfold dv; ring] at a3
    rw [abs_neg, abs_neg] at a1
    rw [abs_neg] at a2
    crunch
  have R1d : |dv R1| ≤ 8/2^25 * A := by
    have t := abs_add_le (dv R1 - (dv r - dv p1)) (dv r - dv p1)
    rw [sub_add_cancel] at t
    crunch
  have R1h : |real R1.hi| ≤ 9/2^25 * A := by
    have t := abs_add_le (dv R1) (-real R1.lo)
    rw [abs_neg, show dv R1 + -real R1.lo = real R1.hi by unfold dv; ring] at t
    crunch
  -- The second quotient.
  obtain ⟨f2, e2⟩ := quotient_low o1 hd.hi dl dh (by crunch)
  have n2 := abs_near e2
  generalize fdiv R1.hi d.hi = q2 at *
  obtain ⟨k1, k2, h2, l2, g2⟩ := mulf_crude hd f2 (by crunch)
  generalize asif_df_mul_f d q2 = p2 at *
  obtain ⟨j1, j2, g3, l3⟩ := add_crude (r := R1) (s := ⟨fneg p2.hi, fneg p2.lo⟩) (M := 1/2^21 * A)
    o1 o1' (finite_neg k1) (finite_neg k2) (by crunch) (by crunch)
    (by dsimp only; rw [real_neg, abs_neg]; crunch)
    (by dsimp only; rw [real_neg, abs_neg]; crunch) (by crunch)
  rw [show dv (⟨fneg p2.hi, fneg p2.lo⟩ : DF) = -dv p2 by
    unfold dv; dsimp only; rw [real_neg, real_neg]; ring] at g3 l3
  generalize asif_df_add R1 ⟨fneg p2.hi, fneg p2.lo⟩ = R2 at *
  -- The second remainder.
  have b2 := mul_small (z := real q2) ds
  have w2 : |dv R1 + -dv p2| ≤ 1/2^41 * A := by
    have a1 := abs_add_le (-(dv p2 - dv d * real q2)) (-(real d.hi * real q2 - real R1.hi))
    have a2 := abs_add_le (-(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi))
      (-(real d.lo * real q2))
    have a3 := abs_add_le (-(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi) +
      -(real d.lo * real q2)) (real R1.lo)
    rw [show -(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi) +
      -(real d.lo * real q2) + real R1.lo = dv R1 + -dv p2 by unfold dv; ring] at a3
    rw [abs_neg, abs_neg] at a1
    rw [abs_neg] at a2
    crunch
  have R2h : |real R2.hi| ≤ 1/2^40 * A := by
    have t := abs_add_le (dv R2 - (dv R1 + -dv p2)) (dv R1 + -dv p2)
    have t2 := abs_add_le (dv R2) (-real R2.lo)
    rw [sub_add_cancel] at t
    rw [abs_neg, show dv R2 + -real R2.lo = real R2.hi by unfold dv; ring] at t2
    crunch
  -- The third quotient.
  obtain ⟨f3, e3⟩ := quotient_low j1 hd.hi dl dh (by crunch)
  have n3 := abs_near e3
  generalize fdiv R2.hi d.hi = q3 at *
  have b3 := mul_small (z := real q3) ds
  have scale {y z c : ℝ} (h : |real d.hi * y| ≤ c * |real d.hi * z|) : |y| ≤ c * |z| := by
    rw [abs_mul, abs_mul, Ba, mul_left_comm] at h
    exact le_of_mul_le_mul_left h Bp
  have plain (y : ℝ) : |y| ≤ 2^46 * |real d.hi * y| := by
    rw [abs_mul, Ba, ← mul_assoc]
    refine le_mul_of_one_le_left (abs_nonneg y) ?_
    rw [div_le_iff₀ (by positivity)] at dl; linarith
  have s2 : |real q2| ≤ 1/2^20 * |real q1| := scale (by crunch)
  have s3 : |real q3| ≤ 1/2^36 * |real q1| := scale (by crunch)
  have q1b := plain (real q1)
  have q10 := abs_nonneg (real q1)
  have t12 := abs_add_le (real q1) (real q2)
  obtain ⟨o4, v4⟩ := fast_real f1 f2 (by crunch) (by crunch)
  generalize asif_df_fast2sum q1 q2 = S at *
  have Ss := o4.small
  have Sh : |real S.hi - real q1| ≤ 1/2^18 * |real q1| := by
    have t := abs_add_le (real q2) (-real S.lo)
    rw [abs_neg, show real q2 + -real S.lo = real S.hi - real q1 by unfold dv at v4; linarith] at t
    have t2 := abs_near (le_refl |real S.hi - real q1|)
    clear plain scale
    crunch
  have Sn := abs_near Sh
  have Sm := abs_near (x := real q1) (y := real S.hi) (le_of_eq_of_le (abs_sub_comm _ _) Sh)
  have grow := abs_add_le (real S.hi + real q3) (-real q3)
  rw [abs_neg, add_neg_cancel_right] at grow
  have norm := addf_pair o4.hi o4.lo (by crunch) f3 (by crunch) (by crunch)
  obtain ⟨o5, t, t1, _, _, g5⟩ := addf_real o4.hi o4.lo (by crunch) f3 (by crunch) (by crunch)
  refine ⟨o5, norm, ?_⟩
  clear norm
  generalize asif_df_add_f S q3 = V at *
  -- Collect the errors.
  have last : |dv d * (dv V - (dv S + real q3))| ≤ (1/2^48 + 1/2^57) * A := by
    have D : |dv d| ≤ (1 + 1/2^24) * real d.hi := by
      have := abs_add_le (real d.hi) (real d.lo)
      unfold dv
      rw [Ba] at this ds
      linarith
    have e : |dv V - (dv S + real q3)| ≤ (1/2^48 + 1/2^58) * |real q1| := by crunch
    calc |dv d * (dv V - (dv S + real q3))|
        ≤ (1 + 1/2^24) * real d.hi * ((1/2^48 + 1/2^58) * |real q1|) := by
          rw [abs_mul]
          exact mul_le_mul D e (abs_nonneg _) (by positivity)
      _ = (1 + 1/2^24) * (1/2^48 + 1/2^58) * |real d.hi * real q1| := by rw [abs_mul, Ba]; ring
      _ ≤ _ := by crunch
  have split : dv d * dv V - dv r = (dv R1 - (dv r - dv p1)) + -(dv p1 - dv d * real q1) +
      -(dv p2 - dv d * real q2) + real d.lo * real q3 + (real d.hi * real q3 - real R2.hi) + -real R2.lo +
      (dv R2 - (dv R1 + -dv p2)) + dv d * (dv V - (dv S + real q3)) := by
    rw [v4]; unfold dv; ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    (abs_add_le _ _) _) _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    (abs_add_le _ _) _) _) _) _) _) _).trans ?_
  rw [abs_neg, abs_neg, abs_neg]
  clear split scale plain
  crunch

/-- `Hypot1.df_mul_real` for small products. -/
theorem df_mul_wide {r s : DF} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi)
    (s2 : finite s.lo) (rl : |real r.lo| ≤ 1/2^24*(1+1/2^20) * |real r.hi|)
    (sl : |real s.lo| ≤ 1/2^24*(1+1/2^20) * |real s.hi|) (hi : |real r.hi * real s.hi| ≤ 2^90)
    (low : 1/2^110 ≤ |real r.hi * real s.hi|) :
    Ok (asif_df_mul r s) ∧
      |dv (asif_df_mul r s) - dv r * dv s| ≤ (6/2^48 + 1/2^64) * |real r.hi * real s.hi| + 1/2^145 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real r1 s1 (hi.trans (by norm_num))
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = P at *
  have m1 := mul_small (z := real s.hi) rl
  have m2 := mul_small (z := real r.hi) sl
  have m3 : |real r.lo * real s.lo| ≤ 1/2^24*(1+1/2^20) * |real r.lo * real s.hi| := by
    rw [mul_comm (real r.lo), mul_comm (real r.lo)]; exact mul_small sl
  rw [mul_comm (real s.lo), mul_comm (real s.hi)] at m2
  have dP : dv P = real P.hi + real P.lo := rfl
  have dr : dv r * dv s = real r.hi*real s.hi + real r.lo*real s.hi + real r.hi*real s.lo +
      real r.lo*real s.lo := by unfold dv; ring
  rw [dr]
  generalize real r.hi*real s.hi = M at *
  generalize hA : real r.lo*real s.hi = A at *
  generalize hB : real r.hi*real s.lo = B at *
  generalize real r.lo*real s.lo = C at *
  have t1 := abs_add_le A (real P.lo)
  obtain ⟨f1, e1⟩ := fma_real r2 s1 p2 (by rw [hA]; crunch)
  rw [hA] at e1
  have n1 := abs_near e1
  generalize fmaf r.lo s.hi P.lo = L1 at *
  have t2 := abs_add_le B (real L1)
  obtain ⟨f2, e2⟩ := fma_real r1 s2 f1 (by rw [hB]; crunch)
  rw [hB] at e2
  have n2 := abs_near e2
  generalize fmaf r.hi s.lo L1 = L2 at *
  have back := abs_near (x := M) (y := real P.hi) (le_of_eq_of_le (abs_sub_comm _ _) p4)
  have n3 := abs_near p4
  have t3 := abs_add_le (real P.hi) (real L2)
  obtain ⟨o, e⟩ := fast_real p1 f2 (by crunch) (by crunch)
  refine ⟨o, ?_⟩
  rw [e, show real P.hi + real L2 - (M + A + B + C) = (dv P - M) + (real L1 - (A + real P.lo)) +
    (real L2 - (B + real L1)) + -C by rw [dP]; ring]
  have a1 := abs_add_le (dv P - M) (real L1 - (A + real P.lo))
  have a2 := abs_add_le (dv P - M + (real L1 - (A + real P.lo))) (real L2 - (B + real L1))
  have a3 := abs_add_le (dv P - M + (real L1 - (A + real P.lo)) + (real L2 - (B + real L1))) (-C)
  rw [abs_neg] at a3
  clear hA hB dP dr
  crunch

/-- `Softsign.mulf_real` for small products. -/
theorem df_mulf_wide {q : W} (hr : Ok r) (hq : finite q) (h : |real r.hi * real q| ≤ 2^90)
    (low : 1/2^110 ≤ |real r.hi * real q|) : Ok (asif_df_mul_f r q) ∧
      |dv (asif_df_mul_f r q) - dv r * real q| ≤ (2/2^48 + 1/2^68) * |real r.hi * real q| + 1/2^146 := by
  obtain ⟨fp, fl, ph, ll, e⟩ := mulf_parts hr hq h
  change let v := asif_df_fast2sum (asif_df_2prod r.hi q).hi (fmaf r.lo q (asif_df_2prod r.hi q).lo)
    Ok v ∧ |dv v - _| ≤ _
  intro v
  have back := abs_near (x := real r.hi * real q) (y := real (asif_df_2prod r.hi q).hi)
    (le_of_eq_of_le (abs_sub_comm _ _) ph)
  have near := abs_near ph
  have tri := abs_add_le (real (asif_df_2prod r.hi q).hi)
    (real (fmaf r.lo q (asif_df_2prod r.hi q).lo))
  obtain ⟨ok, sum⟩ := fast_real fp fl (by crunch) (by crunch)
  refine ⟨ok, ?_⟩
  rw [show dv v = _ from sum]
  crunch

/-- The pair `r` is normalized and within `E` of `y`. -/
def Is (r : DF) (y E : ℝ) : Prop := Ok r ∧ |dv r - y| ≤ E

theorem Is.mono (h : Is r y A) (e : A ≤ E) : Is r y E := ⟨h.1, h.2.trans e⟩

/-- The high part is close to `y`. -/
theorem Is.high (h : Is r y A) (e : A ≤ |y|/2^20) : |real r.hi - y| ≤ 1/2^19*|y| := by
  have s := h.1.small
  have n := h.2
  have a1 := abs_add_le (dv r - y) (-real r.lo)
  rw [abs_neg, show dv r - y + -real r.lo = real r.hi - y by unfold dv; ring] at a1
  have a2 := abs_near (le_refl |real r.hi - y|)
  have y0 := abs_nonneg y
  norm_num [-abs_nonneg] at *; linarith

theorem Is.neg (h : Is r y A) : Is ⟨fneg r.hi, fneg r.lo⟩ (-y) A := by
  refine ⟨ok_neg h.1, ?_⟩
  have : dv ⟨fneg r.hi, fneg r.lo⟩ - -y = -(dv r - y) := by
    unfold dv; dsimp only; rw [real_neg, real_neg]; ring
  rw [this, abs_neg]; exact h.2

/-- What two relative errors do to a product. -/
theorem prod_near {x' z' : ℝ} (h1 : |x' - y| ≤ A) (h2 : |z' - z| ≤ B) (a0 : A ≤ |y|/2^20) (b0 : B ≤ |z|/2^20) :
    |x'*z' - y*z| ≤ (A * |z| + B * |y|)*(1+1/2^21) := by
  have A0 := (abs_nonneg _).trans h1
  have B0 := (abs_nonneg _).trans h2
  have e : x'*z' - y*z = (x'-y)*z + (z'-z)*y + (x'-y)*(z'-z) := by ring
  have t := abs_add_le ((x'-y)*z + (z'-z)*y) ((x'-y)*(z'-z))
  have t2 := abs_add_le ((x'-y)*z) ((z'-z)*y)
  have m1 : |(x'-y)*z| ≤ A * |z| := by rw [abs_mul]; gcongr
  have m2 : |(z'-z)*y| ≤ B * |y| := by rw [abs_mul]; gcongr
  have m3 : |(x'-y)*(z'-z)| ≤ A*(|z|/2^20) := by rw [abs_mul]; gcongr; exact h2.trans b0
  have m4 : |(x'-y)*(z'-z)| ≤ |y|/2^20*B := by rw [abs_mul]; gcongr; exact h1.trans a0
  rw [e]; linarith

theorem Is.mul (h1 : Is r y A) (h2 : Is s z B) (a0 : A ≤ |y|/2^20) (b0 : B ≤ |z|/2^20) (lo : 1/2^108 ≤ |y| * |z|)
    (hi : |y| * |z| ≤ 2^80) (e : (A * |z| + B * |y|)*(1+1/2^21) + 601/100/2^48*(|y| * |z|) + 1/2^145 ≤ E) : Is (asif_df_mul r s) (y*z) E := by
  have H1 := h1.high a0
  have H2 := h2.high b0
  have big : |real r.hi * real s.hi - y*z| ≤ 1/2^17*(|y| * |z|) := by
    have e : real r.hi*real s.hi - y*z = (real r.hi-y)*z + (real s.hi-z)*y + (real r.hi-y)*(real s.hi-z) := by ring
    have t := abs_add_le ((real r.hi-y)*z + (real s.hi-z)*y) ((real r.hi-y)*(real s.hi-z))
    have t2 := abs_add_le ((real r.hi-y)*z) ((real s.hi-z)*y)
    have m1 : |(real r.hi-y)*z| ≤ 1/2^19*|y| * |z| := by rw [abs_mul]; gcongr
    have m2 : |(real s.hi-z)*y| ≤ 1/2^19*|z| * |y| := by rw [abs_mul]; gcongr
    have m3 : |(real r.hi-y)*(real s.hi-z)| ≤ 1/2^19*|y| * (1/2^19*|z|) := by rw [abs_mul]; gcongr
    have p0 : 0 ≤ |y| * |z| := by positivity
    rw [e]; norm_num [-abs_nonneg] at *; linarith
  have T := abs_near big
  have T' := abs_near (x := y*z) (y := real r.hi*real s.hi) (le_of_eq_of_le (abs_sub_comm _ _) big)
  rw [abs_mul y z] at T T'
  have weak {q : DF} (o : Ok q) : |real q.lo| ≤ 1/2^24*(1+1/2^20) * |real q.hi| := o.small.trans (by
    gcongr; norm_num)
  obtain ⟨o, m⟩ := df_mul_wide h1.1.hi h1.1.lo h2.1.hi h2.1.lo (weak h1.1) (weak h2.1)
    (T.trans (by norm_num at *; linarith)) (by norm_num at *; linarith)
  refine ⟨o, ?_⟩
  have q := prod_near h1.2 h2.2 a0 b0
  have t := abs_add_le (dv (asif_df_mul r s) - dv r*dv s) (dv r*dv s - y*z)
  rw [sub_add_sub_cancel] at t
  have p0 : 0 ≤ |y| * |z| := by positivity
  norm_num [-abs_nonneg] at *; linarith

theorem Is.div (h1 : Is r y A) (h2 : Is d z B) (a0 : A ≤ |y|/2^20) (b0 : B ≤ z/2^20) (z0 : 0 < z) (yl : 1/8 ≤ |y|)
    (yh : |y| ≤ 7/2) (zl : 1/2^45 ≤ z) (zh : z ≤ 2^57) (e : ((A + B/z*|y|)*(1+1/2^19) + 705/100/2^48*|y|)/z ≤ E) :
    Is (asif_df_div r d) (y/z) E := by
  have az : |z| = z := abs_of_pos z0
  have H1 := h1.high a0
  have H2 := h2.high (by rw [az]; exact b0)
  rw [az] at H2
  have T1 := abs_near H1
  have T1' := abs_near (x := y) (y := real r.hi) (le_of_eq_of_le (abs_sub_comm _ _) H1)
  have T2 := abs_le.mp H2
  obtain ⟨o, -, m⟩ := df_div_low h1.1 h2.1 (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, le_trans ?_ e⟩
  have D := abs_le.mp h2.2
  have dz : (1-1/2^20)*z ≤ dv d := by linarith [D.1]
  have d0 : 0 < dv d := lt_of_lt_of_le (by positivity) dz
  have B0 := (abs_nonneg _).trans h2.2
  have m : |dv d*dv (asif_df_div r d) - dv r| ≤ 704/100/2^48*|y| := by
    refine m.trans ?_
    norm_num [-abs_nonneg] at *; linarith
  have key : dv (asif_df_div r d) - y/z = ((dv d*dv (asif_df_div r d) - dv r) + (dv r - y) + -((dv d - z)*(y/z)))/dv d := by
    field_simp; ring
  have t1 := abs_add_le (dv d*dv (asif_df_div r d) - dv r + (dv r - y)) (-((dv d - z)*(y/z)))
  have t2 := abs_add_le (dv d*dv (asif_df_div r d) - dv r) (dv r - y)
  have t3 : |-((dv d - z)*(y/z))| ≤ B/z*|y| := by
    rw [abs_neg, abs_mul, abs_div, az]
    calc |dv d - z| * (|y|/z) ≤ B*(|y|/z) := by gcongr; exact h2.2
      _ = _ := by ring
  rw [key, abs_div, abs_of_pos d0]
  have b1 : B/z ≤ 1/2^20 := by rw [div_le_iff₀ z0]; linarith
  have b2 : B/z*|y| ≤ 1/2^20*|y| := by gcongr
  have b3 : 0 ≤ B/z*|y| := by positivity
  have A0 := (abs_nonneg _).trans h1.2
  have num := t1.trans (add_le_add (t2.trans (add_le_add m h1.2)) t3)
  calc _ ≤ (704/100/2^48*|y| + A + B/z*|y|)/dv d := by gcongr
    _ ≤ (704/100/2^48*|y| + A + B/z*|y|)/((1-1/2^20)*z) := by gcongr
    _ ≤ (((A + B/z*|y|)*(1+1/2^19) + 705/100/2^48*|y|)*(1-1/2^20))/((1-1/2^20)*z) := by
        gcongr
        norm_num [-abs_nonneg] at *; linarith
    _ = _ := by field_simp

/-- A sum that may cancel some bits. -/
theorem Is.add (h1 : Is r y A) (h2 : Is s z B) (a0 : A ≤ |y|/2^20) (b0 : B ≤ |z|/2^20) (keep : |y| + |z| ≤ 2^9*|y+z|)
    (hi : |y| + |z| ≤ 2^80) (e : A + B + 101/100/2^48*(2*|y+z| + (|y| + |z|)) ≤ E) : Is (asif_df_add r s) (y+z) E := by
  have H1 := h1.high a0
  have H2 := h2.high b0
  have T1 := abs_near H1
  have T2 := abs_near H2
  have S : |real r.hi + real s.hi - (y+z)| ≤ 1/2^19*(|y| + |z|) := by
    have t := abs_add_le (real r.hi - y) (real s.hi - z)
    rw [show real r.hi - y + (real s.hi - z) = real r.hi + real s.hi - (y+z) by ring] at t
    linarith
  have T3 := abs_near S
  have T4 := abs_near (x := y+z) (y := real r.hi + real s.hi) (le_of_eq_of_le (abs_sub_comm _ _) S)
  have l1 := h1.1.small
  have l2 := h2.1.small
  have y0 := abs_nonneg y
  have z0 := abs_nonneg z
  obtain ⟨o, m⟩ := Asin.df_add_real (L := 1/2^24*(1+1/2^19)*(|y| + |z|)) h1.1.hi h1.1.lo h2.1.hi h2.1.lo
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, ?_⟩
  have t := abs_add_le (dv (asif_df_add r s) - (dv r + dv s)) ((dv r - y) + (dv s - z))
  rw [show dv (asif_df_add r s) - (dv r + dv s) + (dv r - y + (dv s - z)) = dv (asif_df_add r s) - (y+z) by ring] at t
  have t2 := abs_add_le (dv r - y) (dv s - z)
  have n1 := h1.2
  have n2 := h2.2
  norm_num [-abs_nonneg] at *; linarith

theorem Is.mulf {q : W} (h1 : Is r y A) (fq : finite q) (a0 : A ≤ |y|/2^20) (lo : 1/2^108 ≤ |y| * |real q|)
    (hi : |y| * |real q| ≤ 2^80) (e : A * |real q| + 201/100/2^48*(|y| * |real q|) + 1/2^146 ≤ E) :
    Is (asif_df_mul_f r q) (y*real q) E := by
  have H1 := h1.high a0
  have q0 := abs_nonneg (real q)
  have big : |real r.hi * real q - y*real q| ≤ 1/2^19*(|y| * |real q|) := by
    rw [← sub_mul, abs_mul, ← mul_assoc]; gcongr
  have T := abs_near big
  have T' := abs_near (x := y*real q) (y := real r.hi*real q) (le_of_eq_of_le (abs_sub_comm _ _) big)
  rw [abs_mul y] at T T'
  obtain ⟨o, m⟩ := df_mulf_wide h1.1 fq (T.trans (by norm_num at *; linarith)) (by norm_num at *; linarith)
  refine ⟨o, ?_⟩
  have n : |dv r*real q - y*real q| ≤ A * |real q| := by rw [← sub_mul, abs_mul]; gcongr; exact h1.2
  have t := abs_add_le (dv (asif_df_mul_f r q) - dv r*real q) (dv r*real q - y*real q)
  rw [sub_add_sub_cancel] at t
  have p0 : 0 ≤ |y| * |real q| := by positivity
  norm_num [-abs_nonneg] at *; linarith

/-- A pair plus a word. -/
theorem Is.addf {q : W} (h1 : Is r y A) (fq : finite q) (a0 : A ≤ |y|/2^20) (keep : |y| + |real q| ≤ 2^9*|y+real q|)
    (hi : |y| + |real q| ≤ 2^80) (e : A + 101/100/2^48*(|y+real q| + |y|) ≤ E) : Is (asif_df_add_f r q) (y+real q) E := by
  have H1 := h1.high a0
  have T1 := abs_near H1
  have l1 := h1.1.small
  have y0 := abs_nonneg y
  have q0 := abs_nonneg (real q)
  have S : |real r.hi + real q - (y+real q)| ≤ 1/2^19*|y| := by
    rw [show real r.hi + real q - (y+real q) = real r.hi - y by ring]; exact H1
  have T3 := abs_near S
  have T4 := abs_near (x := y+real q) (y := real r.hi + real q) (le_of_eq_of_le (abs_sub_comm _ _) S)
  obtain ⟨o, t, -, -, t3, m⟩ := addf_real h1.1.hi h1.1.lo (l1.trans (by gcongr <;> norm_num)) fq
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, ?_⟩
  have u := abs_add_le (dv (asif_df_add_f r q) - (dv r + real q)) (dv r - y)
  rw [show dv (asif_df_add_f r q) - (dv r + real q) + (dv r - y) = dv (asif_df_add_f r q) - (y + real q) by ring] at u
  have n1 := h1.2
  norm_num [-abs_nonneg] at *; linarith

/-- A pair of words with a known value. -/
theorem Is.const (o : Ok r) (h : |dv r - y| ≤ E) : Is r y E := ⟨o, h⟩

end AsIfReal.Stirling
