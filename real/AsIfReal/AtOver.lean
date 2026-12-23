import AsIfReal.Atan
import AsIfReal.Hypot1
import AsIfReal.Atanpi
import AsIfReal.ExpCore
import AsIf.MathCore.AtOverAll

/-!
**The C function `as_if_atan_over_xf_cr` rounds `arctan x / x` correctly for every binary32 input.**

The error of the double-word quotient is bounded relative to `1/x`. The sweeps of `AtOverAll` show that the exact quotient
is farther from every midpoint, except for listed inputs that the kernel evaluates.
-/

namespace AsIfReal.AtOver
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real
open AsIfReal.Atan AsIfReal.Softsign

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The quotient of two pairs -/

variable {r p d : DF} {a b : W}

/-- `Softsign.quotient` for a divisor up to `2^58`. -/
theorem quotient_wide (ha : finite a) (hb : finite b) (lo : 1/2^4 ≤ real b) (hi : real b ≤ 2^58)
    (h : |real a| ≤ 2^60) : finite (fdiv a b) ∧
      |real b * real (fdiv a b) - real a| ≤ 1/2^24 * |real b * real (fdiv a b)| + 1/2^92 := by
  have pb : |real b| = real b := abs_of_pos (by linarith)
  obtain ⟨f, e⟩ := div_real ha hb (by intro z; rw [z] at lo; norm_num at lo) (by
    rw [pb]; norm_num at *; linarith)
  refine ⟨f, e.trans ?_⟩
  rw [mul_add, abs_mul, ← mul_assoc, mul_comm |real b| (1/2^24), mul_assoc, pb]
  norm_num at *; linarith

/-- `r - p` for a pair `p` that is close to `r`. -/
theorem sub_cancel_real {A : ℝ} (hr : Ok r) (own : Pair (val p.hi + val p.lo) p) (big : |real r.hi| = A)
    (A1 : A ≤ 2^30) (A0 : 1/2^10 ≤ A) (close : |real p.hi - real r.hi| ≤ 1/2^20 * A) :
    finite (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩).hi ∧ finite (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩).lo ∧
      |dv (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩) - (dv r - dv p)| ≤ (4/2^48 + 1/2^60) * A ∧
      |real (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩).lo| ≤ 1/2^42 * A := by
  have hp : finite p.hi := own.hi
  have hl : finite p.lo := own.lo
  obtain ⟨sign, r1, r2⟩ := near_words (x := r.hi) (h := p.hi) (close.trans (by rw [big]; linarith))
  obtain ⟨fd, ed, -⟩ := cancel (h := p.hi) (l := p.lo) hr.hi own sign r1 r2
  have nh : finite (fneg p.hi) := finite_neg hp
  have vh : val (fneg p.hi) = -val p.hi := neg_val p.hi
  have sum : finite (fadd r.hi (fneg p.hi)) ∧ val (fadd r.hi (fneg p.hi)) = val r.hi - val p.hi := ⟨fd, ed⟩
  have back : finite (fsub (fadd r.hi (fneg p.hi)) r.hi) := (fsub_exact sum.1 hr.hi (by
    rw [sum.2, show val r.hi - val p.hi - val r.hi = val (fneg p.hi) by omega]; exact fits nh)).1
  have s := pair_2sum hr.hi nh sum.1 back
  have s0 : val (asif_df_2sum r.hi (fneg p.hi)).lo = 0 := by
    have := s.sum
    change val (fadd r.hi (fneg p.hi)) + _ = _ at this
    omega
  have sh : real (asif_df_2sum r.hi (fneg p.hi)).hi = real r.hi - real p.hi := by
    unfold real
    rw [show val (asif_df_2sum r.hi (fneg p.hi)).hi = val r.hi - val p.hi from sum.2]
    push_cast; ring
  have ps := (ok_of_pair own).1.small
  have rs := hr.small
  have pn := abs_near close
  rw [big] at rs pn
  obtain ⟨o2, e2⟩ := two_real hr.lo (finite_neg hl) (by
    change _ + |real (fneg p.lo)| ≤ _
    rw [real_neg, abs_neg]; crunch)
  change dv (asif_df_2sum r.lo (fneg p.lo)) = real r.lo + real (fneg p.lo) at e2
  rw [real_neg] at e2
  unfold asif_df_add
  dsimp only
  change Ok (asif_df_2sum r.lo (fneg p.lo)) at o2
  have fs := s.hi
  have fsl := s.lo
  generalize asif_df_2sum r.hi (fneg p.hi) = S at *
  generalize asif_df_2sum r.lo (fneg p.lo) = T at *
  have Ts := o2.small
  have Tb : |real T.hi| ≤ (2/2^24 + 1/2^40) * A := by
    have t := abs_add_le (dv T) (-real T.lo)
    rw [abs_neg, show dv T + -real T.lo = real T.hi by unfold dv; ring, e2] at t
    have := abs_add_le (real r.lo) (-real p.lo)
    rw [abs_neg] at this
    crunch
  have u := fadd_exact fsl o2.hi (by rw [s0, Int.zero_add]; exact fits o2.hi)
  have ur : real (fadd S.lo T.hi) = real T.hi := by
    unfold real; rw [u.2, s0, Int.zero_add]
  have fu := u.1
  generalize fadd S.lo T.hi = L at *
  rw [abs_sub_comm, ← sh] at close
  obtain ⟨g1, g2, d2, h2, l2⟩ := fast_crude fs fu (by rw [ur]; crunch)
  rw [ur] at d2 h2 l2
  have t2 := abs_add_le (real S.hi) (real T.hi)
  generalize asif_df_fast2sum S.hi L = V at *
  have vl : |real V.lo| ≤ 1/2^40 * A := by crunch
  have vh : |real V.hi| ≤ 1/2^19 * A := by crunch
  have t3 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f3, d3⟩ := add_real g2 o2.lo (by crunch)
  have n3 := abs_near d3
  generalize fadd V.lo T.lo = N at *
  have l3 : |real N| ≤ 1/2^39 * A := by crunch
  obtain ⟨k1, k2, d4, h4, l4⟩ := fast_crude g1 f3 (by crunch)
  have t4 := abs_add_le (real V.hi) (real N)
  generalize asif_df_fast2sum V.hi N = Z at *
  refine ⟨k1, k2, ?_, by crunch⟩
  have a1 := abs_add_le (dv Z - (real V.hi + real N)) (real N - (real V.lo + real T.lo))
  have a2 := abs_add_le (dv Z - (real V.hi + real N) + (real N - (real V.lo + real T.lo)))
    (dv V - (real S.hi + real T.hi))
  rw [show dv Z - (real V.hi + real N) + (real N - (real V.lo + real T.lo)) +
    (dv V - (real S.hi + real T.hi)) = dv Z - (dv r - dv p) by
      have : dv T = real T.hi + real T.lo := rfl
      have : dv V = real V.hi + real V.lo := rfl
      have : dv r = real r.hi + real r.lo := rfl
      have : dv p = real p.hi + real p.lo := rfl
      linarith] at a2
  crunch

/-- The result of `asif_df_add_f` is normalized. -/
theorem addf_pair {q : W} (hr : finite r.hi) (hr' : finite r.lo) (rs : |real r.lo| ≤ 1/2^23 * |real r.hi|)
    (hq : finite q) (h : |real r.hi| + |real q| ≤ 2^90)
    (grow : |real r.hi| ≤ 2^20 * |real r.hi + real q|) : ∃ x, Pair x (asif_df_add_f r q) := by
  obtain ⟨o1, e1⟩ := two_real hr hq (by crunch)
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have Ss := o1.small
  have t1 := abs_add_le (dv S) (-real S.lo)
  rw [abs_neg, show dv S + -real S.lo = real S.hi by unfold dv; ring, e1] at t1
  have t2 := abs_add_le (real S.hi) (real S.lo)
  rw [show real S.hi + real S.lo = dv S from rfl, e1] at t2
  have t3 := abs_add_le (real S.lo) (real r.lo)
  have t4 := abs_add_le (real r.hi) (real q)
  obtain ⟨f1, d1⟩ := add_real o1.lo hr' (by crunch)
  have n1 := abs_near d1
  generalize fadd S.lo r.lo = L at *
  have order : |real L| ≤ |real S.hi| := by crunch
  have t5 := abs_add_le (real S.hi) (real L)
  exact ⟨_, fast_pair o1.hi f1 (by crunch) order⟩

set_option maxHeartbeats 2000000 in
/-- **`asif_df_div` of two pairs.** The error is `7*2^-48` and higher powers of `2^-24`. -/
theorem df_div_pair (hr : Ok r) (hd : Ok d) (dl : 1/2^4 ≤ real d.hi) (dh : real d.hi ≤ 2^58)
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
  obtain ⟨f1, e1⟩ := quotient_wide hr.hi hd.hi dl dh (by crunch)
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
  obtain ⟨f2, e2⟩ := quotient_wide o1 hd.hi dl dh (by crunch)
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
  obtain ⟨f3, e3⟩ := quotient_wide j1 hd.hi dl dh (by crunch)
  have n3 := abs_near e3
  generalize fdiv R2.hi d.hi = q3 at *
  have b3 := mul_small (z := real q3) ds
  have scale {y z c : ℝ} (h : |real d.hi * y| ≤ c * |real d.hi * z|) : |y| ≤ c * |z| := by
    rw [abs_mul, abs_mul, Ba, mul_left_comm] at h
    exact le_of_mul_le_mul_left h Bp
  have plain (y : ℝ) : |y| ≤ 16 * |real d.hi * y| := by
    rw [abs_mul, Ba]
    nlinarith [abs_nonneg y]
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

end AsIfReal.AtOver

namespace AsIfReal.AtOver
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.AtOver Real
open AsIfReal.Atan AsIfReal.Softsign
open AsIf.Atan (U halfPi value terms top bot Cubic)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The quotient of the sweeps -/

theorem floor_int (x : ℤ) {X : ℕ} (hX : 0 < X) : ∃ e : ℤ, x = x/X*X + e ∧ 0 ≤ e ∧ e ≤ X :=
  ⟨x % X, by rw [Int.emod_def]; ring, Int.emod_nonneg _ (by omega),
    (Int.emod_lt_of_pos _ (by omega)).le⟩

/-- The cubic of a block times the significand, against the cubic of the arctangent. -/
theorem quot_near {R X F i : ℕ} {a0 a1 a2 a3 c0 c1 c2 c3 : ℤ} (q : Divided R X a0 a1 a2 a3 c0 c1 c2 c3)
    (hX : 0 < X) (hF : c3.natAbs ≤ F) :
    |(cubicAt c0 c1 c2 c3 i : ℝ)*(X+i) - R*(cubicAt a0 a1 a2 a3 i : ℝ)| ≤ X*(1 + i + i*i + i*i*i) + F*(i:ℝ)^4 := by
  obtain ⟨e0, h0, l0, u0⟩ := floor_int (a0*R) hX
  obtain ⟨e1, h1, l1, u1⟩ := floor_int (a1*R - c0) hX
  obtain ⟨e2, h2, l2, u2⟩ := floor_int (a2*R - c1) hX
  obtain ⟨e3, h3, l3, u3⟩ := floor_int (a3*R - c2) hX
  rw [← q.e0] at h0; rw [← q.e1] at h1; rw [← q.e2] at h2; rw [← q.e3] at h3
  have key : cubicAt c0 c1 c2 c3 i*(X+i) - R*cubicAt a0 a1 a2 a3 i =
      c3*(i:ℤ)^4 - (e0 + e1*i + e2*(i*i) + e3*(i*i*i)) := by
    unfold cubicAt
    linear_combination -h0 - i*h1 - (i*i)*h2 - (i*i*i)*h3
  have key : (cubicAt c0 c1 c2 c3 i : ℝ)*(X+i) - R*(cubicAt a0 a1 a2 a3 i : ℝ) =
      c3*(i:ℝ)^4 - (e0 + e1*i + e2*(i*i) + e3*(i*i*i)) := by exact_mod_cast key
  have F' : |(c3:ℝ)| ≤ F := by rw [abs_int]; exact_mod_cast hF
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have b {e : ℤ} (l : 0 ≤ e) (u : e ≤ X) {t : ℝ} (t0 : 0 ≤ t) : 0 ≤ (e:ℝ)*t ∧ (e:ℝ)*t ≤ X*t := by
    have l : (0:ℝ) ≤ e := by exact_mod_cast l
    have u : (e:ℝ) ≤ X := by exact_mod_cast u
    exact ⟨by positivity, by gcongr⟩
  have b0 := b l0 u0 (t := 1) (by norm_num)
  have b1 := b l1 u1 i0
  have b2 := b l2 u2 (show (0:ℝ) ≤ i*i by positivity)
  have b3 := b l3 u3 (show (0:ℝ) ≤ i*i*i by positivity)
  have b4 : |(c3:ℝ)*(i:ℝ)^4| ≤ F*(i:ℝ)^4 := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (i:ℝ)^4 by positivity)]; gcongr
  have b4 := abs_le.mp b4
  rw [key, abs_le]
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- The arctangent, or its limit. -/
noncomputable def angle (inf : Bool) (b m : ℕ) : ℝ :=
  if inf then π/2 else arctan (((top b*m : ℕ) : ℝ)/bot b)
/-- What the sweeps compare with the midpoints. -/
noncomputable def ratio (inf : Bool) (b m : ℕ) : ℝ := angle inf b m*2^shift b/m

theorem angle_size (inf : Bool) (b m : ℕ) : 0 ≤ angle inf b m ∧ angle inf b m ≤ 2 := by
  unfold angle
  split
  · constructor <;> linarith [Real.pi_pos, Real.pi_lt_d2]
  · exact ⟨arctan_nonneg.mpr (by positivity), (arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_d2])⟩

theorem two_scale {e : ℕ} (h : e ≤ 118) : Atan.Scale (2^e) ((2:ℝ)^e) := by
  have : (0:ℝ) ≤ 2^e/2^100 := by positivity
  exact ⟨by push_cast; linarith, by push_cast; linarith, Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) h⟩

/-- The constant term of the cubic with all that the series leaves out. -/
theorem constant_rough {e p q X : ℕ} (he : e ≤ 118) (hp : 0 < p) (hq : 0 < q) (hX : 0 < X) :
    |((2^e*value (AsIf.Atan.terms 6) (p*X) q/U : ℕ) : ℝ) - 2^e*arctan (p*X/q)| ≤ ((2^e/(13*2^52) + 1 : ℕ) : ℝ) + 2 := by
  have up : (0:ℝ) < U := by rw [U_real]; positivity
  have C2 : (2:ℝ)^e ≤ 2^118 := pow_le_pow_right₀ (by norm_num) he
  have C0 : (0:ℝ) < 2^e := by positivity
  have vn := value_near (a := p*X) (d := q) (Nat.mul_pos hp hX) hq (n := 6) (by norm_num)
  rw [show ((p*X : ℕ) : ℝ)/q = p*X/q by push_cast; rfl] at vn
  have r : rest 6 (min (p*X/q : ℝ) (1/16)) ≤ 1/(13*2^52) := by
    unfold rest
    calc _ ≤ (1/16:ℝ)/(2^(8*6)*(2*((6:ℕ):ℝ)+1)) := by gcongr; exact min_le_right _ _
      _ = _ := by norm_num
  generalize value (AsIf.Atan.terms 6) (p*X) q = V at *
  generalize rest 6 (min (p*X/q : ℝ) (1/16)) = ρ at *
  generalize arctan (p*X/q : ℝ) = T at *
  have f1 : ((2^e*V/U : ℕ) : ℝ) ≤ 2^e*(V/U) := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have f2 : (2:ℝ)^e*(V/U) < ((2^e*V/U : ℕ) : ℝ) + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (2^e*V) (by exact_mod_cast up)); push_cast; ring
  have t : (2:ℝ)^e/(13*2^52) < ((2^e/(13*2^52) : ℕ) : ℝ) + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (2^e) (show 0 < 13*2^52 by norm_num)); push_cast; norm_num
  have u5 : (2:ℝ)^e*(5/U) ≤ 1/16 := by
    calc (2:ℝ)^e*(5/U) ≤ 2^118*(5/U) := by gcongr
      _ ≤ _ := by rw [U_real]; norm_num
  have r' : (2:ℝ)^e*ρ ≤ 2^e/(13*2^52) := by
    calc (2:ℝ)^e*ρ ≤ 2^e*(1/(13*2^52)) := by gcongr
      _ = _ := by ring
  have x : |(2:ℝ)^e*(V/U) - 2^e*T| ≤ 2^e*(5/U) + 2^e*ρ := by
    rw [← mul_sub, abs_mul, abs_of_pos C0, ← mul_add]
    exact mul_le_mul_of_nonneg_left vn C0.le
  have x := abs_le.mp x
  push_cast
  rw [abs_le]
  constructor <;> linarith [x.1, x.2]

/-- `Atan.cubic_near` for a large scale. -/
theorem cubic_rough {e p q X B E i : ℕ} {c0 c1 c2 c3 : ℤ} (cub : Cubic (2^e) p q X c0 c1 c2 c3) (he : e ≤ 118)
    (hp : 0 < p) (hq : 0 < q) (hX : 2^23 ≤ X) (hi : i < B) (hB : Sweep.powers B ≤ 2^43) (EC : E ≤ 2^e) (E90 : E ≤ 2^90)
    (rem : ((2^e : ℕ) : ℝ)*((p*B)^4*(p*X)*q/(q*q+p*X*(p*X))^3 + (p*B)^5*q^5/(5*(q*q+p*X*(p*X))^5)) ≤ E) :
    |(cubicAt c0 c1 c2 c3 i : ℝ) - 2^e*arctan (((p*(X+i) : ℕ) : ℝ)/q)| ≤
      3*(Sweep.powers B : ℕ) + E + ((2^e/(13*2^52) + 1 : ℕ) : ℝ) + 8 := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = q*q + p*X*(p*X) := ⟨_, rfl⟩
  obtain ⟨-, SR, -, -⟩ := step_sizes hp hq hX hS
  rw [← SR] at rem
  obtain ⟨h0, h1, h2, h3⟩ := cub
  rw [← hS] at h1 h2 h3
  have cz := constant_rough he hp hq (show 0 < X by omega)
  obtain ⟨m1, m2, m3⟩ := coefs_near hp hq hX (two_scale he) hS rfl rfl
  have cT := taylor_near hp hq hX hi (two_scale he) hB EC E90 hS rfl rfl rfl rem
  have cub (v a b d e : ℕ) : (cubicAt v a (-b) ((d:ℤ) - e) i : ℝ) = v + a*i - b*(i*i) + (d-e)*(i*i*i) := by
    unfold cubicAt; push_cast; ring
  rw [h0, h1, h2, h3, cub]
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have iB : (i:ℝ) ≤ B := by exact_mod_cast hi.le
  generalize ((2^e*value (AsIf.Atan.terms 6) (p*X) q/U : ℕ) : ℝ) = V at *
  generalize ((2^e/(13*2^52) + 1 : ℕ) : ℝ) = ρ at *
  generalize ((2^e*p*q/S : ℕ) : ℝ) = d1 at *
  generalize ((2^e*p*q/S*(p*(p*X))/S : ℕ) : ℝ) = d2 at *
  generalize ((2^e*p*q/S*(p*(p*X))/S*(p*(p*X))/S : ℕ) : ℝ) = d3 at *
  generalize ((2^e*p*q/S*(p*p*(q*q))/(3*(S*S)) : ℕ) : ℝ) = e3 at *
  generalize (2:ℝ)^e = c at *
  generalize c*arctan (((p*(X+i) : ℕ) : ℝ)/q) = T at *
  generalize c*arctan (p*X/q : ℝ) = T0 at *
  generalize c*(p*q/S : ℝ)*(p*(p*X)/S)*(p*(p*X)/S) - c*(p*q/S)*(p*q/S*(p*q/S)/3) = k3 at *
  generalize c*(p*q/S : ℝ)*(p*(p*X)/S) = k2 at *
  generalize c*(p*q/S : ℝ) = k1 at *
  have pw : ((Sweep.powers B : ℕ) : ℝ) = 1 + B + B*B + B*B*B := by unfold Sweep.powers; push_cast; rfl
  have n1 : |(d1 - k1)*(i:ℝ)| ≤ 2*B := by
    rw [abs_mul, abs_of_nonneg i0]; gcongr
  have n2 : |(d2 - k2)*((i:ℝ)*i)| ≤ 2*(B*B) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ i*i by positivity)]; gcongr
  have n3 : |(d3 - e3 - k3)*((i:ℝ)*i*i)| ≤ 2*(B*B*B) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ i*i*i by positivity)]; gcongr
  have n1 := abs_le.mp n1
  have n2 := abs_le.mp n2
  have n3 := abs_le.mp n3
  have cT := abs_le.mp cT
  have cz := abs_le.mp cz
  have B0 : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have p2 : (0:ℝ) ≤ B*B := by positivity
  have p3 : (0:ℝ) ≤ B*B*B := by positivity
  rw [pw, abs_le]
  constructor <;> linarith [n1.1, n1.2, n2.1, n2.2, n3.1, n3.2, cT.1, cT.2, cz.1, cz.2]

/-- What a run proves about the real function. -/
theorem run_margin {u : Run} (ok : u.ok = true) (clear : u.clear (Packed.moments (28+6*u.k) u.k) = true) {m : ℕ}
    (lo : u.lo ≤ m) (hi : m < u.hi) (hl : m ∉ u.skip) : ∀ z : ℤ, z % 2 = 1 →
      (u.margin : ℝ) ≤ |ratio u.inf u.b m*2^200 - z*2^(200-u.h)| := by
  simp only [Run.ok, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, -⟩, -⟩, k13⟩, -⟩, -⟩, k10⟩, k⟩ := ok
  obtain ⟨Z, c0, c1, c2, c3, z1, z2, z3, ⟨a0, a1, a2, a3, quot, c3F, good⟩, far⟩ :=
    run_cubic clear (k3.trans lo) (hi.trans_le k4) hl
  obtain ⟨i, rfl⟩ : ∃ i, m = Z + i := ⟨m-Z, by omega⟩
  rw [Nat.add_sub_cancel_left] at far
  have hZ : 2^23 ≤ Z := k2.trans z1
  have iB : i < 2^u.k := by omega
  have e118 : u.e ≤ 118 := Nat.min_le_left _ _
  have full : u.e + u.r = u.full := by unfold Run.r; have : u.e ≤ u.full := Nat.min_le_right _ _; omega
  obtain ⟨T, hT⟩ : ∃ T, T = angle u.inf u.b (Z+i) := ⟨_, rfl⟩
  -- The cubic of the arctangent.
  have near : |(cubicAt a0 a1 a2 a3 i : ℝ) - 2^u.e*T| ≤ 3*(Sweep.powers (2^u.k) : ℕ) + u.E + (u.rest : ℕ) + 8 := by
    cases inf : u.inf with
    | true =>
      rw [inf] at good hT
      obtain ⟨rfl, rfl, rfl, rfl⟩ := good
      have hT : T = π/2 := hT
      have h := abs_le.mp halfPi_near
      have up : (0:ℝ) < U := by rw [U_real]; positivity
      have f1 : ((2^u.e*halfPi/U : ℕ) : ℝ) ≤ 2^u.e*(halfPi/U) := by
        refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
      have f2 : (2:ℝ)^u.e*(halfPi/U) < ((2^u.e*halfPi/U : ℕ) : ℝ) + 1 := by
        refine lt_of_eq_of_lt ?_ (div_lt_next (2^u.e*halfPi) (by exact_mod_cast up)); push_cast; ring
      have p : (2:ℝ)^u.e ≤ 2^118 := pow_le_pow_right₀ (by norm_num) e118
      have q : (2:ℝ)^u.e*(1/U) ≤ 1 := by
        rw [U_real]
        calc (2:ℝ)^u.e*(1/2^128) ≤ 2^118*(1/2^128) := by gcongr
          _ ≤ 1 := by norm_num
      have a := mul_le_mul_of_nonneg_left h.1 (show (0:ℝ) ≤ 2^u.e by positivity)
      have b := mul_le_mul_of_nonneg_left h.2 (show (0:ℝ) ≤ 2^u.e by positivity)
      have P0 : (0:ℝ) ≤ (Sweep.powers (2^u.k) : ℕ) := Nat.cast_nonneg _
      have E0 : (0:ℝ) ≤ u.E := Nat.cast_nonneg _
      have R0 : (0:ℝ) ≤ u.rest := Nat.cast_nonneg _
      have c (N : ℕ) : (cubicAt (N : ℤ) 0 0 0 i : ℝ) = N := by unfold cubicAt; push_cast; ring
      rw [c, hT, abs_le]
      constructor <;> linarith
    | false =>
      rw [inf] at good hT k
      simp only [Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at k
      obtain ⟨⟨⟨-, k5⟩, k8⟩, k9⟩ := k
      have hT : T = arctan (((top u.b*(Z+i) : ℕ) : ℝ)/bot u.b) := hT
      have cub : Cubic (2^u.e) (top u.b) (bot u.b) Z a0 a1 a2 a3 := good
      have n := cubic_rough cub e118 (top_pos _) (bot_pos _) hZ (i := i) (B := 2^u.k) (E := u.E) iB k10 k8 k9
        (rem_real (Z := u.X + u.n*2^u.k) (top_pos _) (bot_pos _) z1 (by omega) k5)
      rwa [← hT] at n
  have qn := quot_near quot (i := i) (by omega) c3F
  have ZR : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have iB' : (i:ℝ) ≤ 2^u.k := by exact_mod_cast iB.le
  have M0 : (0:ℝ) < Z+i := by positivity
  have lo0 : (0:ℝ) < u.lo := by exact_mod_cast (show 0 < u.lo by omega)
  have loM : (u.lo:ℝ) ≤ Z+i := by exact_mod_cast lo
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 3*(Sweep.powers (2^u.k) : ℕ) + u.E + (u.rest : ℕ) + 8 := ⟨_, rfl⟩
  rw [← hG] at near
  have G0 : 0 ≤ G := le_trans (abs_nonneg _) near
  have pw : ((Sweep.powers (2^u.k) : ℕ) : ℝ) = 1 + 2^u.k + 2^u.k*2^u.k + 2^u.k*2^u.k*2^u.k := by
    unfold Sweep.powers; push_cast; rfl
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (cubicAt c0 c1 c2 c3 i : ℝ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (cubicAt a0 a1 a2 a3 i : ℝ) := ⟨_, rfl⟩
  rw [← hP, ← hA] at qn
  rw [← hA] at near
  -- The cubic of the quotient.
  have total : |P - 2^u.full*T/(Z+i)| ≤ u.slack := by
    have R0 : (0:ℝ) < 2^u.r := by positivity
    have e : P - 2^u.full*T/(Z+i) = ((P*(Z+i) - 2^u.r*A) + 2^u.r*(A - 2^u.e*T))/(Z+i) := by
      rw [← full, pow_add]; field_simp; ring
    have b1 : |2^u.r*(A - 2^u.e*T)| ≤ 2^u.r*G := by rw [abs_mul, abs_of_pos R0]; gcongr
    have b2 : (Z:ℝ)*(1 + i + i*i + i*i*i) + u.F*(i:ℝ)^4 ≤ (Z+i)*(Sweep.powers (2^u.k) : ℕ) + u.F*(2^u.k)^4 := by
      rw [pw]
      have : (Z:ℝ) ≤ Z+i := by linarith
      gcongr
    push_cast at qn
    have f1 := (div_lt_next (u.F*(2^u.k)^4) (show 0 < u.lo by omega)).le
    have f2 := (div_lt_next (2^u.r*(3*Sweep.powers (2^u.k) + u.E + u.rest + 8)) (show 0 < u.lo by omega)).le
    have sl : (u.slack : ℝ) = (Sweep.powers (2^u.k) : ℕ) + ((u.F*(2^u.k)^4/u.lo : ℕ) : ℝ) +
        ((2^u.r*(3*Sweep.powers (2^u.k) + u.E + u.rest + 8)/u.lo : ℕ) : ℝ) + 2 := by
      unfold Run.slack; push_cast; rfl
    have g1 : u.F*(2^u.k:ℝ)^4/(Z+i) ≤ ((u.F*(2^u.k)^4/u.lo : ℕ) : ℝ) + 1 := by
      refine le_trans ?_ f1
      push_cast
      gcongr
    have g2 : 2^u.r*G/(Z+i) ≤ ((2^u.r*(3*Sweep.powers (2^u.k) + u.E + u.rest + 8)/u.lo : ℕ) : ℝ) + 1 := by
      refine le_trans ?_ f2
      push_cast
      rw [← hG]
      gcongr
    rw [e, abs_div, abs_of_pos M0, sl]
    calc _ ≤ ((Z+i)*(Sweep.powers (2^u.k) : ℕ) + u.F*(2^u.k)^4 + 2^u.r*G)/(Z+i) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add (qn.trans b2) b1)
      _ = (Sweep.powers (2^u.k) : ℕ) + u.F*(2^u.k:ℝ)^4/(Z+i) + 2^u.r*G/(Z+i) := by field_simp
      _ ≤ _ := by linarith
  intro z hz
  have far := far z hz
  have far : (u.D:ℝ) ≤ |P - z*2^(26+3*u.k)| := by
    have : ((u.D : ℤ) : ℝ) ≤ ((|cubicAt c0 c1 c2 c3 i - z*2^(26+3*u.k)| : ℤ) : ℝ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast far
    push_cast at this; rw [hP]; exact this
  have mg : (u.margin : ℝ) = (u.D - u.slack)*2^(200-(26+3*u.k+u.h)) := by
    unfold Run.margin Run.unit; rw [Nat.cast_mul, Nat.cast_sub k13]; push_cast; rfl
  have step : (u.D:ℝ) - u.slack ≤ |2^u.full*T/(Z+i) - z*2^(26+3*u.k)| := by
    have := abs_sub_le P (2^u.full*T/(Z+i)) (z*2^(26+3*u.k))
    linarith
  have e : ratio u.inf u.b (Z+i)*2^200 - z*2^(200-u.h) =
      (2^u.full*T/(Z+i) - z*2^(26+3*u.k))*2^(200-(26+3*u.k+u.h)) := by
    have e1 : (2:ℝ)^200 = 2^(26+3*u.k+u.h)*2^(200-(26+3*u.k+u.h)) := by rw [← pow_add]; congr 1; omega
    have e2 : (2:ℝ)^(200-u.h) = 2^(26+3*u.k)*2^(200-(26+3*u.k+u.h)) := by rw [← pow_add]; congr 1; omega
    have e3 : (2:ℝ)^u.full = 2^(26+3*u.k+u.h)*2^shift u.b := by unfold Run.full; rw [pow_add]
    unfold ratio
    rw [← hT, e1, e2, e3]; push_cast; ring
  rw [mg, e, abs_mul, abs_of_pos (show (0:ℝ) < 2^(200-(26+3*u.k+u.h)) by positivity)]
  gcongr

/-- A floor of a scaled number. -/
theorem scaled_floor {N s m : ℕ} {t d e : ℝ} (hm : 0 < m) (h : |t - N| ≤ d) (small : d*2^s/m + 1 ≤ e) :
    |t*2^s/m - ((N*2^s/m : ℕ) : ℝ)| ≤ e := by
  have M : (0:ℝ) < m := by exact_mod_cast hm
  have f1 : ((N*2^s/m : ℕ) : ℝ) ≤ N*2^s/m := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; rfl
  have f2 : (N:ℝ)*2^s/m < ((N*2^s/m : ℕ) : ℝ) + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (N*2^s) hm); push_cast; rfl
  have a : |t*2^s/m - N*2^s/m| ≤ d*2^s/m := by
    rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos M, abs_of_pos (show (0:ℝ) < 2^s by positivity)]
    gcongr
  have a := abs_le.mp a
  rw [abs_le]
  constructor <;> linarith [a.1, a.2]

/-- The integer result with twelve terms. -/
theorem exact_near {b m : ℕ} (b0 : 114 ≤ b) (m1 : 2^23 ≤ m) :
    |ratio false b m*2^200 - AtOver.exact b m| ≤ 2^100 := by
  have M0 : 0 < m := by omega
  have M : (0:ℝ) < m := by exact_mod_cast M0
  have MR : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have v := value_near (Nat.mul_pos (top_pos b) M0) (bot_pos b) (n := 12) le_rfl
  have eU : U = 2^128 := by decide +kernel
  unfold AtOver.exact ratio
  have ang : angle false b m = arctan (((top b*m : ℕ) : ℝ)/bot b) := rfl
  rw [← ang] at v
  have B : (0:ℝ) < bot b := by exact_mod_cast bot_pos b
  -- The rest of the series, divided by the significand.
  have r : rest 12 (min (((top b*m : ℕ) : ℝ)/bot b) (1/16))*2^shift b/m ≤ 1/2^96/25 := by
    unfold rest shift
    rcases Nat.lt_or_ge 126 b with c | c
    · rw [show Nat.ble b 126 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, Bool.cond_false]
      calc _ ≤ (1/16:ℝ)/(2^(8*12)*(2*(12:ℕ)+1))*2^23/2^23 := by gcongr; exact min_le_right _ _
        _ ≤ _ := by norm_num
    · rw [Nat.ble_eq.mpr c, Bool.cond_true]
      have t : top b = 1 := by unfold top; rw [Nat.ble_eq.mpr (by omega)]; rfl
      have q : bot b = 2^(150-b) := by unfold bot; rw [Nat.ble_eq.mpr (by omega)]; rfl
      calc _ ≤ (((top b*m : ℕ) : ℝ)/bot b)/(2^(8*12)*(2*(12:ℕ)+1))*2^(150-b)/m := by gcongr; exact min_le_left _ _
        _ = 1/2^96/25 := by rw [t, q]; push_cast; field_simp; norm_num
        _ ≤ _ := le_rfl
  generalize value (terms 12) (top b*m) (bot b) = V at *
  generalize rest 12 (min (((top b*m : ℕ) : ℝ)/bot b) (1/16)) = ρ at *
  have e : 2^200*V/U = 2^72*V := by
    rw [eU, show 2^200*V = 2^72*V*2^128 by ring, Nat.mul_div_cancel _ (by positivity)]
  rw [e]
  have d : |angle false b m*2^200 - ((2^72*V : ℕ) : ℝ)| ≤ (5/2^128 + ρ)*2^200 := by
    have : angle false b m*2^200 - ((2^72*V : ℕ) : ℝ) = (angle false b m - V/U)*2^200 := by
      rw [U_real]; push_cast; norm_num; ring
    rw [this, abs_mul, abs_of_pos (show (0:ℝ) < 2^200 by positivity), abs_sub_comm, ← U_real]
    gcongr
  have s : (2:ℝ)^shift b ≤ 2^36 := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    unfold shift; (cases Nat.ble b 126 <;> simp); omega
  have w := scaled_floor (s := shift b) (e := 2^100) M0 d (by
    have : (5/2^128 + ρ)*2^200*2^shift b/m = 5*2^72*2^shift b/m + ρ*2^shift b/m*2^200 := by ring
    rw [this]
    calc 5*2^72*2^shift b/(m:ℝ) + ρ*2^shift b/m*2^200 + 1 ≤ 5*2^72*2^36/2^23 + 1/2^96/25*2^200 + 1 := by gcongr
      _ ≤ 2^100 := by norm_num)
  rwa [show angle false b m*2^shift b/m*2^200 = angle false b m*2^200*2^shift b/m by ring]

theorem exactTop_near {b m : ℕ} (b0 : 127 ≤ b) (m1 : 2^23 ≤ m) :
    |ratio true b m*2^200 - exactTop m| ≤ 2^100 := by
  have M0 : 0 < m := by omega
  have MR : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have eU : U = 2^128 := by decide +kernel
  have h := halfPi_near
  unfold exactTop ratio
  have s : shift b = 23 := by
    unfold shift; rw [show Nat.ble b 126 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega]; rfl
  have ang : angle true b m = π/2 := rfl
  rw [s, ang]
  have e : 2^200*halfPi/U = 2^72*halfPi := by
    rw [eU, show 2^200*halfPi = 2^72*halfPi*2^128 by ring, Nat.mul_div_cancel _ (by positivity)]
  rw [e]
  have d : |π/2*2^200 - ((2^72*halfPi : ℕ) : ℝ)| ≤ 2^72 := by
    have : π/2*2^200 - ((2^72*halfPi : ℕ) : ℝ) = (π/2 - halfPi/U)*2^200 := by
      rw [U_real]; push_cast; norm_num; ring
    rw [this, abs_mul, abs_of_pos (show (0:ℝ) < 2^200 by positivity), abs_sub_comm]
    calc _ ≤ 1/(U:ℝ)*2^200 := by gcongr
      _ = _ := by rw [U_real]; norm_num
  have w := scaled_floor (s := 23) (e := 2^100) M0 d (by
    calc (2:ℝ)^72*2^23/m + 1 ≤ 2^72*2^23/2^23 + 1 := by gcongr
      _ ≤ _ := by norm_num)
  rwa [show π/2*2^23/(m:ℝ)*2^200 = π/2*2^200*2^23/m by ring]

end AsIfReal.AtOver

namespace AsIfReal.AtOver
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.AtOver Real
open AsIfReal.Atan AsIfReal.Softsign
open AsIf.Atan (U halfPi value terms top bot Cubic atanHalf halfSum halfHi halfLo)
open AsIf.Sincos (Fits)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

variable {r p d : DF} {a b : W}

/-! ### `arctan x / x` -/

theorem arctan_ge {x : ℝ} (hx : 0 ≤ x) : x/(1+x^2) ≤ arctan x := by
  have t0 : 0 ≤ arctan x := arctan_nonneg.mpr hx
  have e : x/(1+x^2) = sin (arctan x)*cos (arctan x) := by
    rw [sin_arctan, cos_arctan, div_mul_div_comm, mul_one, Real.mul_self_sqrt (by positivity)]
  rw [e]
  calc sin (arctan x)*cos (arctan x) ≤ arctan x*1 :=
        mul_le_mul (Real.sin_le t0) (Real.cos_le_one _) (Real.cos_arctan_pos x).le t0
    _ = _ := mul_one _

theorem arctan_le {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  have l := (abs_le.mp (arctan_lipschitz x 0)).2
  rwa [arctan_zero, _root_.sub_zero, _root_.sub_zero, abs_of_nonneg hx] at l

/-- `arctan(x)/x` decreases. -/
theorem quotient_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : arctan y/y ≤ arctan x/x := by
  have hy : 0 < y := hx.trans_le h
  have p : 0 < 1 + y*x := by positivity
  have l := arctan_le (x := (y-x)/(1+y*x)) (div_nonneg (by linarith) p.le)
  rw [← arctan_sub_eq (a := y) (b := x) (by have := mul_pos hy hx; linarith)] at l
  have g : x/(1+y*x) ≤ arctan x := by
    refine le_trans ?_ (arctan_ge hx.le)
    apply div_le_div_of_nonneg_left hx.le (by positivity)
    have := mul_le_mul_of_nonneg_right h hx.le
    rw [pow_two]; linarith
  have k : (y-x)/(1+y*x)*x ≤ (y-x)*arctan x := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left g (by linarith)
  have := mul_le_mul_of_nonneg_right l hx.le
  rw [div_le_div_iff₀ hy hx]
  linarith

/-! ### The last rounding -/

/-- `far_all` with the subnormal numbers. -/
theorem far_low {y δ : ℝ} {h : ℕ} (hh : h ≤ 150) (lo : h = 150 ∨ 2^24 ≤ y*2^h) (hi : y*2^h ≤ 2^25)
    (sm : δ ≤ 1/2) (odd : ∀ z : ℤ, z % 2 = 1 → δ ≤ |y*2^h - z|) (i : ℕ) : δ ≤ |y - cut i| * 2^h := by
  rcases lo with rfl | lo
  · obtain ⟨M, E, e, -, -, lb⟩ := mid_spec i
    have c : cut i*2^150 = (2*M+1)*2^E := by unfold cut; rw [e]; push_cast; field_simp
    have s : |y - cut i| * 2^150 = |y*2^150 - cut i*2^150| := by
      rw [← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^150 by positivity)]
    rw [s, c]
    rcases lb with rfl | lb
    · have := odd (2*M+1) (by omega)
      push_cast at this; rwa [pow_zero, mul_one]
    rcases Nat.eq_zero_or_pos E with rfl | pos
    · have := odd (2*M+1) (by omega)
      push_cast at this; rwa [pow_zero, mul_one]
    · have m : (2:ℝ)^23 ≤ M := by exact_mod_cast lb
      have p : (2:ℝ)^1 ≤ 2^E := pow_le_pow_right₀ (by norm_num) pos
      have : (2*(2:ℝ)^23+1)*2^1 ≤ (2*M+1)*2^E := by gcongr
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      norm_num at this hi ⊢; linarith
  · exact far_all hh lo hi sm odd i

/-- The rounding of `s` is the rounding of a close `v` that is far enough from the midpoints. The distances are for
`v*2^j`, in units of `2^-200`. -/
theorem round_near {s v t : ℝ} {w : W} {h j D e : ℕ} (r : Nearest s w) (ht : t = v*2^j) (hj : h+j ≤ 150)
    (near : |s - v| * 2^j*2^200 ≤ e) (room : e < D) (small : 4*D ≤ 2^(200-h))
    (low : h+j = 150 ∨ (2:ℝ)^24*2^(200-h) ≤ t*2^200) (high : t*2^200 ≤ (2:ℝ)^25*2^(200-h))
    (odd : ∀ z : ℤ, z % 2 = 1 → (D:ℝ) ≤ |t*2^200 - z*2^(200-h)|) : Nearest v w := by
  have H : (2:ℝ)^200 = 2^h*2^(200-h) := by rw [← pow_add]; congr 1; omega
  have G : (0:ℝ) < 2^(200-h) := by positivity
  have J : (0:ℝ) < 2^j*2^200 := by positivity
  have e1 : t*2^200 = v*2^(h+j)*2^(200-h) := by rw [ht, H, pow_add]; ring
  rw [e1] at low high odd
  have small : 4*(D:ℝ) ≤ 2^(200-h) := by exact_mod_cast small
  have sm : (D:ℝ)/2^(200-h) ≤ 1/2 := by rw [div_le_iff₀ G]; linarith
  have far := far_low hj (low.imp id fun l => le_of_mul_le_mul_right l G) (le_of_mul_le_mul_right high G) sm
    fun z hz => by
      rw [div_le_iff₀ G]
      refine (odd z hz).trans (le_of_eq ?_)
      rw [← sub_mul, abs_mul, abs_of_pos G]
  refine nearest_far r (ε := D/(2^j*2^200)) ?_ fun i => ?_
  · rw [lt_div_iff₀ J, ← mul_assoc]
    exact near.trans_lt (by exact_mod_cast room)
  · have f := far i
    rw [div_le_iff₀ J]
    rw [div_le_iff₀ G] at f
    refine f.trans (le_of_eq ?_)
    rw [H, pow_add]; ring

/-- Two numbers between the same midpoints round to the same word. -/
theorem nearest_same {s y : ℝ} {w : W} {h : ℕ} {z : ℤ} (r : Nearest s w) (hh : h ≤ 150)
    (lo : h = 150 ∨ (2^24 ≤ s*2^h ∧ 2^24 ≤ y*2^h)) (s1 : s*2^h ≤ 2^25) (y1 : y*2^h ≤ 2^25)
    (sl : 2*(z:ℝ)-1 < s*2^h) (su : s*2^h < 2*z+1) (yl : 2*(z:ℝ)-1 < y*2^h) (yu : y*2^h < 2*z+1) : Nearest y w := by
  have G : (0:ℝ) < 2^h := by positivity
  -- No midpoint lies between them.
  have none (i : ℕ) (a : min s y ≤ cut i) (b : cut i ≤ max s y) : False := by
    obtain ⟨t, ht⟩ : ∃ t, t = cut i*2^h := ⟨_, rfl⟩
    have lt {k : ℝ} (hs : k < s*2^h) (hy : k < y*2^h) : k < t := by
      rw [ht]
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right a G.le)
      rcases min_choice s y with c | c <;> rw [c] <;> assumption
    have gt {k : ℝ} (hs : s*2^h < k) (hy : y*2^h < k) : t < k := by
      rw [ht]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right b G.le) ?_
      rcases max_choice s y with c | c <;> rw [c] <;> assumption
    have le {k : ℝ} (hs : k ≤ s*2^h) (hy : k ≤ y*2^h) : k ≤ t := by
      rw [ht]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right a G.le)
      rcases min_choice s y with c | c <;> rw [c] <;> assumption
    have ge {k : ℝ} (hs : s*2^h ≤ k) (hy : y*2^h ≤ k) : t ≤ k := by
      rw [ht]
      refine le_trans (mul_le_mul_of_nonneg_right b G.le) ?_
      rcases max_choice s y with c | c <;> rw [c] <;> assumption
    have l := lt sl yl
    have u := gt su yu
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (min (t - (2*z-1)) (2*z+1-t)) (1/2) := ⟨_, rfl⟩
    have d0 : 0 < δ := by rw [hδ]; exact lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
    have d1 : δ ≤ t - (2*z-1) := by rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
    have d2 : δ ≤ 2*z+1-t := by rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
    have f := far_low (y := cut i) (δ := δ) hh (lo.imp id fun c => ht ▸ le c.1 c.2) (ht ▸ ge s1 y1)
      (by rw [hδ]; exact min_le_right _ _) (fun k hk => by
        rw [← ht, le_abs]
        rcases lt_or_ge k (2*z) with c | c
        · left
          have : (k:ℝ) ≤ 2*z-1 := by exact_mod_cast (show k ≤ 2*z-1 by omega)
          linarith
        · right
          have : (2*z+1:ℝ) ≤ k := by exact_mod_cast (show 2*z+1 ≤ k by omega)
          linarith) i
    rw [_root_.sub_self, abs_zero, zero_mul] at f
    linarith
  refine ⟨r.1, fun i hi => ?_⟩
  rw [r.2 i hi]
  have n := none i
  have ns : cut i ≠ s := fun e => n (e ▸ min_le_left _ _) (e ▸ le_max_left _ _)
  have ny : cut i ≠ y := fun e => n (e ▸ min_le_right _ _) (e ▸ le_max_right _ _)
  have : cut i < s ↔ cut i < y := by
    constructor <;> intro c <;> by_contra g <;> rw [not_lt] at g
    · exact n ((min_le_right _ _).trans g) (c.le.trans (le_max_left _ _))
    · exact n ((min_le_left _ _).trans g) (c.le.trans (le_max_right _ _))
  simp only [ns, ny, false_and, or_false, this]

theorem nearest_pair {o : DF} (f1 : finite o.hi) (f2 : finite o.lo) (pos : 0 < realPair o) :
    Nearest (realPair o) (fadd o.hi o.lo) := by
  rcases Softsign.nearest_sum f1 f2 pos.ne' with ⟨_, n⟩ | ⟨neg, _⟩
  · exact n
  · exact absurd neg (not_lt.mpr pos.le)

/-! ### The branches -/

/-- The polynomial against the series of the arctangent. -/
theorem horner_near {Z : ℚ} {y : ℝ} (z0 : 0 ≤ (Z:ℝ)) (z1 : (Z:ℝ) ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    |((Stage.horner atanHalf Z : ℚ) : ℝ) - ser 12 y| ≤ 12*(1/2^159 + |(Z:ℝ)-y|) := by
  have len : atanHalf.length = 12 := by decide +kernel
  rw [horner_sum, len]
  unfold ser
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ i ∈ Finset.range 12, |((atanHalf.getD i 0 : ℤ) : ℝ)/2^160*(Z:ℝ)^i -
      (-1)^i*(y^i/(2*i+1))| ≤ 1/2^159 + |(Z:ℝ)-y| := by
    intro i hi
    have c := (Rat.cast_le (K := ℝ)).mpr (half_check i (Finset.mem_range.mp hi))
    push_cast at c
    have p := abs_pow_sub_pow_le (Z:ℝ) y i
    have m : max |(Z:ℝ)| |y| ^ (i-1) ≤ 1 := by
      rw [abs_of_nonneg z0, abs_of_nonneg y0]
      exact pow_le_one₀ (le_max_of_le_left z0) (max_le z1 y1)
    have q : |(-1:ℝ)^i*(1/(2*i+1))*((Z:ℝ)^i - y^i)| ≤ |(Z:ℝ)-y| := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
      calc _ ≤ 1/(2*(i:ℝ)+1)*(|(Z:ℝ)-y| * i*1) := by
            gcongr; exact p.trans (by gcongr)
        _ = |(Z:ℝ)-y| * (i/(2*i+1)) := by ring
        _ ≤ |(Z:ℝ)-y| * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            have : (0:ℝ) ≤ i := Nat.cast_nonneg i
            linarith
        _ = _ := mul_one _
    have s : |(((atanHalf.getD i 0 : ℤ) : ℝ)/2^160 - (-1)^i*(1/(2*i+1)))*(Z:ℝ)^i| ≤ 1/2^159 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg z0 i)]
      calc _ ≤ 1/2^159*(1:ℝ) := by gcongr; exact pow_le_one₀ z0 z1
        _ = _ := mul_one _
    rw [show ((atanHalf.getD i 0 : ℤ) : ℝ)/2^160*(Z:ℝ)^i - (-1)^i*(y^i/(2*i+1)) =
      (((atanHalf.getD i 0 : ℤ) : ℝ)/2^160 - (-1)^i*(1/(2*i+1)))*(Z:ℝ)^i +
        (-1)^i*(1/(2*i+1))*((Z:ℝ)^i - y^i) by ring]
    exact (abs_add_le _ _).trans (add_le_add s q)
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_rfl

theorem within_of_real {x r : ℚ} (h : |(x:ℝ)| ≤ (r:ℝ)) : Model.Within x r := by
  rw [abs_le] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- `x ≤ 1/8`. -/
theorem small_near (fa : finite a) (lo : 1/2^13 ≤ real a) (hi : real a ≤ 1/8) :
    let o := tail (asif_df_2prod a a)
    finite o.hi ∧ finite o.lo ∧ |realPair o - arctan (real a)/real a| ≤ 19/2^49 := by
  intro o
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have sq : |real a*real a| = real a*real a := abs_of_pos (mul_pos x0 x0)
  have s1 : real a*real a ≤ 1/64 := by
    calc real a*real a ≤ 1/8*(1/8) := by gcongr
      _ = _ := by norm_num
  have s0 : 1/2^26 ≤ real a*real a := by
    calc (1:ℝ)/2^26 = 1/2^13*(1/2^13) := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨f1, f2, e, h1, l1⟩ := prod_real fa fa (by rw [sq]; exact s1.trans (by norm_num))
  rw [sq] at h1 l1
  have u : ((Model.unit : ℚ) : ℝ) = 2^160 := by unfold Model.unit; push_cast; rfl
  have fit : Fits (asif_df_2prod a a) zHi zLo := by
    refine ⟨f1, f2, AsIf.Atan.in_of_within0 (within_of_real ?_), AsIf.Atan.in_of_within0 (within_of_real ?_)⟩
    · rw [← Softsign.real_rv]
      have := abs_near h1
      rw [sq] at this
      push_cast; rw [u]; norm_num at this s1 ⊢; linarith
    · rw [← Softsign.real_rv]
      push_cast; rw [u]; norm_num at l1 s1 ⊢; linarith
  obtain ⟨g1, g2, -, near⟩ := tail_near fit
  refine ⟨g1, g2, ?_⟩
  have near := cast_within near
  push_cast at near
  rw [cast_sum] at near
  have z : ((AsIf.Sincos.sum (asif_df_2prod a a) : ℚ) : ℝ) = dv (asif_df_2prod a a) := cast_sum _
  have e' := abs_le.mp e
  have hn := horner_near (Z := AsIf.Sincos.sum (asif_df_2prod a a)) (y := real a*real a)
    (by rw [z]; norm_num at e' s0 ⊢; linarith [e'.1]) (by rw [z]; norm_num at e' s1 ⊢; linarith [e'.2])
    (by positivity) (s1.trans (by norm_num))
  rw [z] at hn
  have sr := arctan_series_pos x0.le (hi.trans_lt (by norm_num)) 12
  rw [pow_two] at sr
  have tl : |ser 12 (real a*real a) - arctan (real a)/real a| ≤ 1/2^70 := by
    rw [show ser 12 (real a*real a) - arctan (real a)/real a =
      -(arctan (real a) - real a*ser 12 (real a*real a))/real a by field_simp; ring, abs_div, abs_neg, abs_of_pos x0,
      div_le_iff₀ x0]
    refine sr.trans ?_
    calc real a^(2*12+1)/(2*((12:ℕ):ℝ)+1) = real a^24/25*real a := by push_cast; ring
      _ ≤ (1/8)^24/25*real a := by gcongr
      _ ≤ 1/2^70*real a := by apply mul_le_mul_of_nonneg_right _ x0.le; norm_num
  have a1 := abs_sub_le (realPair o) ((Stage.horner atanHalf (AsIf.Sincos.sum (asif_df_2prod a a)) : ℚ) : ℝ)
    (ser 12 (real a*real a))
  have a2 := abs_sub_le (realPair o) (ser 12 (real a*real a)) (arctan (real a)/real a)
  have hn := hn.trans (show _ ≤ 12*((1:ℝ)/2^159 + 1/2^150) by gcongr)
  refine a2.trans ((add_le_add (a1.trans (add_le_add near hn)) tl).trans ?_)
  norm_num

/-- A pair close to `y`, divided by `x`. -/
theorem div_near {y E : ℝ} (fa : finite a) (lo : 1/2^4 ≤ real a) (hi : real a ≤ 2^58) (hr : Ok r)
    (near : |realPair r - y| ≤ E) (y0 : 1/10 ≤ y) (y1 : y ≤ 2) (e1 : E ≤ 1/2^42) :
    let o := asif_df_div r ⟨a, 0#32⟩
    Ok o ∧ (∃ x, Alg.Pair x o) ∧ |realPair o - y/real a| ≤ (141/10/2^49*y + E + 1/2^80)/real a := by
  intro o
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨-, o2, -, o4, -⟩ := one_word
  have small := hr.small
  have near' := abs_le.mp near
  have hP : realPair r = real r.hi + real r.lo := rfl
  have sl := abs_le.mp small
  have big : |real r.hi| ≤ (y + 1/2^42)*(1+1/2^23) ∧ 1/2^4 ≤ real r.hi := by
    have h := abs_add_le (real r.hi + real r.lo) (-real r.lo)
    rw [abs_neg, add_neg_cancel_right, ← hP, abs_of_nonneg (show 0 ≤ realPair r by linarith)] at h
    refine ⟨by linarith, ?_⟩
    have := le_abs_self (real r.hi)
    linarith
  obtain ⟨ok, norm, e⟩ := df_div_pair (r := r) (d := ⟨a, 0#32⟩) hr ⟨fa, o2, by
    change |real 0#32| ≤ _; rw [o4, abs_zero]; positivity⟩ lo hi (big.2.trans (le_abs_self _)) (big.1.trans (by linarith))
  refine ⟨ok, norm, ?_⟩
  have dd : dv (⟨a, 0#32⟩ : DF) = real a := by unfold dv; dsimp only; rw [o4, add_zero]
  rw [dd] at e
  have e : |real a*realPair o - realPair r| ≤ (7/2^48 + 1/2^53)*|real r.hi| := e
  have t := abs_sub_le (real a*realPair o) (realPair r) y
  rw [show realPair o - y/real a = (real a*realPair o - y)/real a by field_simp, abs_div, abs_of_pos x0]
  gcongr
  refine t.trans ((add_le_add (e.trans (mul_le_mul_of_nonneg_left big.1 (by positivity))) near).trans ?_)
  linarith

theorem half_pair_near : Ok halfPair ∧ |realPair halfPair - π/2| ≤ 1/2^49 := by
  have fin : finite halfPair.hi ∧ finite halfPair.lo ∧ fadd halfPair.hi halfPair.lo = halfPair.hi := by
    unfold finite; decide +kernel
  refine ⟨_root_.AsIfReal.Atanpi.ok_of_normal fin.1 fin.2.1 fin.2.2, ?_⟩
  have h := half_near
  have e : ((halfSum : ℚ) : ℝ) = realPair halfPair := by
    rw [show halfSum = AsIf.Sincos.sum halfPair by decide +kernel, cast_sum]
  rwa [e] at h

/-- `1/8 ≤ x ≤ 2^39`. -/
theorem mid_near (fa : finite a) (lo : 1/8 ≤ real a) (hi : real a ≤ 2^39) :
    let o := asif_df_div (asif_atan_pos_df a) ⟨a, 0#32⟩
    Ok o ∧ (∃ x, Alg.Pair x o) ∧ |realPair o - arctan (real a)/real a| ≤ (141/10/2^49*arctan (real a) + posErr (real a) + 1/2^80)/real a := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨f1, f2, n, near⟩ := atan_pos_near fa (le_trans (by norm_num) lo) hi
  have y0 : 1/10 ≤ arctan (real a) := by
    calc (1:ℝ)/10 ≤ (1/8)/(1+(1/8)^2) := by norm_num
      _ ≤ arctan (1/8) := arctan_ge (by norm_num)
      _ ≤ _ := arctan_mono lo
  refine div_near fa (le_trans (by norm_num) lo) (hi.trans (by norm_num)) (_root_.AsIfReal.Atanpi.ok_of_normal f1 f2 n) near y0
    ((arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_d2])) ?_
  unfold posErr
  split
  · refine coreErr_le.trans ?_
    calc (11+20*real a)/2^49 ≤ (11+20*1)/2^49 := by gcongr
      _ ≤ _ := by norm_num
  · rename_i c
    calc (11+15/real a)/2^47 ≤ (11+15/1)/2^47 := by gcongr; linarith
      _ ≤ _ := by norm_num

/-- `arctan x` for large `x`. -/
theorem arctan_large {x : ℝ} (x0 : 1 ≤ x) : |arctan x - (π/2 - 1/x)| ≤ 1/x^3 := by
  have xp : 0 < x := by linarith
  have i := arctan_inv_of_pos xp
  have l := arctan_le (x := x⁻¹) (by positivity)
  have g := arctan_ge (x := x⁻¹) (by positivity)
  have e : x⁻¹ - x⁻¹/(1+x⁻¹^2) ≤ 1/x^3 := by
    have : x⁻¹ - x⁻¹/(1+x⁻¹^2) = 1/(x*(x^2+1)) := by field_simp; ring
    rw [this]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rw [i] at l g
  rw [one_div, abs_le]
  have : (0:ℝ) ≤ 1/x^3 := by positivity
  constructor <;> linarith

/-- `2^25 ≤ x ≤ 2^58`. -/
theorem wide_near (fa : finite a) (lo : 2^25 ≤ real a) (hi : real a ≤ 2^58) :
    let o := asif_df_div (asif_df_add_f halfPair (fdiv (fneg 0x3f800000#32) a)) ⟨a, 0#32⟩
    Ok o ∧ (∃ x, Alg.Pair x o) ∧ |realPair o - arctan (real a)/real a| ≤ 27/2^49/real a := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have x1 : 1 ≤ real a := le_trans (by norm_num) lo
  obtain ⟨o1, o2, o3, o4, -⟩ := one_word
  obtain ⟨ho, hn⟩ := half_pair_near
  have n1 : real (fneg 0x3f800000#32) = -1 := by rw [real_neg, o3]
  obtain ⟨fq, eq⟩ := quotient_wide (a := fneg 0x3f800000#32) (finite_neg o1) fa (le_trans (by norm_num) lo) hi (by rw [n1]; norm_num)
  rw [n1] at eq
  generalize fdiv (fneg 0x3f800000#32) a = q at *
  -- The quotient is `-1/x`.
  have m := abs_near eq
  have xq : |real a*real q| ≤ 1 + 1/2^23 := by rw [abs_neg, abs_one] at m; norm_num at m ⊢; linarith
  have qb : |real q + 1/real a| ≤ 1/2^48/2^25 *(1+1/2^10) * 2^24 := by
    rw [show real q + 1/real a = (real a*real q - -1)/real a by field_simp; ring, abs_div, abs_of_pos x0,
      div_le_iff₀ x0]
    refine eq.trans ?_
    calc 1/2^24 * |real a*real q| + 1/2^92 ≤ 1/2^24*(1+1/2^23) + 1/2^92 := by gcongr
      _ ≤ 1/2^48/2^25*(1+1/2^10)*2^24*2^25 := by norm_num
      _ ≤ _ := by gcongr
  have ix : 1/real a ≤ 1/2^25 := by gcongr
  have ix0 : 0 < 1/real a := by positivity
  have qs : |real q| ≤ 1/2^25*(1+1/2^10) := by
    have := abs_near (x := real q) (y := -(1/real a)) (d := 1/2^48/2^25*(1+1/2^10)*2^24) (by rwa [sub_neg_eq_add])
    rw [abs_neg, abs_of_pos ix0] at this
    norm_num at this ix ⊢; linarith
  have hw : real halfPair.hi = 13176795/2^23 ∧ |real halfPair.lo| ≤ 735/1000/2^24 := by
    have v : val halfPair.hi = 13176795*2^126 ∧ (val halfPair.lo).natAbs*1000*2^24 ≤ 735*2^149 := by decide +kernel
    constructor
    · unfold real; rw [v.1]; push_cast; norm_num
    · unfold real
      rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
      have : ((val halfPair.lo).natAbs:ℝ)*1000*2^24 ≤ 735*2^149 := by exact_mod_cast v.2
      norm_num at this ⊢; linarith
  have q' := abs_le.mp qs
  have hh : |real halfPair.hi| = 13176795/2^23 := by rw [hw.1]; exact abs_of_pos (by norm_num)
  have hs : |real halfPair.hi + real q| ≤ 158/100 ∧ 1 ≤ |real halfPair.hi + real q| := by
    rw [hw.1]; norm_num at q' ⊢
    rw [abs_of_nonneg (by linarith [q'.1])]
    constructor <;> linarith [q'.1, q'.2]
  obtain ⟨ok, t, t1, -, -, te⟩ := addf_real ho.hi ho.lo (ho.small.trans (by gcongr <;> norm_num)) fq
    (by rw [hh]; norm_num at qs ⊢; linarith) (by rw [hh]; norm_num at hs ⊢; linarith [hs.2])
  have far := arctan_large x1
  have cube : 1/real a^3 ≤ 1/2^75 := by
    calc 1/real a^3 ≤ 1/(2^25)^3 := by gcongr
      _ = _ := by norm_num
  have near : |realPair (asif_df_add_f halfPair q) - arctan (real a)| ≤ 9/2/2^49 := by
    have a1 : |dv (asif_df_add_f halfPair q) - (dv halfPair + real q)| ≤ 249/100/2^49 := by
      refine te.trans ?_
      calc 1/2^24*(1+1/2^20)*(|t| + |real halfPair.lo|) ≤
          1/2^24*(1+1/2^20)*(1/2^25*(1+1/2^10) + 735/1000/2^24) := by gcongr; exacts [t1.trans qs, hw.2]
        _ ≤ _ := by norm_num
    have s : realPair (asif_df_add_f halfPair q) - arctan (real a) =
        (dv (asif_df_add_f halfPair q) - (dv halfPair + real q)) + (realPair halfPair - π/2) + (real q + 1/real a) -
          (arctan (real a) - (π/2 - 1/real a)) := by
      change dv (asif_df_add_f halfPair q) - _ = _ + (dv halfPair - _) + _ - _
      ring
    have a1 := abs_le.mp a1; have hn := abs_le.mp hn; have qb := abs_le.mp qb; have far := abs_le.mp far
    rw [s, abs_le]
    norm_num at a1 hn qb far cube ⊢
    constructor <;> linarith [a1.1, a1.2, hn.1, hn.2, qb.1, qb.2, far.1, far.2]
  have y0 : 1 ≤ arctan (real a) := by
    have := (abs_le.mp far).1
    have e1 : (1:ℝ)/2^25 ≤ 1/100 := by norm_num
    have e2 : (1:ℝ)/2^75 ≤ 1/100 := by norm_num
    linarith [Real.pi_gt_d2]
  have y1 : arctan (real a) ≤ 15708/10000 := (arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_d4])
  obtain ⟨k, n, e⟩ := div_near (r := asif_df_add_f halfPair q) (y := arctan (real a)) (E := 9/2/2^49) fa
    (le_trans (by norm_num) lo) hi ok near (by linarith) (by linarith) (by norm_num)
  refine ⟨k, n, e.trans ?_⟩
  gcongr
  norm_num; linarith

/-- The quotient for the significand of a large `x`. -/
theorem far_near (fa : finite a) (lo : 1 ≤ real a) (hi : real a ≤ 2) :
    let o := asif_df_div halfPair ⟨a, 0#32⟩
    Ok o ∧ (∃ x, Alg.Pair x o) ∧ |realPair o - π/2/real a| ≤ 25/2^49/real a := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨ho, hn⟩ := half_pair_near
  obtain ⟨k, n, e⟩ := div_near (r := halfPair) (y := π/2) (E := 1/2^49) fa
    (le_trans (by norm_num) lo) (hi.trans (by norm_num)) ho hn (by linarith [Real.pi_gt_d2]) (by linarith [Real.pi_lt_d2])
    (by norm_num)
  refine ⟨k, n, e.trans ?_⟩
  gcongr
  have := Real.pi_lt_d4
  norm_num at this ⊢; linarith

end AsIfReal.AtOver

namespace AsIfReal.AtOver
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.AtOver Real
open AsIfReal.Atan AsIfReal.Softsign
open AsIf.Atan (U halfPi value terms top bot mag mag_toNat)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The error in units of `2^-200` -/

theorem errAt_low {b m : ℕ} (h : b ≤ 123) : errAt b m = 19*2^151 := by
  unfold errAt; rw [Nat.ble_eq.mpr h, Bool.cond_true]
theorem ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
theorem errAt_near {b m : ℕ} (h : 123 < b) (h' : b ≤ 126) : errAt b m = 35*2^151 + 11*2^(301-b)/m + 1 := by
  unfold errAt; rw [ble_false h, Nat.ble_eq.mpr h', Bool.cond_false, Bool.cond_true]
theorem errAt_mid {b m : ℕ} (h : 126 < b) (h' : b ≤ 151) :
    errAt b m = 67*2^174/m + 60*2^(324-b)/(m*m) + 2 := by
  unfold errAt; rw [ble_false (by omega), ble_false h, Nat.ble_eq.mpr h', Bool.cond_false, Bool.cond_false, Bool.cond_true]
theorem errAt_high {b m : ℕ} (h : 151 < b) : errAt b m = 27*2^174/m + 1 := by
  unfold errAt; rw [ble_false (by omega), ble_false (by omega), ble_false h, Bool.cond_false, Bool.cond_false, Bool.cond_false]

theorem errAt_anti {b m n : ℕ} (hm : 0 < m) (h : m ≤ n) : errAt b n ≤ errAt b m := by
  have d (N : ℕ) : N/n ≤ N/m := Nat.div_le_div_left h hm
  have q (N : ℕ) : N/(n*n) ≤ N/(m*m) := Nat.div_le_div_left (Nat.mul_le_mul h h) (Nat.mul_pos hm hm)
  rcases Nat.lt_or_ge 123 b with c | c
  · rcases Nat.lt_or_ge 126 b with c' | c'
    · rcases Nat.lt_or_ge 151 b with c'' | c''
      · rw [errAt_high c'', errAt_high c'']; exact Nat.add_le_add_right (d _) _
      · rw [errAt_mid c' c'', errAt_mid c' c'']; exact Nat.add_le_add_right (Nat.add_le_add (d _) (q _)) _
    · rw [errAt_near c c', errAt_near c c']; exact Nat.add_le_add_right (Nat.add_le_add_left (d _) _) _
  · rw [errAt_low c, errAt_low c]

/-- An error relative to `1/x`. -/
theorem scale_err {c x : ℝ} {b m : ℕ} (hb : 127 ≤ b) (hm : 0 < m) (hx : x = m*2^b/2^150) :
    c/2^49/x*2^(b-127)*2^200 = c*2^174/m := by
  have M : (0:ℝ) < m := by exact_mod_cast hm
  rw [hx, show (2:ℝ)^b = 2^(b-127)*2^127 by rw [← pow_add]; congr 1; omega,
    show (2:ℝ)^200 = 2^26*2^174 by norm_num, show (2:ℝ)^150 = 2^23*2^127 by norm_num, show (2:ℝ)^49 = 2^23*2^26 by norm_num]
  field_simp

theorem mono_err {x y c e : ℝ} {j : ℕ} (h : |x - y| ≤ c) (k : c*2^j*2^200 ≤ e) : |x - y| * 2^j*2^200 ≤ e :=
  le_trans (by gcongr) k

/-! ### The computed result -/

/-- The word of the significand. -/
theorem sig_word {a : W} {m : ℕ} (hm : m = 2^23 + a.toNat%2^23) : (127#32 <<< 23) ||| (a &&& 0x7fffff#32) = sig m := by
  apply BitVec.eq_of_toNat_eq
  have f := frac_eq a
  rw [or_eq_add (k := 23) (by rw [f]; omega) (by decide), f, show (127#32 <<< 23 : W).toNat = 0x3f800000 by decide]
  unfold sig
  rw [toNat_small (by omega)]
  omega

theorem sig_real {m : ℕ} (m1 : 2^23 ≤ m) (m2 : m < 2^24) : finite (sig m) ∧ real (sig m) = m/2^23 := by
  have t : (sig m).toNat = 0x3f800000 + (m-2^23) := by unfold sig; exact toNat_small (by omega)
  refine ⟨by unfold finite; rw [F_sign, F_inf, t]; omega, ?_⟩
  rw [(real_code (a := sig m) (b := 127) (m := m) (by omega) (by omega) (by omega) (by omega)).2]
  rw [show (2:ℝ)^150 = 2^23*2^127 by norm_num]; field_simp

theorem exponent_word {a : W} {b : ℕ} (hb : b = a.toNat/2^23) (h : b < 255) :
    (-((a >>> 23) - 127#32)).toInt = 127 - (b:ℤ) := by
  have e : a >>> 23 = BitVec.ofNat 32 b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small (by omega), hb]
  rw [e]
  have all : ∀ b < 255, (-(BitVec.ofNat 32 b - 127#32 : W)).toInt = 127 - (b:ℤ) := by decide +kernel
  exact all b h

/-- What is known about a positive word from its fields. -/
structure Fields (a : W) (b m : ℕ) : Prop where
  fin : finite a
  code : a.toNat = b*2^23 + (m-2^23)
  m1 : 2^23 ≤ m
  m2 : m < 2^24
  quot : real a = ((top b*m : ℕ) : ℝ)/bot b
  value : real a = m*2^b/2^150

theorem fields_of {a : W} (lo : 2^23 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    Fields a (a.toNat/2^23) (2^23 + a.toNat%2^23) := by
  obtain ⟨r1, r2⟩ := real_code (a := a) rfl rfl lo (by omega)
  exact ⟨by unfold finite; rw [F_sign, F_inf]; omega, by omega, by omega, by omega, r1, r2⟩

variable {a : W} {b m : ℕ}

theorem Fields.bounds (f : Fields a b m) : (2:ℝ)^b*2^23 ≤ real a*2^150 ∧ real a*2^150 < 2^b*2^24 := by
  have e : real a*2^150 = m*2^b := by rw [f.value]; field_simp
  have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast f.m1
  have m2 : (m:ℝ) < 2^24 := by exact_mod_cast f.m2
  have p : (0:ℝ) < 2^b := by positivity
  rw [e]
  constructor
  · rw [mul_comm]; gcongr
  · rw [mul_comm]; gcongr

theorem Fields.lower (f : Fields a b m) {k : ℕ} (h : k + 127 ≤ b) : (2:ℝ)^k ≤ real a := by
  have p : (2:ℝ)^(k+127) ≤ 2^b := pow_le_pow_right₀ (by norm_num) h
  have := f.bounds.1
  rw [pow_add] at p
  norm_num at p this ⊢; linarith

theorem Fields.upper (f : Fields a b m) {k : ℕ} (h : b < k + 127) : real a < 2^k := by
  have p : (2:ℝ)^b ≤ 2^(k+126) := pow_le_pow_right₀ (by norm_num) (by omega)
  have := f.bounds.2
  rw [pow_add] at p
  norm_num at p this ⊢; linarith

theorem Fields.pos (f : Fields a b m) : 0 < real a := by
  have := f.bounds.1
  have p : (0:ℝ) < 2^b*2^23 := by positivity
  exact pos_of_mul_pos_left (p.trans_le this) (by positivity)

theorem posErr_low {x : ℝ} (h : x ≤ 1) : posErr x ≤ (11+20*x)/2^49 := by
  unfold posErr; rw [ite_eq_left h]; exact coreErr_le

theorem posErr_high {x : ℝ} (h : 1 ≤ x) : posErr x ≤ (11+15/x)/2^47 := by
  unfold posErr
  split
  · rename_i y
    have e : x = 1 := le_antisymm y h
    refine coreErr_le.trans ?_
    rw [e]; norm_num
  · exact le_rfl

theorem floor_up (N : ℕ) {d : ℕ} (hd : 0 < d) : (N:ℝ)/d ≤ ((N/d : ℕ) : ℝ) + 1 := (div_lt_next N hd).le

/-- **The function before its last rounding**, below `2^57`. -/
theorem near_next (f : Fields a b m) (lo : 114 ≤ b) (hi : b < 184) : ∃ s, Nearest s (next a) ∧
    |s - arctan (real a)/real a| * 2^(b-127)*2^200 ≤ errAt b m := by
  have x0 := f.pos
  have m0 : 0 < m := by have := f.m1; omega
  have M : (0:ℝ) < m := by exact_mod_cast m0
  have bd := f.bounds
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  have y1 : arctan (real a) ≤ 15708/10000 := (arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_d4])
  have y2 := arctan_le x0.le
  have ix : 1/real a = 2^150/(m*2^b) := by rw [f.value]; field_simp
  -- A pair that is close enough.
  have pair {o : DF} {c : ℝ} (f1 : finite o.hi) (f2 : finite o.lo) (near : |realPair o - arctan (real a)/real a| ≤ c)
      (small : c < arctan (real a)/real a) (e : c*2^(b-127)*2^200 ≤ errAt b m) :
      ∃ s, Nearest s (fadd o.hi o.lo) ∧ |s - arctan (real a)/real a| * 2^(b-127)*2^200 ≤ errAt b m :=
    ⟨realPair o, nearest_pair f1 f2 (by linarith [(abs_le.mp near).1]), mono_err near e⟩
  rcases Nat.lt_or_ge a.toNat 0x4c000000 with c | c
  · have fe : finite (0x3e000000#32 : W) ∧ val 0x3e000000#32 = 2^146 := by unfold finite; decide +kernel
    have cmp : fle a 0x3e000000#32 = true ↔ real a ≤ 1/8 := by
      rw [fle_iff f.fin fe.1, fe.2]
      unfold real
      rw [div_le_iff₀ (by positivity), show (1:ℝ)/8*2^149 = ((2^146 : ℤ) : ℝ) by norm_num]
      exact Int.cast_le.symm
    rw [next_near c]
    have p114 : (2:ℝ)^114 ≤ 2^b := pow_le_pow_right₀ (by norm_num) lo
    by_cases h : real a ≤ 1/8
    · -- The series.
      rw [cmp.mpr h, Bool.cond_true]
      have b124 : b ≤ 124 := by
        by_contra n
        have p : (2:ℝ)^125 ≤ 2^b := pow_le_pow_right₀ (by norm_num) (by omega)
        have := bd.1
        norm_num at p this h; linarith
      obtain ⟨f1, f2, near⟩ := small_near f.fin (by have := bd.1; norm_num at p114 this ⊢; linarith) h
      refine pair f1 f2 near ?_ ?_
      · rw [lt_div_iff₀ x0]
        refine lt_of_lt_of_le ?_ (arctan_ge x0.le)
        rw [lt_div_iff₀ (by positivity)]
        have : real a^2 ≤ (1/8)^2 := by gcongr
        calc 19/2^49*real a*(1+real a^2) ≤ 19/2^49*real a*(1+(1/8)^2) := by gcongr
          _ = real a*(19/2^49*(1+(1/8)^2)) := by ring
          _ < real a*1 := by gcongr; norm_num
          _ = _ := mul_one _
      · rw [show b - 127 = 0 by omega, pow_zero, mul_one]
        rcases Nat.lt_or_ge 123 b with d | d
        · rw [errAt_near d (by omega)]
          have : (0:ℝ) ≤ ((11*2^(301-b)/m : ℕ) : ℝ) := Nat.cast_nonneg _
          push_cast at this ⊢; norm_num at this ⊢; linarith
        · rw [errAt_low d]; push_cast; norm_num
    · -- The arctangent and a division.
      rw [Bool.eq_false_iff.mpr (fun t => h (cmp.mp t)), Bool.cond_false]
      have h := (not_le.mp h).le
      have b124 : 123 < b := by
        by_contra n
        have p : (2:ℝ)^b ≤ 2^123 := pow_le_pow_right₀ (by norm_num) (by omega)
        have := bd.2
        norm_num at p this h; linarith
      have up : real a ≤ 2^39 := (f.upper (k := 39) (by omega)).le
      obtain ⟨ok, -, near⟩ := mid_near f.fin h up
      have y0 : 1/10 ≤ arctan (real a) := by
        calc (1:ℝ)/10 ≤ (1/8)/(1+(1/8)^2) := by norm_num
          _ ≤ arctan (1/8) := arctan_ge (by norm_num)
          _ ≤ _ := arctan_mono h
      rcases Nat.lt_or_ge 126 b with d | d
      · have x1 : 1 ≤ real a := by have := f.lower (k := 0) (by omega); rwa [pow_zero] at this
        have pe := posErr_high x1
        have i1 : 15/real a ≤ 15 := by rw [div_le_iff₀ x0]; linarith
        have i0 : 0 < 15/real a := by positivity
        have s : 141/10/2^49*arctan (real a) + posErr (real a) + 1/2^80 ≤ (67 + 4*(15/real a))/2^49 := by
          generalize 15/real a = I at *
          norm_num at pe y1 i0 ⊢; linarith
        refine pair ok.hi ok.lo (near.trans (div_le_div_of_nonneg_right s x0.le)) ?_ ?_
        · refine div_lt_div_of_pos_right ?_ x0
          generalize 15/real a = I at *
          norm_num at i1 y0 ⊢; linarith
        · rw [scale_err d m0 f.value, errAt_mid d (by omega)]
          have g1 := floor_up (67*2^174) m0
          have g2 := floor_up (60*2^(324-b)) (Nat.mul_pos m0 m0)
          have e : (67 + 4*(15/real a))*2^174/m = 67*2^174/m + 60*2^(324-b)/(m*m) := by
            rw [show 15/real a = 15*(1/real a) by ring, ix]
            have : (2:ℝ)^150*2^174 = 2^(324-b)*2^b := by rw [← pow_add, ← pow_add]; congr 1; omega
            field_simp
            linear_combination 60*this
          rw [e]
          push_cast at g1 g2 ⊢
          linarith
      · have x1 : real a ≤ 1 := by have := (f.upper (k := 0) (by omega)).le; rwa [pow_zero] at this
        have pe := posErr_low x1
        have s : 141/10/2^49*arctan (real a) + posErr (real a) + 1/2^80 ≤ (35*real a + 11)/2^49 := by
          norm_num at pe y2 h ⊢; linarith
        refine pair ok.hi ok.lo (near.trans (div_le_div_of_nonneg_right s x0.le)) ?_ ?_
        · refine div_lt_div_of_pos_right ?_ x0
          norm_num at y0 ⊢; linarith
        · rw [show b - 127 = 0 by omega, pow_zero, mul_one, errAt_near b124 d]
          have g1 := floor_up (11*2^(301-b)) m0
          have e : (35*real a + 11)/2^49/real a*2^200 = 35*2^151 + 11*2^(301-b)/m := by
            rw [show (35*real a + 11)/2^49/real a*2^200 = 35*2^151 + 11*2^151*(1/real a) by field_simp, ix]
            have : (2:ℝ)^150*2^151 = 2^(301-b)*2^b := by rw [← pow_add, ← pow_add]; congr 1; omega
            field_simp
            linear_combination 11*this
          rw [e]
          push_cast at g1 ⊢
          linarith
  · -- `π/2 - 1/x` and a division.
    rw [next_wide c (by omega)]
    obtain ⟨ok, -, near⟩ := wide_near f.fin (f.lower (by omega)) (f.upper (k := 58) (by omega)).le
    refine pair ok.hi ok.lo near ?_ ?_
    · refine div_lt_div_of_pos_right ?_ x0
      have x1 : 1 ≤ real a := by have := f.lower (k := 0) (by omega); rwa [pow_zero] at this
      calc (27:ℝ)/2^49 < 1/(1+1^2) := by norm_num
        _ ≤ arctan 1 := arctan_ge (by norm_num)
        _ ≤ _ := arctan_mono x1
    · rw [scale_err (by omega) m0 f.value, errAt_high (by omega)]
      have g1 := floor_up (27*2^174) m0
      push_cast at g1 ⊢
      linarith

/-- From `2^57` the quotient belongs to the significand, and the last step scales it. -/
theorem far_next (f : Fields a b m) (lo : 184 ≤ b) (hi : b < 255) :
    let q := asif_df_div halfPair ⟨sig m, 0#32⟩
    Nearest (realPair q/2^(b-127)) (next a) ∧ 0 < val q.hi + val q.lo ∧
      |realPair q - π/2*2^23/m| * 2^200 ≤ (25:ℝ)*2^174/m := by
  intro q
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  have M : (2:ℝ)^23 ≤ m := by exact_mod_cast c1
  have M' : (m:ℝ) ≤ 2^24 := by exact_mod_cast c2.le
  have M0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) M
  obtain ⟨sf, sr⟩ := sig_real c1 c2
  obtain ⟨ok, ⟨X, norm⟩, near⟩ := far_near sf (by rw [sr, le_div_iff₀ (by positivity)]; linarith)
    (by rw [sr, div_le_iff₀ (by positivity)]; norm_num at M' ⊢; linarith)
  change Ok q at ok
  change Alg.Pair X q at norm
  change |realPair q - _| ≤ _ at near
  rw [sr] at near
  have e1 : π/2/(m/2^23) = π/2*2^23/m := by field_simp
  have e2 : (25:ℝ)/2^49/(m/2^23) = 25/2^26/m := by norm_num; field_simp; norm_num
  rw [e1, e2] at near
  have b1 : π/2*2^23/m ≤ 2 := by
    rw [div_le_iff₀ M0]; have := Real.pi_lt_d2; linarith
  have b2 : 3/4 ≤ π/2*2^23/m := by
    rw [le_div_iff₀ M0]; have := Real.pi_gt_d2; linarith
  have b3 : (25:ℝ)/2^26/m ≤ 1/2^40 := by
    calc (25:ℝ)/2^26/m ≤ 25/2^26/2^23 := by gcongr
      _ ≤ _ := by norm_num
  have n := abs_le.mp near
  have hP : realPair q = ((val q.hi + val q.lo : ℤ) : ℝ)/2^149 := by unfold realPair real; push_cast; ring
  have v1 : 2^148 ≤ val q.hi + val q.lo := by
    have : ((2^148 : ℤ) : ℝ) ≤ ((val q.hi + val q.lo : ℤ) : ℝ) := by
      have : (1:ℝ)/2 ≤ realPair q := by norm_num at b3 b2 ⊢; linarith [n.1]
      rw [hP, le_div_iff₀ (by positivity)] at this
      norm_num at this ⊢; linarith
    exact_mod_cast this
  have v2 : val q.hi + val q.lo ≤ 2^151 := by
    have : ((val q.hi + val q.lo : ℤ) : ℝ) ≤ ((2^151 : ℤ) : ℝ) := by
      have : realPair q ≤ 4 := by norm_num at b3 b1 ⊢; linarith [n.2]
      rw [hP, div_le_iff₀ (by positivity)] at this
      norm_num at this ⊢; linarith
    exact_mod_cast this
  have h0 : 0 < val q.hi := by
    by_contra c
    have c : real q.hi ≤ 0 := by
      unfold real
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.mp c) (by positivity)
    have s := ok.small
    rw [abs_of_nonpos c] at s
    have := (abs_le.mp s).2
    have : (1:ℝ)/2 ≤ real q.hi + real q.lo := by
      change _ ≤ realPair q; norm_num at b3 b2 ⊢; linarith [n.1]
    linarith
  have nrm : fadd q.hi q.lo = q.hi := _root_.AsIfReal.Atanpi.normal_of_pair norm (by have := norm.sum; omega) h0
  have k := exponent_word (a := a) (b := b) (by omega) hi
  refine ⟨?_, by omega, ?_⟩
  · rw [next_far (by omega)]
    unfold far
    rw [sig_word (a := a) (m := m) (by omega)]
    have r := nearest_scaled (k := -((a >>> 23) - 127#32)) ⟨ok.hi, ok.lo, nrm⟩ (by omega) v2 (by omega) (by omega)
    have z : (2:ℝ)^(-((a >>> 23) - 127#32)).toInt = 1/2^(b-127) := by
      rw [k, show (127:ℤ) - b = -((b-127 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
    rw [z, mul_one_div] at r
    exact r
  · calc _ ≤ (25:ℝ)/2^26/m*2^200 := by gcongr
      _ = _ := by rw [show (2:ℝ)^200 = 2^26*2^174 by norm_num]; field_simp

/-! ### The runs -/

theorem ratio_eq (f : Fields a b m) (lo : 114 ≤ b) : ratio false b m = arctan (real a)/real a*2^(b-127) := by
  have x0 := f.pos
  have M : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := f.m1; omega)
  unfold ratio
  rw [show angle false b m = arctan (real a) by rw [f.quot]; rfl]
  have r := f.value
  generalize real a = x at *
  unfold shift
  rcases Nat.lt_or_ge 126 b with c | c
  · rw [ble_false c, Bool.cond_false]
    have k : x*2^23 = m*2^(b-127) := by
      rw [r, show (2:ℝ)^b = 2^(b-127)*2^127 by rw [← pow_add]; congr 1; omega, show (2:ℝ)^150 = 2^23*2^127 by norm_num]
      field_simp
    field_simp
    linear_combination k
  · rw [Nat.ble_eq.mpr c, Bool.cond_true, show b - 127 = 0 by omega]
    have k : x*2^(150-b) = m := by
      rw [r, show (2:ℝ)^150 = 2^(150-b)*2^b by rw [← pow_add]; congr 1; omega]
      field_simp
    field_simp
    linear_combination k

theorem ratio_anti (inf : Bool) (b : ℕ) {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : ratio inf b n ≤ ratio inf b m := by
  have M : (0:ℝ) < m := by exact_mod_cast hm
  have N : (0:ℝ) < n := by exact_mod_cast hm.trans_le h
  have H : (m:ℝ) ≤ n := by exact_mod_cast h
  cases inf with
  | true =>
    change π/2*2^shift b/n ≤ π/2*2^shift b/m
    have := Real.pi_pos
    gcongr
  | false =>
    have P : (0:ℝ) < top b := by exact_mod_cast top_pos b
    have Q : (0:ℝ) < bot b := by exact_mod_cast bot_pos b
    have e {k : ℕ} (hk : (0:ℝ) < k) : ratio false b k =
        arctan (((top b*k : ℕ) : ℝ)/bot b)/(((top b*k : ℕ) : ℝ)/bot b)*(2^shift b*top b/bot b) := by
      change arctan (((top b*k : ℕ) : ℝ)/bot b)*2^shift b/k = _
      generalize arctan (((top b*k : ℕ) : ℝ)/bot b) = T
      push_cast; field_simp
    rw [e M, e N]
    refine mul_le_mul_of_nonneg_right (quotient_anti ?_ ?_) (by positivity)
    · push_cast; positivity
    · push_cast; gcongr

theorem ok_facts {u : Run} (ok : u.ok = true) : 2^23 ≤ u.lo ∧ u.hi ≤ 2^24 ∧ 4*u.margin ≤ 2^(200-u.h) ∧ u.h ≤ 25 := by
  simp only [Run.ok, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, k2⟩, k3⟩, -⟩, k5⟩, k6⟩, -⟩, -⟩, k9⟩, -⟩, -⟩ := ok
  exact ⟨k2.trans k3, k5, k6, k9⟩

/-- The integer result against the real one, for both kinds of runs. -/
theorem run_exact {u : Run} (b0 : 114 ≤ u.b) (hb : u.inf = true → 127 ≤ u.b) {m : ℕ} (m1 : 2^23 ≤ m) :
    |ratio u.inf u.b m*2^200 - u.exact m| ≤ 2^100 := by
  unfold Run.exact
  cases i : u.inf with
  | true => exact exactTop_near (hb i) m1
  | false => exact exact_near b0 m1

theorem above_real {u : Run} (ok : u.ok = true) (b0 : 114 ≤ u.b) (hb : u.inf = true → 127 ≤ u.b) {s : ℕ}
    (h : u.above s = true) (lo : u.lo ≤ m) (hi : m < u.hi) :
    (2:ℝ)^24*2^(200-u.h) + s - 2^100 ≤ ratio u.inf u.b m*2^200 := by
  have k := (ok_facts ok).1
  unfold Run.above at h
  rw [Nat.ble_eq] at h
  have h : (2:ℝ)^24*2^(200-u.h) + s ≤ u.exact (u.hi-1) := by exact_mod_cast h
  have e := abs_le.mp (run_exact b0 hb (u := u) (m := u.hi-1) (by omega))
  have := mul_le_mul_of_nonneg_right (ratio_anti u.inf u.b (show 0 < m by omega) (show m ≤ u.hi-1 by omega))
    (show (0:ℝ) ≤ 2^200 by positivity)
  linarith [e.1]

theorem below_real {u : Run} (ok : u.ok = true) (b0 : 114 ≤ u.b) (hb : u.inf = true → 127 ≤ u.b) {s : ℕ}
    (h : u.below s = true) (lo : u.lo ≤ m) :
    ratio u.inf u.b m*2^200 ≤ (2:ℝ)^25*2^(200-u.h) - s + 2^100 := by
  have k := (ok_facts ok).1
  unfold Run.below at h
  rw [Nat.ble_eq] at h
  have h : (u.exact u.lo : ℝ) + s ≤ 2^25*2^(200-u.h) := by exact_mod_cast h
  have e := abs_le.mp (run_exact b0 hb (u := u) (m := u.lo) (by omega))
  have := mul_le_mul_of_nonneg_right (ratio_anti u.inf u.b (show 0 < u.lo by omega) lo)
    (show (0:ℝ) ≤ 2^200 by positivity)
  linarith [e.2]

/-- A distance that the exact integer result has. -/
theorem gap_real {P H d : ℕ} {t : ℝ} (near : |t - P| ≤ d) (z : ℤ) (hz : z % 2 = 1) :
    ((Cauchy.gap P H - d : ℕ) : ℝ) ≤ |t - z*H| := by
  have g : (Cauchy.gap P H : ℝ) ≤ |(P:ℝ) - z*H| := by
    have : (Cauchy.gap P H : ℤ) ≤ |((P : ℕ) : ℤ) - z*(H : ℤ)| := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Cauchy.gap_le P H hz
    exact_mod_cast this
  have t' := abs_sub_le (P:ℝ) t (z*H)
  rw [abs_sub_comm (P:ℝ) t] at t'
  rcases Nat.le_total (Cauchy.gap P H) d with c | c
  · rw [Nat.sub_eq_zero_of_le c, Nat.cast_zero]; exact abs_nonneg _
  · rw [Nat.cast_sub c]; linarith

theorem nearest_inside {y : W} {P j : ℕ} (h : inside y.toNat P j = true) {v : ℝ}
    (near : |v*2^j*2^200 - P| ≤ 2^100) : Nearest v y := by
  unfold inside at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨y0, y1⟩, lo⟩, hi⟩ := h
  have lo : (mid (y.toNat-1) : ℝ)*2^(50+j) + 2^101 < P := by exact_mod_cast lo
  have hi : (P:ℝ) + 2^101 < (mid y.toNat : ℝ)*2^(50+j) := by exact_mod_cast hi
  have c (i : ℕ) : cut i*(2^j*2^200) = (mid i : ℝ)*2^(50+j) := by
    unfold cut; rw [show (2:ℝ)^200 = 2^150*2^50 by norm_num, pow_add]; field_simp
  rw [mul_assoc] at near
  have near := abs_le.mp near
  have s : (2:ℝ)^100 < 2^101 := by norm_num
  have p : (0:ℝ) ≤ 2^j*2^200 := by positivity
  refine nearest_of_cuts y0 y1.le (lt_of_mul_lt_mul_right ?_ p) (lt_of_mul_lt_mul_right ?_ p) <;>
    rw [c] <;> linarith [near.1, near.2]

/-- An input for which the kernel ran the arithmetic. -/
theorem hard_nearest (f : Fields a b m) (lo : 114 ≤ b) (h : (hard.any fun l => l.contains a.toNat) = true) :
    Nearest (arctan (real a)/real a) (next a) := by
  have ex := exact_near lo f.m1
  rw [ratio_eq f lo] at ex
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  obtain ⟨l, hl, p⟩ := List.any_eq_true.mp h
  have r := List.all_eq_true.mp (hard_ok l hl) _ (List.contains_iff_mem.mp p)
  simp only [runOk, Sweep.forceNat_eq, nextF_eq] at r
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, exactAt, show a.toNat/2^23 = b by omega,
    show 2^23 + a.toNat%2^23 = m by omega] at r
  exact nearest_inside r ex

/-- An input whose exact result is far enough from the midpoints. -/
theorem far_point (f : Fields a b m) (lo : 114 ≤ b) (hi : b < 184) {h : ℕ} (hh : h ≤ 25)
    (p : pointFar b h m = true) (low : (2:ℝ)^24*2^(200-h) ≤ ratio false b m*2^200)
    (high : ratio false b m*2^200 ≤ (2:ℝ)^25*2^(200-h)) : Nearest (arctan (real a)/real a) (next a) := by
  obtain ⟨s, n, near⟩ := near_next f lo hi
  unfold pointFar at p
  rw [Nat.ble_eq] at p
  have q : 4*Cauchy.gap (AtOver.exact b m) (2^(200-h)) ≤ 2^(200-h) := by unfold Cauchy.gap; omega
  have g := gap_real (P := AtOver.exact b m) (H := 2^(200-h)) (d := 2^100) (t := ratio false b m*2^200)
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact exact_near lo f.m1)
  generalize Cauchy.gap (AtOver.exact b m) (2^(200-h)) = G at *
  have s1 : (2:ℕ)^100 < 2^121 := by norm_num
  refine round_near (D := G - 2^100) n (ratio_eq f lo) (by omega) near (by omega) (by omega) (.inr low) high
    fun z hz => ?_
  have := g z hz
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

/-- **`2^-13 ≤ x < 2^41`**, except for the table. -/
theorem run_nearest (f : Fields a b m) (lo : 114 ≤ b) (hi : b < 168) (tab : a.toNat ∉ table.map Prod.fst) :
    Nearest (arctan (real a)/real a) (next a) := by
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  obtain ⟨u, hu, rfl, ul, uh⟩ := run_of lo hi f.m1 f.m2
  have ok := List.all_eq_true.mp runs_ok u hu
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨ok, inf⟩, room⟩, ab⟩, be⟩ := ok
  obtain ⟨k1, k2, k3, k4⟩ := ok_facts ok
  have ab := above_real ok lo (by rw [inf]; exact fun h => absurd h (by decide)) ab ul uh
  have be := below_real ok lo (by rw [inf]; exact fun h => absurd h (by decide)) be ul
  rw [inf] at ab be
  have p100 : (2:ℝ)^100 ≤ ((2^101 : ℕ) : ℝ) := by norm_num
  by_cases hl : m ∈ u.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp points_ok u hu) m hl
    rw [Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, known,
      Bool.or_eq_true, show codeOf u.b m = a.toNat by unfold codeOf; omega] at p
    rcases p with p | p | p
    · exact far_point f lo (by omega) k4 p (by linarith) (by linarith)
    · exact absurd (List.contains_iff_mem.mp p) tab
    · exact hard_nearest f lo p
  · obtain ⟨s, n, near⟩ := near_next f lo (by omega)
    have marg := run_margin ok (binade_run hu (binades_clear u.b (List.mem_range'_1.mpr (by omega)))) ul uh hl
    rw [inf] at marg
    have mono := errAt_anti (b := u.b) (show 0 < u.lo by omega) ul
    exact round_near (D := u.margin) n (ratio_eq f lo) (by omega) near
      (by have : (0:ℕ) < 2^121 := by norm_num
          omega) k3 (.inr (by linarith)) (by linarith) marg

/-- For large `x` the arctangent is close to `π/2`. -/
theorem top_close (f : Fields a b m) {k : ℕ} (hk : k ≤ 200) (lo : k + 127 ≤ b) :
    |ratio false b m - ratio true b m| * 2^200 ≤ 2^(223-k)/m := by
  have x1 : (2:ℝ)^k ≤ real a := f.lower lo
  have M : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := f.m1; omega)
  have i := arctan_inv_of_pos f.pos
  have l := arctan_le (x := (real a)⁻¹) (inv_nonneg.mpr f.pos.le)
  have g : 0 ≤ arctan (real a)⁻¹ := arctan_nonneg.mpr (inv_nonneg.mpr f.pos.le)
  have u : (real a)⁻¹ ≤ 1/2^k := by rw [← one_div]; gcongr
  have d : |arctan (real a) - π/2| ≤ 1/2^k := by
    rw [i] at l g
    rw [abs_le]; constructor <;> linarith [show (0:ℝ) ≤ 1/2^k by positivity]
  have s : shift b = 23 := by unfold shift; rw [ble_false (by omega)]; rfl
  have r : ratio false b m - ratio true b m = (arctan (real a) - π/2)*2^23/m := by
    unfold ratio
    rw [s, show angle false b m = arctan (real a) by rw [f.quot]; rfl, show angle true b m = π/2 from rfl]; ring
  rw [r, abs_div, abs_mul, abs_of_pos M, abs_of_pos (show (0:ℝ) < 2^23 by positivity)]
  have e : (1:ℝ)/2^k*2^23/m*2^200 = 2^(223-k)/m := by
    have : (2:ℝ)^23*2^200 = 2^(223-k)*2^k := by rw [← pow_add, ← pow_add]; congr 1; omega
    field_simp
    linear_combination this
  calc _ ≤ (1:ℝ)/2^k*2^23/m*2^200 := by gcongr
    _ = _ := e

theorem ratio_top (h : 127 ≤ b) : ratio true b m = π/2*2^23/m := by
  unfold ratio
  rw [show shift b = 23 by unfold shift; rw [ble_false (by omega)]; rfl]; rfl

/-- The function before its last rounding, for large `x`. -/
theorem high_next (f : Fields a b m) (lo : 168 ≤ b) (hi : b < 255) : ∃ s, Nearest s (next a) ∧
    |s - arctan (real a)/real a| * 2^(b-127)*2^200 ≤ errAt b m := by
  rcases Nat.lt_or_ge b 184 with c | c
  · exact near_next f (by omega) c
  obtain ⟨n, -, near⟩ := far_next f c hi
  refine ⟨_, n, ?_⟩
  generalize realPair (asif_df_div halfPair ⟨sig m, 0#32⟩) = q at *
  have m0 : 0 < m := by have := f.m1; omega
  have M : (0:ℝ) < m := by exact_mod_cast m0
  have J : (0:ℝ) < 2^(b-127) := by positivity
  have cl := top_close f (k := 57) (by norm_num) (by omega)
  rw [ratio_eq f (by omega), ratio_top (by omega)] at cl
  have e : |q/2^(b-127) - arctan (real a)/real a| * 2^(b-127) = |q - arctan (real a)/real a*2^(b-127)| := by
    rw [← abs_of_pos J, ← abs_mul, sub_mul, abs_of_pos J, div_mul_cancel₀ _ J.ne']
  rw [e, errAt_high (by omega)]
  have t := abs_sub_le q (π/2*2^23/m) (arctan (real a)/real a*2^(b-127))
  rw [abs_sub_comm (π/2*2^23/m)] at t
  have t := mul_le_mul_of_nonneg_right t (show (0:ℝ) ≤ 2^200 by positivity)
  rw [add_mul] at t
  refine t.trans ((add_le_add near cl).trans ?_)
  have g1 := floor_up (27*2^174) m0
  push_cast at g1 ⊢
  refine le_trans ?_ g1
  rw [← add_div]
  gcongr
  norm_num

/-- The listed inputs from `2^57`, for the run `u`. -/
theorem top_point (f : Fields a b m) (lo : 184 ≤ b) (hi : b < 255) {h : ℕ} {low : Bool} (h25 : h ≤ 25)
    (fine : h + (b-127) ≤ 150) (hl : low = false → h + (b-127) = 150)
    (lower : h + (b-127) = 150 ∨ (2:ℝ)^24*2^(200-h) ≤ ratio false b m*2^200)
    (upper : ratio false b m*2^200 ≤ (2:ℝ)^25*2^(200-h)) (p : topFar h m = true ∨ farOk low h m = true) :
    Nearest (arctan (real a)/real a) (next a) := by
  have m0 : 0 < m := by have := f.m1; omega
  have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast f.m1
  have req := ratio_eq f (by omega)
  have close : |ratio false b m*2^200 - exactTop m| ≤ ((2^144 : ℕ) : ℝ) := by
    have c := top_close f (k := 57) (by norm_num) (by omega)
    have x := exactTop_near (b := b) (by omega) f.m1
    have t := abs_sub_le (ratio false b m*2^200) (ratio true b m*2^200) (exactTop m : ℝ)
    rw [← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^200 by positivity)] at t
    have d : (2:ℝ)^(223-57)/m ≤ 2^143 := by
      calc (2:ℝ)^(223-57)/m ≤ 2^(223-57)/2^23 := by gcongr
        _ = _ := by norm_num
    norm_num at x c d t ⊢; linarith
  rcases p with p | p
  · obtain ⟨s, n, near⟩ := high_next f (by omega) hi
    unfold topFar at p
    rw [Nat.ble_eq, errAt_high (by omega), ← errAt_high (b := b) (by omega)] at p
    have q : 4*Cauchy.gap (exactTop m) (2^(200-h)) ≤ 2^(200-h) := by unfold Cauchy.gap; omega
    have g := gap_real (H := 2^(200-h)) close
    generalize Cauchy.gap (exactTop m) (2^(200-h)) = G at *
    have s1 : (0:ℕ) < 2^121 := by norm_num
    refine round_near (D := G - 2^144) n req fine near (by omega) (by omega) lower upper fun z hz => ?_
    have := g z hz
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  · obtain ⟨n, v0, -⟩ := far_next f lo hi
    simp only [farOk, Sweep.forceNat_eq, dfDivF_eq, Bool.and_eq_true] at p
    generalize asif_df_div halfPair ⟨sig m, 0#32⟩ = q at *
    obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := p
    obtain ⟨T, hT⟩ : ∃ T, T = Nat.mul (Int.toNat (val q.hi + val q.lo)) (2^51) := ⟨_, rfl⟩
    rw [← hT] at p3 p4
    have eT : realPair q*2^200 = T := by
      have : ((Int.toNat (val q.hi + val q.lo) : ℕ) : ℤ) = val q.hi + val q.lo := Int.toNat_of_nonneg v0.le
      have : ((Int.toNat (val q.hi + val q.lo) : ℕ) : ℝ) = (val q.hi : ℝ) + val q.lo := by exact_mod_cast this
      rw [hT, Nat.mul_eq, Nat.cast_mul, this]
      unfold realPair real
      rw [show (2:ℝ)^200 = 2^149*2^51 by norm_num]; push_cast; field_simp; ring
    generalize Nat.div (Nat.add (exactTop m) (2^(200-h))) (Nat.mul 2 (2^(200-h))) = z at *
    generalize exactTop m = P at *
    unfold cell at p1 p2 p3
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at p1 p2 p3
    have G : (0:ℝ) < 2^(200-h) := by positivity
    have up {A B : ℕ} (h : A < B) : (A:ℝ) < B := by exact_mod_cast h
    have le {A B : ℕ} (h : A ≤ B) : (A:ℝ) ≤ B := by exact_mod_cast h
    rw [Nat.cast_pow, Nat.cast_ofNat] at close
    have close := abs_le.mp close
    have H : (2:ℝ)^200 = 2^h*2^(200-h) := by rw [← pow_add]; congr 1; omega
    have es : realPair q/2^(b-127)*2^(h+(b-127))*2^(200-h) = T := by
      rw [← eT, H, pow_add]; field_simp
    have ey : arctan (real a)/real a*2^(h+(b-127))*2^(200-h) = ratio false b m*2^200 := by
      rw [req, H, pow_add]; ring
    obtain ⟨t, ht⟩ : ∃ t, t = ratio false b m*2^200 := ⟨_, rfl⟩
    rw [← ht] at ey close
    have t0 : 0 ≤ t := by
      rw [← ey]
      have := div_nonneg (arctan_nonneg.mpr f.pos.le) f.pos.le
      positivity
    obtain ⟨N, hN⟩ : ∃ N, N = P - 2^144 := ⟨_, rfl⟩
    have Nt : (N:ℝ) ≤ t := by
      rcases Nat.le_total P (2^144) with c | c
      · rw [hN, Nat.sub_eq_zero_of_le c, Nat.cast_zero]; exact t0
      · rw [hN, Nat.cast_sub c, Nat.cast_pow, Nat.cast_ofNat]; linarith [close.1]
    rw [← hN] at p1 p4
    have a1 := up p1.1.1; have a2 := up p2.1.2; have a3 := le p2.2
    have b1 := up p3.1.1; have b2 := up p3.1.2; have b3 := le p3.2
    push_cast at a1 a2 a3 b1 b2 b3
    have back {A B : ℝ} (h : A*2^(200-h) < B*2^(200-h)) : A < B := lt_of_mul_lt_mul_right h G.le
    have back' {A B : ℝ} (h : A*2^(200-h) ≤ B*2^(200-h)) : A ≤ B := le_of_mul_le_mul_right h G
    refine nearest_same (z := z) n fine ?_ (back' ?_) (back' ?_) (back ?_) (back ?_) (back ?_) (back ?_)
    · cases low with
      | false => exact .inl (hl rfl)
      | true =>
        rw [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at p4
        have c1 := le p4.1; have c2 := le p4.2
        push_cast at c1 c2
        exact .inr ⟨back' (by rw [es]; linarith [c2]), back' (by rw [ey]; linarith)⟩
    · rw [es]; linarith [b3]
    · rw [ey]; linarith [close.2]
    · rw [es]; push_cast; linarith
    · rw [es]; push_cast; linarith
    · rw [ey]; push_cast; linarith
    · rw [ey]; push_cast; linarith [close.2]

/-- **`2^41 ≤ x`**, except for the table. -/
theorem top_nearest (f : Fields a b m) (lo : 168 ≤ b) (hi : b < 255) (tab : a.toNat ∉ table.map Prod.fst) :
    Nearest (arctan (real a)/real a) (next a) := by
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  have m0 : 0 < m := by omega
  obtain ⟨u, T, ul, uh⟩ := top_of hi f.m1 f.m2
  obtain ⟨k1, k2, k3, k4⟩ := ok_facts T.ok
  have u127 : u.b = 127 := by
    have ok := T.ok
    simp only [Run.ok, Bool.and_eq_true, T.inf, Bool.cond_true] at ok
    exact Nat.beq_eq.mp ok.2
  have same : ratio u.inf u.b m = ratio true b m := by
    rw [T.inf, u127, ratio_top le_rfl, ratio_top (by omega)]
  have close := top_close f (k := 41) (by norm_num) (by omega)
  have lo0 : 0 < u.lo := by omega
  have cl : (2:ℝ)^(223-41)/m ≤ ((2^182/u.lo + 1 : ℕ) : ℝ) := by
    have g := floor_up (2^182) lo0
    rw [Nat.cast_pow, Nat.cast_ofNat] at g
    rw [Nat.cast_add, Nat.cast_one, show (2:ℝ)^(223-41) = 2^182 by norm_num]
    refine le_trans ?_ g
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast lo0) (by exact_mod_cast ul)
  have cs : (2:ℝ)^(223-41)/m ≤ 2^159 := by
    have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast c1
    calc (2:ℝ)^(223-41)/m ≤ 2^(223-41)/2^23 := by gcongr
      _ = _ := by norm_num
  have cc := abs_le.mp (le_of_eq_of_le (by
    rw [← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^200 by positivity)]) (close.trans cs) :
      |ratio false b m*2^200 - ratio true b m*2^200| ≤ 2^159)
  have be := below_real T.ok (by omega) (fun _ => by omega) T.below ul
  rw [same] at be
  have upper : ratio false b m*2^200 ≤ (2:ℝ)^25*2^(200-u.h) := by norm_num at be cc ⊢; linarith [cc.2]
  have lower : u.h + (b-127) = 150 ∨ (2:ℝ)^24*2^(200-u.h) ≤ ratio false b m*2^200 := by
    rcases T.kind with ⟨-, ab⟩ | ⟨-, e⟩
    · have ab := above_real T.ok (by omega) (fun _ => by omega) ab ul uh
      rw [same] at ab
      right; norm_num at ab cc ⊢; linarith [cc.1]
    · exact .inl e
  by_cases hl : m ∈ u.skip
  · rcases Nat.lt_or_ge b 184 with c | c
    · rcases T.kind with ⟨mem, -⟩ | ⟨-, e⟩
      · have p := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp wide_ok b
          (List.mem_range'_1.mpr (by omega))) u mem) m hl
        rw [Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, known,
          Bool.or_eq_true, show codeOf b m = a.toNat by unfold codeOf; omega] at p
        rcases p with p | p | p
        · exact far_point f (by omega) c k4 p (lower.resolve_left (by omega)) upper
        · exact absurd (List.contains_iff_mem.mp p) tab
        · exact hard_nearest f (by omega) p
      · omega
    · rcases T.kind with ⟨mem, -⟩ | ⟨mem, e⟩
      · have p := List.all_eq_true.mp (List.all_eq_true.mp far_ok u mem) m hl
        rw [Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true] at p
        exact top_point f c hi k4 T.fine (fun h => absurd h (by decide)) lower upper p
      · have p := List.all_eq_true.mp (List.all_eq_true.mp lowest_ok u mem) m hl
        rw [Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true] at p
        exact top_point f c hi k4 T.fine (fun _ => e) lower upper p
  · obtain ⟨s, n, near⟩ := high_next f lo hi
    have marg := run_margin T.ok T.clear ul uh hl
    rw [same] at marg
    have mono := errAt_anti (b := b) lo0 ul
    rw [errAt_high (b := b) (m := u.lo) (by omega)] at mono
    have room := T.room
    unfold errTop at room
    have P : (0:ℕ) < 2^121 := by norm_num
    generalize 2^182/u.lo = J at *
    refine round_near (D := u.margin - (J + 1)) n (ratio_eq f (by omega)) T.fine near (by omega) (by omega)
      lower upper fun z hz => ?_
    rw [Nat.cast_sub (by omega)]
    have t := abs_sub_le (ratio true b m*2^200) (ratio false b m*2^200) ((z:ℝ)*2^(200-u.h))
    rw [← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^200 by positivity), abs_sub_comm (ratio true b m)] at t
    linarith [marg z hz]

/-! ### The other branches -/

/-- The numbers that round to 1. -/
theorem nearest_unit {v : ℝ} (lo : 1 - 1/2^25 < v) (hi : v ≤ 1) : Nearest v 0x3f800000#32 := by
  have c : cut ((0x3f800000#32 : W).toNat - 1) = 1 - 1/2^25 ∧ cut (0x3f800000#32 : W).toNat = 1 + 1/2^24 := by
    unfold cut
    rw [show MathCore.mid ((0x3f800000#32 : W).toNat - 1) = (2^25-1)*2^125 by decide +kernel,
      show MathCore.mid (0x3f800000#32 : W).toNat = (2^24+1)*2^126 by decide +kernel]
    push_cast
    constructor <;> norm_num
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [c.1]; exact lo
  · rw [c.2]; norm_num; linarith

/-- Small inputs give 1. -/
theorem tiny_nearest {x : ℝ} (x0 : 0 < x) (h : x ≤ 1/2^13) : Nearest (arctan x/x) 0x3f800000#32 := by
  have g : 1/(1+x^2) ≤ arctan x/x := by
    rw [le_div_iff₀ x0]; exact le_trans (le_of_eq (by ring)) (arctan_ge x0.le)
  have l : arctan x/x ≤ 1 := by rw [div_le_one x0]; exact arctan_le x0.le
  have s : x^2 ≤ (1/2^13)^2 := by gcongr
  have k : 1 - 1/2^25 < 1/(1+x^2) := by
    rw [lt_div_iff₀ (by positivity)]
    norm_num at s ⊢; linarith [sq_nonneg x]
  exact nearest_unit (k.trans_le g) l

/-- An entry of the table. -/
theorem table_nearest {l : List W} (hl : l ∈ ASIF_HARD_ATAN_OVER_X) :
    Nearest (arctan (real (mag (at1 l 0#32)))/real (mag (at1 l 0#32))) (at1 l 1#32) := by
  have t := List.all_eq_true.mp table_ok _ (List.mem_map_of_mem hl)
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at t
  obtain ⟨⟨t, lo⟩, hi⟩ := t
  dsimp only at t lo hi
  unfold exactAt at t
  rw [← mag_toNat] at t lo hi
  generalize mag (at1 l 0#32) = a at *
  have f := fields_of (a := a) (by omega) (by omega)
  have ex := exact_near (b := a.toNat/2^23) (by omega) f.m1
  rw [ratio_eq f (by omega)] at ex
  exact nearest_inside t ex

theorem main_nearest {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    Nearest (arctan (real (mag x))/real (mag x)) (as_if_atan_over_xf_cr x) := by
  have m := mag_toNat x
  rcases eq_next lo hi with ⟨l, hl, e, r⟩ | ⟨n, r⟩
  · rw [r, e]; exact table_nearest hl
  rw [r]
  have f := fields_of (a := mag x) (by omega) (by omega)
  have tab : (mag x).toNat ∉ table.map Prod.fst := by
    intro c
    unfold table at c
    rw [List.map_map] at c
    obtain ⟨l, hl, e⟩ := List.mem_map.mp c
    have e : at1 l 0#32 = mag x := BitVec.eq_of_toNat_eq e
    exact n (table_even l hl x e)
  rcases Nat.lt_or_ge ((mag x).toNat/2^23) 168 with c | c
  · exact run_nearest f (by omega) c tab
  · exact top_nearest f c (by omega) tab

end AsIfReal.AtOver

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- **Every finite input.** At zero the function is continued by its limit 1. -/
theorem atan_over_xf_correct {x : BitVec 32} (fx : finite x) :
    Nearest (if real x = 0 then 1 else arctan (real x)/real x) (as_if_atan_over_xf_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := real_sign x
  have even : arctan (real x)/real x = arctan (real (AsIf.Atan.mag x))/real (AsIf.Atan.mag x) := by
    rw [sg]; split
    · rw [arctan_neg, neg_div_neg_eq]
    · rfl
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x39000000 with s | s
  · rw [AsIf.AtOver.eq_tiny s]
    split
    · exact AtOver.nearest_unit (by norm_num) le_rfl
    · rename_i z
      have x0 : 0 ≤ real (AsIf.Atan.mag x) := by rw [rm]; positivity
      have x1 : real (AsIf.Atan.mag x) ≠ 0 := by
        intro e; rw [e] at sg; exact z (by rw [sg]; simp)
      rw [even]
      refine AtOver.tiny_nearest (lt_of_le_of_ne x0 (Ne.symm x1)) ?_
      have v := value_le.mpr (show (AsIf.Atan.mag x).toNat ≤ 0x39000000 by omega)
      rw [show value F.n 0x39000000 = 2^136 by decide +kernel] at v
      have v : (value F.n (AsIf.Atan.mag x).toNat : ℝ) ≤ 2^136 := by exact_mod_cast v
      rw [rm]
      calc _ ≤ (2:ℝ)^136/2^149 := by gcongr
        _ = _ := by norm_num
  · have x1 : real x ≠ 0 := by
      have fl := (AtOver.fields_of (a := AsIf.Atan.mag x) (by omega) (by omega)).pos
      rw [sg]; split
      · exact neg_ne_zero.mpr fl.ne'
      · exact fl.ne'
    rw [ite_eq_right x1, even]
    exact AtOver.main_nearest s f

/-- **The other inputs.** The limit at the infinities is 0, and a NaN gives the default NaN. -/
theorem atan_over_xf_special {x : BitVec 32} (h : 0x7f800000 ≤ x.toNat % 2^31) :
    as_if_atan_over_xf_cr x = if x.toNat % 2^31 = 0x7f800000 then 0#32 else 0x7fc00000#32 := by
  split
  · rename_i e; exact AsIf.AtOver.eq_infinity e
  · have h : 0x7f800000 < x.toNat % 2^31 := by omega
    rw [AsIf.AtOver.eq_nan h]
    have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left h
    change EFT.Lane.add x x = _
    unfold EFT.Lane.add
    rw [nan]
    rfl

end AsIfReal

