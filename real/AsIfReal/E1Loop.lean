import AsIfReal.E1Log
import AsIfReal.E1Series

/-!
The rounding errors of the pairs in `asif_e1_le_df`. The terms of the series can underflow, so every bound has a relative
part and a small absolute part.
-/

namespace AsIfReal.E1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The real number of a word that holds a natural number. -/
theorem real_of {w : W} {n : ℕ} (h : val w = (n : ℤ)*2^149) : real w = n := by
  unfold real; rw [h]; push_cast; ring

/-! ### Pairs with an absolute slop -/

theorem fast_slop {a b : W} {δ : ℝ} (fa : finite a) (fb : finite b) (h : |real a| + |real b| ≤ 2^90) (d0 : 0 ≤ δ)
    (o : |real b| ≤ 1/2^20*|real a| + δ) :
    finite (asif_df_fast2sum a b).hi ∧ finite (asif_df_fast2sum a b).lo ∧
    |dv (asif_df_fast2sum a b) - (real a + real b)| ≤ 1/2^21*δ ∧
    |real (asif_df_fast2sum a b).lo| ≤ 1/2^24*|real (asif_df_fast2sum a b).hi| + 1/2^20*δ ∧
    |real (asif_df_fast2sum a b).hi| ≤ (1 + 1/2^16)*|real a| + 2*δ := by
  have a0 := abs_nonneg (real a)
  have b0 := abs_nonneg (real b)
  obtain ⟨f1, f2, e, hh, hl⟩ := fast_any fa fb h
  have h0 := abs_nonneg (real (asif_df_fast2sum a b).hi)
  rcases le_total |real b| |real a| with c | c
  · obtain ⟨ok, ex⟩ := fast_real fa fb ((abs_add_le _ _).trans (h.trans (by norm_num))) c
    have s := ok.small
    refine ⟨f1, f2, by rw [ex, _root_.sub_self, abs_zero]; positivity, ?_, ?_⟩
    · have : 0 ≤ 1/2^20*δ := by positivity
      linarith
    · norm_num [-abs_nonneg] at hh o ⊢; linarith
  · have D : (1 - 1/2^20)*|real b| ≤ δ := by linarith
    refine ⟨f1, f2, ?_, ?_, ?_⟩
    · norm_num [-abs_nonneg] at e D ⊢; linarith
    · norm_num [-abs_nonneg] at hl D ⊢; linarith
    · norm_num [-abs_nonneg] at hh D ⊢; linarith

/-- `asif_df_mul_f`. -/
theorem mulf_slop {r : DF} {q : W} (r1 : finite r.hi) (r2 : finite r.lo) (fq : finite q)
    (rl : |real r.lo| ≤ 1/2^24*|real r.hi| + 1/2^120) (rh : |real r.hi| ≤ 2^20) (hq : |real q| ≤ 2^9) :
    finite (asif_df_mul_f r q).hi ∧ finite (asif_df_mul_f r q).lo ∧
    |dv (asif_df_mul_f r q) - dv r*real q| ≤ 2.01/2^48*|real r.hi*real q| + 1/2^130 ∧
    |real (asif_df_mul_f r q).lo| ≤ 1/2^24*|real (asif_df_mul_f r q).hi| + 1/2^130 ∧
    |real (asif_df_mul_f r q).hi| ≤ (1 + 1/2^15)*|real r.hi*real q| + 1/2^108 := by
  have q0 := abs_nonneg (real q)
  have h0 := abs_nonneg (real r.hi)
  have P1 : |real r.hi*real q| ≤ 2^29 := by
    rw [abs_mul]
    calc |real r.hi| * |real q| ≤ 2^20*2^9 := by gcongr
      _ = _ := by norm_num
  have Q1 : |real r.lo*real q| ≤ 1/2^24*|real r.hi*real q| + 1/2^111 := by
    rw [abs_mul, abs_mul]
    calc |real r.lo| * |real q| ≤ (1/2^24*|real r.hi| + 1/2^120)*|real q| := mul_le_mul_of_nonneg_right rl q0
      _ = 1/2^24*(|real r.hi| * |real q|) + 1/2^120*|real q| := by ring
      _ ≤ 1/2^24*(|real r.hi| * |real q|) + 1/2^120*2^9 := by gcongr
      _ = _ := by norm_num
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real r1 fq (P1.trans (by norm_num))
  unfold asif_df_mul_f
  dsimp only
  generalize asif_df_2prod r.hi q = p at *
  have P0 := abs_nonneg (real r.hi*real q)
  have split : dv r*real q = real r.hi*real q + real r.lo*real q := by unfold dv; ring
  rw [split]
  generalize real r.hi*real q = P at *
  generalize hA : real r.lo*real q = A at *
  have t1 := abs_add_le A (real p.lo)
  obtain ⟨fl, el⟩ := fma_real r2 fq p2 (by rw [hA]; norm_num [-abs_nonneg] at *; linarith)
  rw [hA] at el
  have n1 := abs_near el
  generalize fmaf r.lo q p.lo = l at *
  have n2 := abs_near p4
  have n3 := abs_near (x := P) (y := real p.hi) (le_of_eq_of_le (abs_sub_comm _ _) p4)
  obtain ⟨f1, f2, e, s, t⟩ := fast_slop (δ := 1/2^110) p1 fl (by norm_num [-abs_nonneg] at *; linarith) (by positivity)
    (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_fast2sum p.hi l = v at *
  refine ⟨f1, f2, ?_, by norm_num [-abs_nonneg] at *; linarith, by norm_num [-abs_nonneg] at *; linarith⟩
  have a1 := abs_add_le (dv v - (real p.hi + real l)) (real l - (A + real p.lo))
  have a2 := abs_add_le (dv v - (real p.hi + real l) + (real l - (A + real p.lo))) (dv p - P)
  rw [show dv v - (real p.hi + real l) + (real l - (A + real p.lo)) + (dv p - P) = dv v - (P + A) by unfold dv; ring] at a2
  norm_num [-abs_nonneg] at *; linarith

/-- `asif_df_add_f` of a word that is far below the pair. -/
theorem addf_slop {r : DF} {q : W} (r1 : finite r.hi) (r2 : finite r.lo) (fq : finite q)
    (rl : |real r.lo| ≤ 1/2^24*|real r.hi| + 1/2^110) (ql : |real q| ≤ 1/2^30*|real r.hi| + 1/2^110)
    (rh : |real r.hi| ≤ 2^20) :
    finite (asif_df_add_f r q).hi ∧ finite (asif_df_add_f r q).lo ∧
    |dv (asif_df_add_f r q) - (dv r + real q)| ≤ 2.01/2^48*|real r.hi| + 1/2^128 ∧
    |real (asif_df_add_f r q).lo| ≤ 1/2^24*|real (asif_df_add_f r q).hi| + 1/2^128 ∧
    |real (asif_df_add_f r q).hi| ≤ (1 + 1/2^15)*|real r.hi| + 1/2^107 := by
  have h0 := abs_nonneg (real r.hi)
  obtain ⟨o, e⟩ := two_real r1 fq (by norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨o1, o2, o3⟩ := LambertW.top_of o
  have os := o.small
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have a1 := abs_add_le (real r.hi) (real q)
  have a2 := abs_sub_abs_le_abs_sub (real r.hi) (-real q)
  rw [abs_neg, sub_neg_eq_add] at a2
  rw [← e] at a1 a2
  have t := abs_add_le (real S.lo) (real r.lo)
  obtain ⟨fl, el⟩ := add_real o.lo r2 (by norm_num [-abs_nonneg] at *; linarith)
  have n1 := abs_near el
  generalize fadd S.lo r.lo = l at *
  obtain ⟨f1, f2, d, s, u⟩ := fast_slop (δ := 1/2^109) o.hi fl (by norm_num [-abs_nonneg] at *; linarith) (by positivity)
    (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_fast2sum S.hi l = v at *
  refine ⟨f1, f2, ?_, by norm_num [-abs_nonneg] at *; linarith, by norm_num [-abs_nonneg] at *; linarith⟩
  have a3 := abs_add_le (dv v - (real S.hi + real l)) (real l - (real S.lo + real r.lo))
  rw [show dv v - (real S.hi + real l) + (real l - (real S.lo + real r.lo)) = dv v - (dv S + real r.lo) by unfold dv; ring,
    e, show real r.hi + real q + real r.lo = dv r + real q by unfold dv; ring] at a3
  norm_num [-abs_nonneg] at *; linarith

/-- A quotient by a word between 4 and 324. -/
theorem quot_slop {a K : W} {κ : ℝ} (fa : finite a) (fK : finite K) (rK : real K = κ) (κ1 : 4 ≤ κ) (κ2 : κ ≤ 324)
    (big : |real a| ≤ 2^20) : finite (fdiv a K) ∧
      |κ*real (fdiv a K) - real a| ≤ 1/2^24*(1 + 1/2^22)*|real a| + 1/2^140 := by
  have ka : |real K| = κ := by rw [rK, abs_of_pos (by linarith)]
  obtain ⟨f, e⟩ := div_real fa fK (by rw [rK]; linarith) (by rw [ka]; norm_num [-abs_nonneg] at *; linarith)
  refine ⟨f, ?_⟩
  rw [ka, rK] at e
  have s : κ*(1/2^24*|real (fdiv a K)| + 1/2^150) = 1/2^24*|κ*real (fdiv a K)| + κ*(1/2^150) := by
    rw [abs_mul, abs_of_pos (show 0 < κ by linarith)]; ring
  rw [s] at e
  have n := abs_near e
  have a0 := abs_nonneg (real a)
  norm_num [-abs_nonneg] at *; linarith

set_option maxHeartbeats 4000000 in
/-- `asif_df_div` by a word. -/
theorem div_slop {n : DF} {K z : W} {κ : ℝ} (n1 : finite n.hi) (n2 : finite n.lo) (fK : finite K) (rK : real K = κ)
    (fz : finite z) (rz : real z = 0) (κ1 : 4 ≤ κ) (κ2 : κ ≤ 324) (nl : |real n.lo| ≤ 1/2^24*|real n.hi| + 1/2^110)
    (nh : |real n.hi| ≤ 2^10) :
    finite (asif_df_div n ⟨K, z⟩).hi ∧ finite (asif_df_div n ⟨K, z⟩).lo ∧
    |real (asif_df_div n ⟨K, z⟩).lo| ≤ 1/2^24*|real (asif_df_div n ⟨K, z⟩).hi| + 1/2^120 ∧
    |κ*dv (asif_df_div n ⟨K, z⟩) - dv n| ≤ 10.2/2^48*|real n.hi| + 1/2^105 := by
  have κ0 : 0 < κ := by linarith
  have N0 := abs_nonneg (real n.hi)
  have dK : dv ⟨K, z⟩ = κ := by unfold dv; dsimp only; rw [rK, rz, add_zero]
  have own (q : W) (fq : finite q) (hq : |κ*real q| ≤ 2^11) :
      finite (asif_df_mul_f ⟨K, z⟩ q).hi ∧ finite (asif_df_mul_f ⟨K, z⟩ q).lo ∧
      |dv (asif_df_mul_f ⟨K, z⟩ q) - κ*real q| ≤ 2.01/2^48*|κ*real q| + 1/2^130 ∧
      |real (asif_df_mul_f ⟨K, z⟩ q).lo| ≤ 1/2^24*|real (asif_df_mul_f ⟨K, z⟩ q).hi| + 1/2^130 ∧
      |real (asif_df_mul_f ⟨K, z⟩ q).hi| ≤ (1 + 1/2^15)*|κ*real q| + 1/2^108 := by
    have small : |real q| ≤ 2^9 := by
      have : 4*|real q| ≤ |κ*real q| := by rw [abs_mul, abs_of_pos κ0]; gcongr
      linarith
    have := mulf_slop (r := ⟨K, z⟩) fK fz fq (by dsimp only; rw [rz, abs_zero]; positivity)
      (by dsimp only; rw [rK, abs_of_pos κ0]; linarith) small
    rw [dK] at this
    dsimp only at this
    rw [rK] at this
    exact this
  have neg (p : DF) : dv ⟨fneg p.hi, fneg p.lo⟩ = -dv p := by unfold dv; dsimp only; rw [real_neg, real_neg]; ring
  unfold asif_df_div
  dsimp only
  -- the first quotient
  obtain ⟨g1, e1⟩ := quot_slop n1 fK rK κ1 κ2 (by linarith)
  have m1 := abs_near e1
  have m1' := abs_near (x := real n.hi) (y := κ*real (fdiv n.hi K)) (le_of_eq_of_le (abs_sub_comm _ _) e1)
  generalize fdiv n.hi K = q1 at *
  obtain ⟨a1, a2, a3, a4, a5⟩ := own q1 g1 (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_mul_f ⟨K, z⟩ q1 = p1 at *
  have H1 : |real n.hi + real (fneg p1.hi)| ≤ 2.01/2^24*|real n.hi| + 1/2^106 := by
    have t1 := abs_sub (real p1.lo) (κ*real q1 - real n.hi)
    have t2 := abs_sub (real p1.lo - (κ*real q1 - real n.hi)) (dv p1 - κ*real q1)
    rw [show real p1.lo - (κ*real q1 - real n.hi) - (dv p1 - κ*real q1) = real n.hi + real (fneg p1.hi) by
      rw [real_neg]; unfold dv; ring] at t2
    norm_num [-abs_nonneg] at *; linarith
  have L1 : |real n.lo| + |real (fneg p1.lo)| ≤ 2.01/2^24*|real n.hi| + 1/2^109 := by
    rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith
  obtain ⟨b1, b2, b3, b4⟩ := add_any (r := n) (s := ⟨fneg p1.hi, fneg p1.lo⟩) n1 n2 (finite_neg a1) (finite_neg a2) L1
    (by dsimp only; rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  rw [neg] at b3
  generalize asif_df_add n ⟨fneg p1.hi, fneg p1.lo⟩ = R1 at *
  have h1 : |real R1.hi| ≤ 2.1/2^24*|real n.hi| + 1/2^104 := by
    have t1 := abs_add_le (dv R1 - (dv n + -dv p1)) (real n.lo)
    have t2 := abs_sub (dv R1 - (dv n + -dv p1) + real n.lo) (κ*real q1 - real n.hi)
    have t3 := abs_sub (dv R1 - (dv n + -dv p1) + real n.lo - (κ*real q1 - real n.hi)) (dv p1 - κ*real q1)
    have t4 := abs_sub (dv R1 - (dv n + -dv p1) + real n.lo - (κ*real q1 - real n.hi) - (dv p1 - κ*real q1)) (real R1.lo)
    rw [show dv R1 - (dv n + -dv p1) + real n.lo - (κ*real q1 - real n.hi) - (dv p1 - κ*real q1) - real R1.lo = real R1.hi by
      unfold dv; ring] at t4
    norm_num [-abs_nonneg] at *; linarith
  have l1 : |real R1.lo| ≤ 16.2/2^48*|real n.hi| + 1/2^126 := by norm_num [-abs_nonneg] at *; linarith
  have b3 : |dv R1 - (dv n + -dv p1)| ≤ 6.05/2^48*|real n.hi| + 1/2^126 := by norm_num [-abs_nonneg] at *; linarith
  clear b4 H1 L1
  -- the second quotient
  obtain ⟨g2, e2⟩ := quot_slop b1 fK rK κ1 κ2 (by norm_num [-abs_nonneg] at *; linarith)
  have m2 := abs_near e2
  generalize fdiv R1.hi K = q2 at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := own q2 g2 (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_mul_f ⟨K, z⟩ q2 = p2 at *
  have H2 : |real R1.hi + real (fneg p2.hi)| ≤ 1/2^45*|real n.hi| + 1/2^120 := by
    have t1 := abs_sub (real p2.lo) (κ*real q2 - real R1.hi)
    have t2 := abs_sub (real p2.lo - (κ*real q2 - real R1.hi)) (dv p2 - κ*real q2)
    rw [show real p2.lo - (κ*real q2 - real R1.hi) - (dv p2 - κ*real q2) = real R1.hi + real (fneg p2.hi) by
      rw [real_neg]; unfold dv; ring] at t2
    norm_num [-abs_nonneg] at *; linarith
  have L2 : |real R1.lo| + |real (fneg p2.lo)| ≤ 1/2^43*|real n.hi| + 1/2^120 := by
    rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith
  obtain ⟨d1, d2, d3, d4⟩ := add_any (r := R1) (s := ⟨fneg p2.hi, fneg p2.lo⟩) b1 b2 (finite_neg c1) (finite_neg c2) L2
    (by dsimp only; rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  rw [neg] at d3
  generalize asif_df_add R1 ⟨fneg p2.hi, fneg p2.lo⟩ = R2 at *
  have l2 : |real R2.lo| ≤ 1/2^60*|real n.hi| + 1/2^140 := by norm_num [-abs_nonneg] at *; linarith
  have d3 : |dv R2 - (dv R1 + -dv p2)| ≤ 1/2^60*|real n.hi| + 1/2^140 := by norm_num [-abs_nonneg] at *; linarith
  have c3 : |dv p2 - κ*real q2| ≤ 1/2^60*|real n.hi| + 1/2^129 := by norm_num [-abs_nonneg] at *; linarith
  have e2 : |κ*real q2 - real R1.hi| ≤ 2.2/2^48*|real n.hi| + 1/2^127 := by norm_num [-abs_nonneg] at *; linarith
  have h2 : |real R2.hi| ≤ 1/2^43*|real n.hi| + 1/2^120 := by
    have t1 := abs_add_le (dv R2 - (dv R1 + -dv p2)) (real R1.lo)
    have t2 := abs_sub (dv R2 - (dv R1 + -dv p2) + real R1.lo) (κ*real q2 - real R1.hi)
    have t3 := abs_sub (dv R2 - (dv R1 + -dv p2) + real R1.lo - (κ*real q2 - real R1.hi)) (dv p2 - κ*real q2)
    have t4 := abs_sub (dv R2 - (dv R1 + -dv p2) + real R1.lo - (κ*real q2 - real R1.hi) - (dv p2 - κ*real q2)) (real R2.lo)
    rw [show dv R2 - (dv R1 + -dv p2) + real R1.lo - (κ*real q2 - real R1.hi) - (dv p2 - κ*real q2) - real R2.lo = real R2.hi by
      unfold dv; ring] at t4
    norm_num [-abs_nonneg] at *; linarith
  clear d4 H2 L2 c4 c5 a4 a5
  -- the third quotient
  obtain ⟨g3, e3⟩ := quot_slop d1 fK rK κ1 κ2 (by norm_num [-abs_nonneg] at *; linarith)
  have m3 := abs_near e3
  generalize fdiv R2.hi K = q3 at *
  have small {q : ℝ} {c d : ℝ} (d0 : 0 ≤ d) (c1 : 0 ≤ c) (h : |κ*q| ≤ c*|real n.hi| + d) :
      κ*|q| ≤ κ*(1.001*c*|real q1| + (d + c*(1/2^130))) := by
    have m1'' : |real n.hi| ≤ 1.001*(κ*|real q1|) + 1/2^130 := by
      rw [abs_mul, abs_of_pos κ0] at m1'
      norm_num [-abs_nonneg] at *; linarith
    rw [abs_mul, abs_of_pos κ0] at h
    have t := mul_le_mul_of_nonneg_left m1'' c1
    have pos : 0 ≤ d + c*(1/2^130) := by positivity
    calc κ*|q| ≤ 1.001*c*(κ*|real q1|) + (d + c*(1/2^130)) := by linarith
      _ ≤ 1.001*c*(κ*|real q1|) + κ*(d + c*(1/2^130)) := by nlinarith
      _ = _ := by ring
  have s2 : |real q2| ≤ 1/2^20*|real q1| + 1/2^103 := by
    have h : |κ*real q2| ≤ 1/2^22*|real n.hi| + 1.01/2^104 := by norm_num [-abs_nonneg] at *; linarith
    have := le_of_mul_le_mul_left (small (by positivity) (by positivity) h) κ0
    have := abs_nonneg (real q1)
    norm_num [-abs_nonneg] at *; linarith
  have s3 : |real q3| ≤ 1/2^31*|real q1| + 1/2^112 := by
    have h : |κ*real q3| ≤ 1/2^40*|real n.hi| + 1/2^119 := by norm_num [-abs_nonneg] at *; linarith
    have := le_of_mul_le_mul_left (small (by positivity) (by positivity) h) κ0
    have := abs_nonneg (real q1)
    norm_num [-abs_nonneg] at *; linarith
  have q1b : |real q1| ≤ 2^9 := by
    have : 4*|real q1| ≤ |κ*real q1| := by rw [abs_mul, abs_of_pos κ0]; gcongr
    norm_num [-abs_nonneg] at *; linarith
  have q10 := abs_nonneg (real q1)
  obtain ⟨i1, i2, i3, i4, i5⟩ := fast_slop (δ := 1/2^103) g1 g2 (by norm_num [-abs_nonneg] at *; linarith) (by positivity) s2
  generalize asif_df_fast2sum q1 q2 = s at *
  have back : |real q1| ≤ 1.001*|real s.hi| + 1/2^102 := by
    have t1 := abs_sub (dv s) (dv s - (real q1 + real q2))
    have t2 := abs_sub (dv s - (dv s - (real q1 + real q2))) (real q2)
    rw [show dv s - (dv s - (real q1 + real q2)) - real q2 = real q1 by ring] at t2
    have t3 := abs_add_le (real s.hi) (real s.lo)
    change |dv s| ≤ _ at t3
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨j1, j2, j3, j4, j5⟩ := addf_slop i1 i2 g3 (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_add_f s q3 = v at *
  refine ⟨j1, j2, by norm_num [-abs_nonneg] at *; linarith, ?_⟩
  -- all errors, multiplied by `κ`
  have up {a b : ℝ} (h : |a| ≤ b) : |κ*a| ≤ κ*b := by
    rw [abs_mul, abs_of_pos κ0]; exact mul_le_mul_of_nonneg_left h κ0.le
  have u1 := up j3
  have u2 := up i3
  have sh : κ*|real s.hi| ≤ 1.0001*|real n.hi| + 1/2^90 := by
    have := mul_le_mul_of_nonneg_left i5 κ0.le
    rw [abs_mul, abs_of_pos κ0] at m1
    norm_num [-abs_nonneg] at *; linarith
  have v1 : |κ*(dv v - (dv s + real q3))| ≤ 2.05/2^48*|real n.hi| + 1/2^110 := by
    refine u1.trans ?_
    rw [mul_add, show κ*(2.01/2^48*|real s.hi|) = 2.01/2^48*(κ*|real s.hi|) by ring]
    norm_num [-abs_nonneg] at *; linarith
  have v2 : |κ*(dv s - (real q1 + real q2))| ≤ 1/2^110 := by
    refine u2.trans ?_
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have w1 := abs_le.mp v1
  have w2 := abs_le.mp v2
  have w3 := abs_le.mp a3
  have w4 := abs_le.mp b3
  have w5 := abs_le.mp c3
  have w6 := abs_le.mp d3
  have w7 := abs_le.mp e3
  have w8 := abs_le.mp l2
  have e : κ*dv v - dv n = κ*(dv v - (dv s + real q3)) + κ*(dv s - (real q1 + real q2)) + (κ*real q3 - real R2.hi) - real R2.lo
      + (dv R2 - (dv R1 + -dv p2)) - (dv p2 - κ*real q2) + (dv R1 - (dv n + -dv p1)) - (dv p1 - κ*real q1) := by
    unfold dv; ring
  rw [e, abs_le]
  clear e v1 v2 a3 b3 c3 d3 e3 l2 u1 u2 j3 i3 own neg small up
  constructor
  · norm_num [-abs_nonneg] at *; linarith
  · norm_num [-abs_nonneg] at *; linarith

end AsIfReal.E1
