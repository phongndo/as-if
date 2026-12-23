import AsIf.MathCore.BesselJFar
import AsIfReal.BesselIFar

/-!
The amplitudes of the C code for `x ≥ 8`: `1/x`, `u = 64/x^2`, and the polynomials `P(u)` and `Q(u)/x`.
-/

namespace AsIfReal.BesselJ
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ Softsign AsIfReal.Erf AsIfReal.BesselI

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### `1/x` -/

theorem one_word : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 := Hypot1.real_one

/-- The division, up to `2^30`. -/
theorem inv_near {x : BitVec 32} (fx : finite x) (x8 : 8 ≤ real x) (xh : real x ≤ 2^30) :
    Ok (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨x, 0x00000000#32⟩) ∧
      |dv (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨x, 0x00000000#32⟩) - 1/real x| ≤ 3.02/2^48*(1/real x) := by
  obtain ⟨fo, one⟩ := one_word
  obtain ⟨oa, da⟩ := ok_word fx
  obtain ⟨o1, -⟩ := ok_word fo
  obtain ⟨oD, eD⟩ := df_div_real (z := 0x00000000#32) fo o1.lo (by decide +kernel) oa (by change _ ≤ real x; linarith) xh
    (by rw [one]; norm_num) (by rw [one]; norm_num)
  refine ⟨oD, ?_⟩
  rw [da, one, abs_one, mul_one] at eD
  have x0 : 0 < real x := by linarith
  generalize dv (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨x, 0x00000000#32⟩) = D at *
  generalize real x = X at *
  have : D - 1/X = (X*D - 1)*(1/X) := by field_simp
  rw [this, abs_mul, abs_of_pos (show 0 < 1/X by positivity)]
  gcongr; exact eD.trans (by norm_num)

/-- One quotient of the division by a large word. -/
theorem big_quotient {a x : BitVec 32} (fa : finite a) (fx : finite x) (x1 : 1 ≤ real x) (ha : |real a| ≤ 2) :
    finite (fdiv a x) ∧ |real x*real (fdiv a x) - real a| ≤ 1/2^23 * |real a| + real x/2^149 := by
  have x0 : 0 < real x := by linarith
  obtain ⟨f, e⟩ := div_real fa fx x0.ne' (by
    rw [abs_of_pos x0]; exact ha.trans (by norm_num at *; linarith))
  refine ⟨f, ?_⟩
  rw [abs_of_pos x0] at e
  have t := abs_near e
  rw [abs_mul, abs_of_pos x0] at t
  have a0 := abs_nonneg (real (fdiv a x))
  have : 0 ≤ real x * |real (fdiv a x)| := by positivity
  have e' : |real x*real (fdiv a x) - real a| ≤ 1/2^24*(real x * |real (fdiv a x)|) + real x/2^150 := e.trans (le_of_eq (by ring))
  have t' : real x * |real (fdiv a x)| ≤ |real a| + (1/2^24*(real x * |real (fdiv a x)|) + real x/2^150) := t.trans (by linarith)
  have := abs_nonneg (real a)
  norm_num at *; linarith

theorem crude_sum {X q1 q2 q3 U V vh vl R H L t η : ℝ} (X0 : 0 < X) (hV : V = vh + vl)
    (b1 : X * |q1| ≤ 1.0001) (p5 : |U - X*q1| ≤ 1/2^42*(X * |q1|) + 1/2^146) (r3 : |V - (1 + -U)| ≤ 1/2^36*1.01)
    (hvl : |vl| ≤ 1/2^35) (hvh : |vh| ≤ 1/2^21) (e2 : |X*q2 - vh| ≤ 1/2^23 * |vh| + η) (b3 : X * |q3| ≤ 1/2^32 + 4*η)
    (a4 : |R - (q1 + q2 + q3)| ≤ 1/2^24*(1+1/2^20)*(|t| + |L|)) (a1 : |t| ≤ |q3|) (sl : |L| ≤ 1/2^24 * |H|)
    (Sh : X * |H| ≤ 1.01) : |X*R - 1| ≤ 1/2^30 + 8*η := by
  have m1 := mul_le_mul_of_nonneg_left a4 X0.le
  have m2 := mul_le_mul_of_nonneg_left a1 X0.le
  have m3 := mul_le_mul_of_nonneg_left sl X0.le
  rw [show X*(1/2^24*(1+1/2^20)*(|t| + |L|)) = 1/2^24*(1+1/2^20)*(X * |t| + X * |L|) by ring] at m1
  rw [mul_left_comm] at m3
  have e : X*R - 1 = X*(R - (q1 + q2 + q3)) + (V - (1 + -U)) + -(U - X*q1) + (X*q2 - vh) + -vl + X*q3 := by rw [hV]; ring
  have h1 : |X*(R - (q1 + q2 + q3))| = X * |R - (q1 + q2 + q3)| := by rw [abs_mul, abs_of_pos X0]
  have h3 : |X*q3| = X * |q3| := by rw [abs_mul, abs_of_pos X0]
  have s1 := abs_add_le (X*(R - (q1 + q2 + q3)) + (V - (1 + -U)) + -(U - X*q1) + (X*q2 - vh) + -vl) (X*q3)
  have s2 := abs_add_le (X*(R - (q1 + q2 + q3)) + (V - (1 + -U)) + -(U - X*q1) + (X*q2 - vh)) (-vl)
  have s3 := abs_add_le (X*(R - (q1 + q2 + q3)) + (V - (1 + -U)) + -(U - X*q1)) (X*q2 - vh)
  have s4 := abs_add_le (X*(R - (q1 + q2 + q3)) + (V - (1 + -U))) (-(U - X*q1))
  have s5 := abs_add_le (X*(R - (q1 + q2 + q3))) (V - (1 + -U))
  rw [abs_neg] at s2 s4
  rw [h1] at s5
  rw [h3] at s1
  rw [e]
  have η0 : 0 ≤ 1/2^23 * |vh| + η := (abs_nonneg _).trans e2
  generalize X * |q1| = y1 at *
  generalize X * |q3| = y3 at *
  generalize X * |R - (q1 + q2 + q3)| = y4 at *
  generalize X * |t| = y5 at *
  generalize X * |L| = y6 at *
  generalize X * |H| = y7 at *
  generalize |X*(R - (q1 + q2 + q3)) + (V - (1 + -U)) + -(U - X*q1) + (X*q2 - vh) + -vl + X*q3| = z1 at *
  generalize |X*(R - (q1 + q2 + q3)) + (V - (1 + -U)) + -(U - X*q1) + (X*q2 - vh) + -vl| = z2 at *
  generalize |X*(R - (q1 + q2 + q3)) + (V - (1 + -U)) + -(U - X*q1) + (X*q2 - vh)| = z3 at *
  generalize |X*(R - (q1 + q2 + q3)) + (V - (1 + -U)) + -(U - X*q1)| = z4 at *
  generalize |X*(R - (q1 + q2 + q3)) + (V - (1 + -U))| = z5 at *
  generalize |U - X*q1| = z6 at *
  generalize |X*q2 - vh| = z7 at *
  generalize |V - (1 + -U)| = z8 at *
  generalize |vl| = z9 at *
  generalize |vh| = z10 at *
  clear e h1 h3 a4 a1 sl hV
  norm_num at *; linarith

set_option maxHeartbeats 1600000 in
/-- The division for all larger words, with a cruder bound. -/
theorem inv_crude {x : BitVec 32} (fx : finite x) (xl : 2^10 ≤ real x) (xh : real x ≤ 2^126) :
    Ok (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨x, 0x00000000#32⟩) ∧
      |dv (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨x, 0x00000000#32⟩) - 1/real x| ≤ (1/2^30 + 8*(real x/2^149))*(1/real x) := by
  obtain ⟨fo, one⟩ := one_word
  obtain ⟨ox, dx⟩ := ok_word fx
  obtain ⟨o1, d1⟩ := ok_word fo
  have x0 : 0 < real x := by norm_num at *; linarith
  have x1 : 1 ≤ real x := by norm_num at *; linarith
  have z0 : real 0x00000000#32 = 0 := by have := real_of_val (w := 0x00000000#32) (z := 0) (by decide +kernel); simpa using this
  obtain ⟨η, hη⟩ : ∃ η, η = real x/2^149 := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; positivity
  have η1 : η ≤ 1/2^23 := by rw [hη, div_le_iff₀ (by positivity)]; exact xh.trans (by norm_num)
  unfold asif_df_div
  dsimp only
  -- the first quotient
  obtain ⟨f1, e1⟩ := big_quotient fo fx x1 (by rw [one]; norm_num)
  rw [one, abs_one, ← hη] at e1
  generalize fdiv 0x3f800000#32 x = q1 at *
  have b1 : |real x*real q1| ≤ 1.0001 := by have := abs_near e1; rw [abs_one] at this; norm_num at *; linarith
  obtain ⟨p1, p2, p3, p4, p5⟩ := mulf_crude ox f1 (by change |real x*real q1| ≤ _; exact b1.trans (by norm_num))
  change |real (asif_df_mul_f ⟨x, 0x00000000#32⟩ q1).hi| ≤ (1+1/2^20) * |real x*real q1| + 1/2^146 at p3
  change |real (asif_df_mul_f ⟨x, 0x00000000#32⟩ q1).lo| ≤ 1/2^20 * |real x*real q1| + 1/2^146 at p4
  change |dv (asif_df_mul_f ⟨x, 0x00000000#32⟩ q1) - dv ⟨x, 0x00000000#32⟩*real q1| ≤ 1/2^42 * |real x*real q1| + 1/2^146 at p5
  rw [dx] at p5
  generalize asif_df_mul_f ⟨x, 0x00000000#32⟩ q1 = u at *
  -- the first rest
  obtain ⟨r1, r2, r3, r4⟩ := add_crude (r := ⟨0x3f800000#32, 0x00000000#32⟩) (s := ⟨fneg u.hi, fneg u.lo⟩) (M := 1.01) fo o1.lo
    (finite_neg p1) (finite_neg p2) (by change |real 0x3f800000#32| ≤ _; rw [one]; norm_num) (by change |real 0x00000000#32| ≤ _; rw [z0]; norm_num)
    (by change |real (fneg u.hi)| ≤ _; rw [real_neg, abs_neg]; norm_num at *; linarith)
    (by change |real (fneg u.lo)| ≤ _; rw [real_neg, abs_neg]; norm_num at *; linarith) (by norm_num)
  have du : dv ⟨fneg u.hi, fneg u.lo⟩ = -dv u := by unfold dv; rw [real_neg, real_neg]; ring
  rw [d1, one, du] at r3 r4
  generalize asif_df_add ⟨0x3f800000#32, 0x00000000#32⟩ ⟨fneg u.hi, fneg u.lo⟩ = v at *
  have k1 : |1 + -dv u| ≤ 1/2^23 + η + 1/2^41 := by
    have t : 1 + -dv u = -((real x*real q1 - 1) + (dv u - real x*real q1)) := by ring
    rw [t, abs_neg]
    have := abs_add_le (real x*real q1 - 1) (dv u - real x*real q1)
    norm_num at *; linarith
  have v1 : |dv v| ≤ 1/2^23 + η + 1/2^35 := by have := abs_near r3; norm_num at *; linarith
  have vl : |real v.lo| ≤ 1/2^35 := by norm_num at *; linarith
  have vh : |real v.hi| ≤ 1/2^21 := by
    have : real v.hi = dv v + -real v.lo := by unfold dv; ring
    rw [this]; refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; norm_num at *; linarith
  -- the second quotient
  obtain ⟨f2, e2⟩ := big_quotient r1 fx x1 (vh.trans (by norm_num))
  rw [← hη] at e2
  generalize fdiv v.hi x = q2 at *
  have b2 : |real x*real q2| ≤ 1/2^20 := by have := abs_near e2; norm_num at *; linarith
  obtain ⟨w1, w2, w3, w4, w5⟩ := mulf_crude ox f2 (by change |real x*real q2| ≤ _; exact b2.trans (by norm_num))
  change |real (asif_df_mul_f ⟨x, 0x00000000#32⟩ q2).hi| ≤ (1+1/2^20) * |real x*real q2| + 1/2^146 at w3
  change |real (asif_df_mul_f ⟨x, 0x00000000#32⟩ q2).lo| ≤ 1/2^20 * |real x*real q2| + 1/2^146 at w4
  change |dv (asif_df_mul_f ⟨x, 0x00000000#32⟩ q2) - dv ⟨x, 0x00000000#32⟩*real q2| ≤ 1/2^42 * |real x*real q2| + 1/2^146 at w5
  rw [dx] at w5
  generalize asif_df_mul_f ⟨x, 0x00000000#32⟩ q2 = s at *
  -- the second rest
  obtain ⟨t1, t2, t3, t4⟩ := add_crude (r := v) (s := ⟨fneg s.hi, fneg s.lo⟩) (M := 1/2^16) r1 r2
    (finite_neg w1) (finite_neg w2) (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by change |real (fneg s.hi)| ≤ _; rw [real_neg, abs_neg]; norm_num at *; linarith)
    (by change |real (fneg s.lo)| ≤ _; rw [real_neg, abs_neg]; norm_num at *; linarith) (by norm_num)
  have ds : dv ⟨fneg s.hi, fneg s.lo⟩ = -dv s := by unfold dv; rw [real_neg, real_neg]; ring
  rw [ds] at t3 t4
  generalize asif_df_add v ⟨fneg s.hi, fneg s.lo⟩ = y at *
  have k2 : |dv v + -dv s| ≤ 1/2^34 + η := by
    have t : dv v + -dv s = real v.lo + -((real x*real q2 - real v.hi) + (dv s - real x*real q2)) := by unfold dv; ring
    rw [t]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have := abs_add_le (real x*real q2 - real v.hi) (dv s - real x*real q2)
    norm_num at *; linarith
  have yh : |real y.hi| ≤ 1/2^33 + 2*η := by
    have : real y.hi = (dv y - (dv v + -dv s)) + (dv v + -dv s) + -real y.lo := by unfold dv; ring
    rw [this]
    have a1 := abs_add_le ((dv y - (dv v + -dv s)) + (dv v + -dv s)) (-real y.lo)
    have a2 := abs_add_le (dv y - (dv v + -dv s)) (dv v + -dv s)
    rw [abs_neg] at a1
    norm_num at *; linarith
  -- the third quotient
  obtain ⟨f3, e3⟩ := big_quotient t1 fx x1 (yh.trans (by norm_num at *; linarith))
  rw [← hη] at e3
  generalize fdiv y.hi x = q3 at *
  have b3 : |real x*real q3| ≤ 1/2^32 + 4*η := by have := abs_near e3; norm_num at *; linarith
  -- the sum
  have xq (q : BitVec 32) : |real x*real q| = real x * |real q| := by rw [abs_mul, abs_of_pos x0]
  have l1 : 0.999 ≤ real x * |real q1| := by
    rw [← xq]
    have := abs_sub_abs_le_abs_sub 1 (real x*real q1)
    rw [abs_sub_comm, abs_one] at this
    norm_num at *; linarith
  rw [xq] at b1 b2 b3
  have mono {a b : ℝ} (h : real x*a ≤ real x*b) : a ≤ b := le_of_mul_le_mul_left h x0
  have small1 : |real q1| ≤ 2 := by
    refine mono ?_; linarith
  have small2 : |real q2| ≤ |real q1| := by refine mono ?_; norm_num at *; linarith
  obtain ⟨oS, dS⟩ := fast_real f1 f2 ((abs_add_le _ _).trans (by norm_num at *; linarith)) small2
  have Sh : real x * |real (asif_df_fast2sum q1 q2).hi| ≤ 1.01 ∧ 0.99 ≤ real x * |real (asif_df_fast2sum q1 q2).hi| := by
    obtain ⟨c1, c2⟩ := parts_of oS
    rw [dS] at c1 c2
    have t := abs_add_le (real q1) (real q2)
    have t' := abs_sub_abs_le_abs_sub (real q1) (-real q2)
    rw [abs_neg, sub_neg_eq_add] at t'
    have e : real q1 + real q2 = real (asif_df_fast2sum q1 q2).hi + real (asif_df_fast2sum q1 q2).lo := dS.symm
    have t2 : |real q1 + real q2| ≤ |real (asif_df_fast2sum q1 q2).hi| + |real (asif_df_fast2sum q1 q2).lo| := by rw [e]; exact abs_add_le _ _
    have m1 := mul_le_mul_of_nonneg_left c1 x0.le
    have m2 := mul_le_mul_of_nonneg_left c2 x0.le
    have m3 := mul_le_mul_of_nonneg_left t x0.le
    have m4 := mul_le_mul_of_nonneg_left t' x0.le
    have m5 := mul_le_mul_of_nonneg_left t2 x0.le
    rw [mul_add] at m3 m5
    rw [mul_sub] at m4
    rw [mul_left_comm] at m1 m2
    constructor <;> norm_num at * <;> linarith
  have grow : |real (asif_df_fast2sum q1 q2).hi| ≤ 2^20 * |real (asif_df_fast2sum q1 q2).hi + real q3| := by
    have t := abs_sub_abs_le_abs_sub (real (asif_df_fast2sum q1 q2).hi) (-real q3)
    rw [abs_neg, sub_neg_eq_add] at t
    have m := mul_le_mul_of_nonneg_left t x0.le
    rw [mul_sub] at m
    refine mono ?_
    rw [mul_left_comm]
    norm_num at *; linarith
  have q3s : |real q3| ≤ 1 := by refine mono ?_; norm_num at *; linarith
  have Shs : |real (asif_df_fast2sum q1 q2).hi| ≤ 2 := by refine mono ?_; norm_num at *; linarith
  obtain ⟨oR, t, a1, -, -, a4⟩ := addf_real oS.hi oS.lo (oS.small.trans (by gcongr <;> norm_num)) f3
    (by norm_num at *; linarith) grow
  refine ⟨oR, ?_⟩
  rw [dS] at a4
  have sl := oS.small
  generalize dv (asif_df_add_f (asif_df_fast2sum q1 q2) q3) = R at *
  generalize real (asif_df_fast2sum q1 q2).lo = L at *
  generalize real (asif_df_fast2sum q1 q2).hi = H at *
  -- all errors, multiplied by `x`
  have p5' : |dv u - real x*real q1| ≤ 1/2^42*(real x * |real q1|) + 1/2^146 := by rw [← xq]; exact p5
  have key := crude_sum x0 (show dv v = real v.hi + real v.lo from rfl) b1 p5' r3 vl vh e2 b3 a4 a1 sl Sh.1
  have e : R - 1/real x = (real x*R - 1)*(1/real x) := by field_simp
  rw [e, abs_mul, abs_of_pos (show 0 < 1/real x by positivity), ← hη]
  gcongr

/-- What the code uses of `1/x`: the size, the error up to `2^57`, and only the size beyond. -/
theorem invOf_near {x : BitVec 32} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    finite x ∧ 8 ≤ real x ∧ (x.toNat < 0x5c000000 → real x ≤ 2^57 ∧ Ok (invOf x) ∧
      |dv (invOf x) - 1/real x| ≤ 3.02/2^48*(1/real x) + 1/2^59) ∧
      (0x5c000000 ≤ x.toNat → 2^57 ≤ real x ∧ Fit (1/2^56) (invOf x)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = x.toNat/2^23 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  have m0 : (2:ℝ)^23 ≤ m := by exact_mod_cast (show 2^23 ≤ m by omega)
  have m1 : (m:ℝ) ≤ 2^24 := by exact_mod_cast (show m ≤ 2^24 by omega)
  obtain ⟨rx, fx⟩ := code_real (a := x) (b := E) (m := m) (by omega) (by omega) (by omega) (by omega) (by omega)
  have low {n : ℕ} (h : n ≤ E) : (2:ℝ)^23*2^n/2^150 ≤ real x := by
    rw [rx]; gcongr; norm_num
  have high {n : ℕ} (h : E ≤ n) : real x ≤ (2:ℝ)^24*2^n/2^150 := by
    rw [rx]; gcongr; norm_num
  have x8 : 8 ≤ real x := le_trans (by norm_num) (low (n := 130) (by omega))
  have x0 : 0 < real x := by linarith
  have ult (c : ℕ) (hc : c < 2^32) : BitVec.ult x (BitVec.ofNat 32 c) = decide (x.toNat < c) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  refine ⟨fx, x8, fun h => ?_, fun h => ?_⟩
  · have top : real x ≤ 2^57 := (high (n := 183) (by omega)).trans (by norm_num)
    have shape : invOf x = asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨x, 0x00000000#32⟩ := by
      unfold invOf
      rw [show (0x7e000000#32) = BitVec.ofNat 32 0x7e000000 from rfl, ult _ (by decide), decide_eq_true (by omega), Bool.cond_true]
    rw [shape]
    refine ⟨top, ?_⟩
    by_cases s : E < 157
    · obtain ⟨o, e⟩ := inv_near fx x8 ((high (n := 156) (by omega)).trans (by norm_num))
      exact ⟨o, e.trans (by linarith [show (0:ℝ) ≤ 1/2^59 by positivity])⟩
    · have b : (2:ℝ)^30 ≤ real x := le_trans (by norm_num) (low (n := 157) (by omega))
      obtain ⟨o, e⟩ := inv_crude fx (le_trans (by norm_num) b) (top.trans (by norm_num))
      refine ⟨o, e.trans ?_⟩
      have i1 : 1/real x ≤ 1/2^30 := one_div_le_one_div_of_le (by positivity) b
      have i2 : 8*(real x/2^149) ≤ 1/2^89 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 8*real x*2^89 ≤ 8*2^57*2^89 := by gcongr
          _ = _ := by norm_num
      have i0 : 0 ≤ 3.02/2^48*(1/real x) := by positivity
      calc (1/2^30 + 8*(real x/2^149))*(1/real x) ≤ (1/2^30 + 1/2^89)*(1/2^30) := by gcongr
        _ ≤ 1/2^59 := by norm_num
        _ ≤ _ := by linarith
  · have bot : (2:ℝ)^57 ≤ real x := le_trans (by norm_num) (low (n := 184) (by omega))
    refine ⟨bot, ?_⟩
    have crude {y : BitVec 32} (fy : finite y) (y0 : (2:ℝ)^57 ≤ real y) (y1 : real y ≤ 2^126) :
        Fit (1/2^56) (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨y, 0x00000000#32⟩) := by
      obtain ⟨o, e⟩ := inv_crude fy (le_trans (by norm_num) y0) y1
      have i1 : 1/real y ≤ 1/2^57 := one_div_le_one_div_of_le (by positivity) y0
      have yp : 0 < real y := lt_of_lt_of_le (by positivity) y0
      have i2 : 8*(real y/2^149) ≤ 1/2^20 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 8*real y*2^20 ≤ 8*2^126*2^20 := by gcongr
          _ = _ := by norm_num
      have : |dv (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨y, 0x00000000#32⟩)| ≤ (1+1/2^19)*(1/2^57) := by
        refine (abs_near e).trans ?_
        rw [abs_of_pos (show 0 < 1/real y by positivity)]
        calc 1/real y + (1/2^30 + 8*(real y/2^149))*(1/real y) ≤ 1/2^57 + (1/2^30+1/2^20)*(1/2^57) := by gcongr
          _ ≤ _ := by norm_num
      exact Fit.of_ok o this (by norm_num) (by norm_num)
    by_cases s : x.toNat < 0x7e000000
    · have shape : invOf x = asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨x, 0x00000000#32⟩ := by
        unfold invOf
        rw [show (0x7e000000#32) = BitVec.ofNat 32 0x7e000000 from rfl, ult _ (by decide), decide_eq_true s, Bool.cond_true]
      rw [shape]
      exact crude fx bot ((high (n := 251) (by omega)).trans (by norm_num))
    · have shape : invOf x = asif_df_mul_f (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨fmul x 0x1f800000#32, 0x00000000#32⟩)
          0x1f800000#32 := by
        unfold invOf
        rw [show (0x7e000000#32) = BitVec.ofNat 32 0x7e000000 from rfl, ult _ (by decide), decide_eq_false s, Bool.cond_false]
      rw [shape]
      have fc : finite 0x1f800000#32 := by unfold finite; decide
      have rc : real 0x1f800000#32 = 1/2^64 := by
        have : val 0x1f800000#32 = 2^85 := by decide +kernel
        unfold real; rw [this]; norm_num
      have xt : real x ≤ 2^128 := (high (n := 254) (by omega)).trans (by norm_num)
      have xb : (2:ℝ)^125 ≤ real x := le_trans (by norm_num) (low (n := 252) (by omega))
      have p1 : real x*(1/2^64) ≤ 2^64 := by
        calc real x*(1/2^64) ≤ 2^128*(1/2^64) := by gcongr
          _ = _ := by norm_num
      have p0 : (2:ℝ)^61 ≤ real x*(1/2^64) := by
        calc (2:ℝ)^61 = 2^125*(1/2^64) := by norm_num
          _ ≤ _ := by gcongr
      have pa : |real x*(1/2^64)| = real x*(1/2^64) := abs_of_pos (by positivity)
      obtain ⟨fy, ey⟩ := mul_real fx fc (by rw [rc, pa]; exact p1.trans (by norm_num))
      rw [rc, pa] at ey
      have ey := abs_le.mp ey
      have F := crude fy (by norm_num at *; linarith) (by norm_num at *; linarith)
      obtain ⟨F', -⟩ := mulf_fit (r := asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨fmul x 0x1f800000#32, 0x00000000#32⟩)
        (fit_mono F (show (1:ℝ)/2^56 ≤ 1/2^40 by norm_num)) fc (Q := 1/2^18) (by rw [rc, abs_of_pos (by positivity)]; norm_num)
        (by norm_num) (by norm_num)
      exact fit_mono F' (by norm_num)

end AsIfReal.BesselJ
