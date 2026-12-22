import AsIfReal.Asin
import AsIf.MathCore.AcosAll

/-!
`as_if_acosf_cr` is correctly rounded. The arithmetic of the arcsine is reused. The walk over the
midpoints of the results compares their cosines with the inputs.
-/

namespace AsIfReal.Acos
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg
open AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Rsqrt1p AsIfReal.Asin
open Real (arcsin arccos)
open Sqrt1pm1 (real_code finite_of)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! The arcsine of small numbers, with an absolute error. -/

/-- `asif_df_mul` of a tiny pair. -/
theorem mul_tiny {r s : DF} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi)
    (s2 : finite s.lo) (rh : |real r.hi| ≤ 1/2^41) (rl : |real r.lo| ≤ 1/2^61)
    (sh : |real s.hi| ≤ 1/4) (sl : |real s.lo| ≤ 1/2^25) :
    finite (asif_df_mul r s).hi ∧ finite (asif_df_mul r s).lo ∧
      |real (asif_df_mul r s).hi| ≤ 1/2^42 ∧ |real (asif_df_mul r s).lo| ≤ 1/2^60 ∧
      |dv (asif_df_mul r s) - dv r*dv s| ≤ 1/2^64 := by
  have ml {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have m1 := ml rh sh
  have m2 := ml rl sh
  have m3 := ml rh sl
  have m4 := ml rl sl
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real r1 s1 (m1.trans (by norm_num))
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = P at *
  have t1 := abs_add_le (real r.lo*real s.hi) (real P.lo)
  obtain ⟨f1, e1⟩ := fma_real r2 s1 p2 (by norm_num [-abs_mul, -abs_nonneg] at *; linarith)
  have n1 := abs_near e1
  generalize fmaf r.lo s.hi P.lo = v at *
  have t2 := abs_add_le (real r.hi*real s.lo) (real v)
  obtain ⟨f2, e2⟩ := fma_real r1 s2 f1 (by norm_num [-abs_mul, -abs_nonneg] at *; linarith)
  have n2 := abs_near e2
  generalize fmaf r.hi s.lo v = w at *
  have n3 := abs_near p4
  obtain ⟨g1, g2, g3, g4, g5⟩ := fast_crude p1 f2 (by norm_num [-abs_mul, -abs_nonneg] at *; linarith)
  have t3 := abs_add_le (real P.hi) (real w)
  refine ⟨g1, g2, ?_, ?_, ?_⟩
  · norm_num [-abs_mul, -abs_nonneg] at *; linarith
  · norm_num [-abs_mul, -abs_nonneg] at *; linarith
  · have split : dv (asif_df_fast2sum P.hi w) - dv r*dv s =
        (dv (asif_df_fast2sum P.hi w) - (real P.hi + real w)) + (dv P - real r.hi*real s.hi) +
        (real w - (real r.hi*real s.lo + real v)) + (real v - (real r.lo*real s.hi + real P.lo)) -
        real r.lo*real s.lo := by unfold dv; ring
    rw [split]
    have a := abs_le.mp g3
    have b := abs_le.mp p3
    have c := abs_le.mp e1
    have d := abs_le.mp e2
    have e := abs_le.mp m4
    rw [abs_le]
    constructor <;> norm_num [-abs_mul, -abs_nonneg] at * <;> linarith

theorem small_tiny {a : W} (fa : finite a) (lo : 1/2^27 ≤ real a) (hi : real a ≤ 1/2^14) :
    Ok (Arc.small a) ∧ |dv (Arc.small a) - arcsin (real a)| ≤ 201/100/2^48*real a + 1/2^60 := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have sq0 := mul_le_mul lo lo (by positivity) A0.le
  have sq1 := mul_le_mul hi hi A0.le (by norm_num)
  obtain ⟨f2, -⟩ := mul_real fa fa (by rw [abs_of_pos (by positivity)]; norm_num at *; linarith)
  obtain ⟨o2, e2⟩ := prod_ok fa fa f2 (le_trans (by norm_num) lo) (le_trans (by norm_num) lo)
  have pr := ok_parts o2
  have V0 : 0 < dv (asif_df_2prod a a) := by rw [e2]; positivity
  have h2 := hi_pos o2 V0
  rw [abs_of_pos h2, abs_of_pos V0, e2] at pr
  have z0 : 1/2^54 ≤ real (asif_df_2prod a a).hi := by
    -- The word below is too small for the pair.
    by_contra n
    have c : (asif_df_2prod a a).hi.toNat % 2^31 ≤ 0x247fffff := by
      by_contra m
      have := (abs_between (x := (asif_df_2prod a a).hi) (i := 0x24800000)
        (j := (asif_df_2prod a a).hi.toNat % 2^31) (by omega) le_rfl).1
      rw [show value F.n 0x24800000 = 2^95 by decide +kernel, abs_of_pos h2] at this
      norm_num at this n; linarith
    have := (abs_between (x := (asif_df_2prod a a).hi) (i := 0) (Nat.zero_le _) c).2
    rw [show value F.n 0x247fffff = (2^24-1)*2^71 by decide +kernel, abs_of_pos h2] at this
    have s := o2.small
    rw [abs_of_pos h2] at s
    have s := abs_le.mp s
    have d : dv (asif_df_2prod a a) = real (asif_df_2prod a a).hi + real (asif_df_2prod a a).lo := rfl
    push_cast at this
    norm_num at *; linarith
  have z1 : real (asif_df_2prod a a).hi ≤ 1/2^27 := by norm_num at *; linarith
  obtain ⟨op, p0, p1, ep⟩ := poly_real o2 z0 (z1.trans (by norm_num))
  -- The cube.
  have c0 : 0 < real (asif_df_2prod a a).hi*real a := by positivity
  have c1 : real (asif_df_2prod a a).hi*real a ≤ (1+1/2^23)/2^42 := by
    have : real (asif_df_2prod a a).hi ≤ (1+1/2^23)/2^28 := by norm_num at *; linarith
    calc _ ≤ (1+1/2^23)/2^28*(1/2^14) := mul_le_mul this hi A0.le (by positivity)
      _ = _ := by norm_num
  obtain ⟨g1, g2, g3, g4, g5⟩ := mulf_crude o2 fa (by rw [abs_of_pos c0]; exact c1.trans (by norm_num))
  rw [abs_of_pos c0] at g3 g4 g5
  -- The polynomial.
  have pp := ok_parts op
  have z6 : (dv (asif_df_2prod a a))^6 ≤ 1 := pow_le_one₀ V0.le (by rw [e2]; norm_num at *; linarith)
  have pv : |dv (asif_asin_poly_df (asif_df_2prod a a))| ≤ 192/1000 := by
    have := abs_near ep
    rw [abs_of_nonneg (by linarith : 0 ≤ polyP (dv (asif_df_2prod a a)))] at this
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨m1, m2, m3, m4, m5⟩ := mul_tiny (r := asif_df_mul_f (asif_df_2prod a a) a)
    (s := asif_asin_poly_df (asif_df_2prod a a)) g1 g2 op.hi op.lo
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  -- The value of the product against the polynomial.
  have ap := arcsin_poly A0.le (hi.trans (by norm_num))
  have q : real a*real a = real a^2 := by ring
  have x3 : real a^3 ≤ 1/2^42 := by
    calc real a^3 ≤ (1/2^14)^3 := pow_le_pow_left₀ A0.le hi 3
      _ = _ := by norm_num
  have x30 : 0 < real a^3 := by positivity
  have x13 : real a^13 ≤ 1/2^100 := by
    calc real a^13 ≤ (1/2^14)^13 := pow_le_pow_left₀ A0.le hi 13
      _ ≤ _ := by norm_num
  rw [e2, q] at ep p0 p1 g5
  have e3 : |dv (asif_df_mul_f (asif_df_2prod a a) a)*dv (asif_asin_poly_df (asif_df_2prod a a)) -
      real a^3*polyP (real a^2)| ≤ 1/2^62 := by
    rw [show real a^2*real a = real a^3 by ring] at g5
    have a1 := abs_add_le ((dv (asif_df_mul_f (asif_df_2prod a a) a) - real a^3)*
      dv (asif_asin_poly_df (asif_df_2prod a a)))
      (real a^3*(dv (asif_asin_poly_df (asif_df_2prod a a)) - polyP (real a^2)))
    rw [show ((dv (asif_df_mul_f (asif_df_2prod a a) a) - real a^3)*
      dv (asif_asin_poly_df (asif_df_2prod a a))) +
      (real a^3*(dv (asif_asin_poly_df (asif_df_2prod a a)) - polyP (real a^2))) =
      dv (asif_df_mul_f (asif_df_2prod a a) a)*dv (asif_asin_poly_df (asif_df_2prod a a)) -
      real a^3*polyP (real a^2) by ring, abs_mul, abs_mul, abs_of_pos x30] at a1
    have b1 := mul_le_mul (g5.trans (show _ ≤ (1:ℝ)/2^80 by norm_num at *; linarith)) pv
      (abs_nonneg _) (by positivity)
    have ep' : |dv (asif_asin_poly_df (asif_df_2prod a a)) - polyP (real a^2)| ≤ 1/2^24 := by
      rw [e2, q] at z6
      norm_num [-abs_nonneg] at *; linarith
    have b2 := mul_le_mul x3 ep' (abs_nonneg _) (by positivity)
    norm_num [-abs_nonneg] at *; linarith
  -- The sum.
  change Ok (asif_df_add _ (asif_df_mul _ _)) ∧ |dv (asif_df_add _ (asif_df_mul _ _)) - _| ≤ _
  generalize asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a) (asif_asin_poly_df (asif_df_2prod a a))
    = m at *
  have m3' := abs_le.mp m3
  have H0 : 0 < real a + real m.hi := by norm_num at *; linarith
  obtain ⟨oa, ea⟩ := df_add_real (r := ⟨a, 0#32⟩) (s := m) (L := 1/2^60) fa zero_word.1 m1 m2
    (by dsimp only; rw [zero_word.2, abs_zero, zero_add]; exact m4)
    (by dsimp only; rw [abs_of_pos H0]; norm_num at *; linarith)
    (by dsimp only; rw [abs_of_pos A0]; norm_num [-abs_nonneg] at *; linarith)
  refine ⟨oa, ?_⟩
  dsimp only at ea
  rw [(word_pair fa).2, abs_of_pos H0] at ea
  generalize asif_df_add ⟨a, 0#32⟩ m = R at *
  have a1 := abs_le.mp ea
  have a2 := abs_le.mp m5
  have a3 := abs_le.mp e3
  have a4 := abs_le.mp ap
  clear pp pr g3 g4 g5 ep pv z6 sq0 sq1 e2 ea m5 e3 ap c0 c1 p0 p1
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-! The pairs of the four branches. -/

/-- The error up to 1/2, from the magnitude of the input. -/
noncomputable def midE (x : ℝ) : ℝ := (44/10 + 51/10*x + 4*x^3)/2^48 + 13/10/2^30*x^13
/-- The error below -1/2, from `(1-|x|)/2`. -/
noncomputable def farE (z : ℝ) : ℝ := 143/10/2^48 + 13/10/2^30*z^6
/-- The error above 1/2, from the result. -/
noncomputable def nearE (y : ℝ) : ℝ := (554/100*y + 89/100*y^3)/2^48 + 26/10/2^30*(y/2)^13

/-- The arcsine of a magnitude up to 1/2. -/
theorem small_any {a : W} (fa : finite a) (lo : 1/2^27 ≤ real a) (hi : real a ≤ 1/2) :
    Ok (Arc.small a) ∧ |dv (Arc.small a) - arcsin (real a)| ≤
      (201/100*real a + 31/10*real a^3)/2^48 + 13/10/2^30*real a^13 + 1/2^60 := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  by_cases h : 1/2^14 ≤ real a
  · obtain ⟨o, e⟩ := small_real fa h hi
    exact ⟨o, e.trans (by linarith [(by positivity : (0:ℝ) < 1/2^60)])⟩
  · obtain ⟨o, e⟩ := small_tiny fa lo (not_le.mp h).le
    refine ⟨o, e.trans ?_⟩
    have a3 : 0 ≤ real a^3 := by positivity
    have a13 : 0 ≤ real a^13 := by positivity
    norm_num at *; linarith

/-- `pi/2` plus or minus a pair near `φ`. -/
theorem half_add {s : DF} (o : Ok s) {φ e : ℝ} (φ0 : 0 ≤ φ) (φ1 : φ ≤ 5237/10000)
    (h : |dv s - φ| ≤ e) (e1 : e ≤ 1/2^35) :
    (Ok (asif_df_add Arc.halfPi s) ∧
      |dv (asif_df_add Arc.halfPi s) - (Real.pi/2 + φ)| ≤ (438/100 + 301/100*φ)/2^48 + e) ∧
    (Ok (asif_df_add Arc.halfPi (Arc.opp s)) ∧
      |dv (asif_df_add Arc.halfPi (Arc.opp s)) - (Real.pi/2 - φ)| ≤ (438/100 + 301/100*φ)/2^48 + e) := by
  obtain ⟨hp, ph, pl, pe⟩ := half_pi
  have h' := abs_le.mp h
  have V : |dv s| ≤ φ + e := by have := abs_near h; rwa [abs_of_nonneg φ0] at this
  have ps := ok_parts o
  have S1 : |real s.hi| ≤ (1+1/2^23)*(φ + e) := by norm_num [-abs_nonneg] at *; linarith
  have S2 : |real s.lo| ≤ 1/2^24*((1+1/2^23)*(φ + e)) := by
    have := o.small; norm_num [-abs_nonneg] at *; linarith
  have S3 := abs_le.mp S1
  have pe' := abs_le.mp pe
  have pl' : |real Arc.halfPi.lo| ≤ 1/2^24*(7334/10000) := by rw [pl]; norm_num [abs_of_pos]
  have e0 : 0 ≤ e := (abs_nonneg _).trans h
  constructor
  · have H0 : 0 < real Arc.halfPi.hi + real s.hi := by rw [ph]; norm_num at *; linarith
    obtain ⟨oa, ea⟩ := df_add_real (r := Arc.halfPi) (s := s)
      (L := 1/2^24*(7334/10000 + (1+1/2^23)*(φ + e))) hp.hi hp.lo o.hi o.lo
      (by linarith) (by rw [abs_of_pos H0, ph]; norm_num at *; linarith)
      (by rw [ph, abs_of_pos (by positivity)]; norm_num [-abs_nonneg] at *; linarith)
    refine ⟨oa, ?_⟩
    rw [abs_of_pos H0, ph] at ea
    have ea' := abs_le.mp ea
    rw [abs_le]
    clear ea h pe S1 S2 pl' ps V hp oa o
    constructor <;> norm_num at * <;> linarith
  · have on := ok_neg o
    have H0 : 0 < real Arc.halfPi.hi + -real s.hi := by rw [ph]; norm_num at *; linarith
    obtain ⟨oa, ea⟩ := df_add_real (r := Arc.halfPi) (s := Arc.opp s)
      (L := 1/2^24*(7334/10000 + (1+1/2^23)*(φ + e))) hp.hi hp.lo on.hi on.lo
      (by change _ + |real (fneg _)| ≤ _; rw [real_neg, abs_neg]; linarith)
      (by change _ ≤ _ * |_ + real (fneg _)|
          rw [real_neg, abs_of_pos H0, ph]; norm_num at *; linarith)
      (by change _ + |real (fneg _)| ≤ _
          rw [real_neg, abs_neg, ph, abs_of_pos (by positivity)]; norm_num [-abs_nonneg] at *; linarith)
    refine ⟨oa, ?_⟩
    have ne : dv (Arc.opp s) = -dv s := by
      change real (fneg _) + real (fneg _) = -(_ + _); rw [real_neg, real_neg]; ring
    have eH : |real Arc.halfPi.hi + real (Arc.opp s).hi| = real Arc.halfPi.hi + -real s.hi := by
      change |_ + real (fneg _)| = _; rw [real_neg, abs_of_pos H0]
    rw [ne, eH, ph] at ea
    have ea' := abs_le.mp ea
    rw [abs_le]
    clear ea h pe S1 S2 pl' ps V hp oa o on ne eH
    constructor <;> norm_num at * <;> linarith

theorem sixth : arcsin (1/2) = Real.pi/6 := by
  have pi1 := Real.pi_gt_d4
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]

/-- **The arccosine of an input up to 1/2 in size.** -/
theorem mid_real {a : W} (fa : finite a) (lo : 1/2^27 ≤ real a) (hi : real a ≤ 1/2) :
    (Ok (asif_df_add Arc.halfPi (Arc.small a)) ∧
      |dv (asif_df_add Arc.halfPi (Arc.small a)) - arccos (-real a)| ≤ midE (real a)) ∧
    (Ok (asif_df_add Arc.halfPi (Arc.opp (Arc.small a))) ∧
      |dv (asif_df_add Arc.halfPi (Arc.opp (Arc.small a))) - arccos (real a)| ≤ midE (real a)) := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨o, e⟩ := small_any fa lo hi
  have pi2 := Real.pi_lt_d4
  have φ1 : arcsin (real a) ≤ 5237/10000 := by
    have := Real.monotone_arcsin hi
    rw [sixth] at this; linarith
  have φ0 := Real.arcsin_nonneg.mpr A0.le
  have ap := (abs_le.mp (arcsin_poly A0.le hi)).1
  have pb := (poly_bound (sq_nonneg (real a)) (by nlinarith : real a^2 ≤ 1/4)).2
  have x3 : 0 ≤ real a^3 := by positivity
  have x31 : real a^3 ≤ 1/8 := by
    calc real a^3 ≤ (1/2)^3 := pow_le_pow_left₀ A0.le hi 3
      _ = _ := by norm_num
  have x13 : 0 ≤ real a^13 := by positivity
  have x131 : real a^13 ≤ 1/2^13 := by
    calc real a^13 ≤ (1/2)^13 := pow_le_pow_left₀ A0.le hi 13
      _ = _ := by norm_num
  have cp := mul_le_mul_of_nonneg_left pb x3
  have key : (438/100 + 301/100*arcsin (real a))/2^48 + ((201/100*real a + 31/10*real a^3)/2^48 +
      13/10/2^30*real a^13 + 1/2^60) ≤ midE (real a) := by
    unfold midE; norm_num at *; linarith
  obtain ⟨⟨o1, e1⟩, o2, e2⟩ := half_add o φ0 φ1 e (by norm_num at *; linarith)
  rw [Real.arccos_neg]
  have c : arccos (real a) = Real.pi/2 - arcsin (real a) := rfl
  rw [c]
  refine ⟨⟨o1, ?_⟩, o2, e2.trans key⟩
  rw [show Real.pi - (Real.pi/2 - arcsin (real a)) = Real.pi/2 + arcsin (real a) by ring]
  exact e1.trans key

theorem full_pi : Ok AsIf.Acos.fullPi ∧ real AsIf.Acos.fullPi.hi = 13176795/2^22 ∧
    real AsIf.Acos.fullPi.lo = -6151831/2^46 ∧ |dv AsIf.Acos.fullPi - Real.pi| ≤ 98/100/2^48 := by
  have h : real AsIf.Acos.fullPi.hi = 13176795/2^22 :=
    of_val (k := 13176795*2^127) (by decide +kernel) (by push_cast; norm_num)
  have l : real AsIf.Acos.fullPi.lo = -6151831/2^46 :=
    of_val (k := -6151831*2^103) (by decide +kernel) (by push_cast; norm_num)
  obtain ⟨-, h', l', e⟩ := half_pi
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, h, l, ?_⟩
  · rw [h, l, abs_div, abs_div, abs_neg]
    norm_num [abs_of_pos]
  · have d : dv AsIf.Acos.fullPi = 2*dv Arc.halfPi := by unfold dv; rw [h, l, h', l']; norm_num
    rw [d, show 2*dv Arc.halfPi - Real.pi = 2*(dv Arc.halfPi - Real.pi/2) by ring, abs_mul, abs_two]
    norm_num [-abs_nonneg] at *; linarith

/-- **The arccosine below -1/2 and above 1/2.** -/
theorem outer_real {a : W} (fa : finite a) (lo : 1/2 ≤ real a) (hi : real a < 1) :
    (Ok (asif_df_add AsIf.Acos.fullPi (Arc.opp (Arc.twice a))) ∧
      |dv (asif_df_add AsIf.Acos.fullPi (Arc.opp (Arc.twice a))) - arccos (-real a)| ≤
        farE ((1 - real a)/2)) ∧
    (Ok (Arc.twice a) ∧ |dv (Arc.twice a) - arccos (real a)| ≤ nearE (arccos (real a))) := by
  obtain ⟨s, sq, s0, s1, sφ, o, e⟩ := twice_near fa lo hi
  have pi1 := Real.pi_gt_d4
  have pi2 := Real.pi_lt_d4
  have φ1 : arccos (real a) ≤ Real.pi/3 := by
    have h : arccos (1/2) = Real.pi/3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]
    rw [← h]; exact Real.arccos_le_arccos lo
  rw [Real.arccos_neg]
  generalize arccos (real a) = φ at *
  have S0 : 0 < s := lt_of_lt_of_le (by positivity) s0
  constructor
  · have c1 : s^3 ≤ 1/4*s := by
      rw [show s^3 = s^2*s by ring]; exact mul_le_mul_of_nonneg_right (by nlinarith) S0.le
    have z6 : 0 ≤ ((1 - real a)/2)^6 := by rw [← sq]; positivity
    have c2 : s^13 ≤ 1/2*((1 - real a)/2)^6 := by
      rw [← sq, show s^13 = s*(s^2)^6 by ring]; exact mul_le_mul_of_nonneg_right s1 (by positivity)
    have z61 : ((1 - real a)/2)^6 ≤ 1 := by rw [← sq]; exact pow_le_one₀ (by positivity) (by nlinarith)
    unfold farE
    generalize ((1 - real a)/2)^6 = Z at *
    generalize s^13 = S13 at *
    generalize s^3 = S3 at *
    obtain ⟨hp, ph, pl, pe⟩ := full_pi
    have on := ok_neg o
    have e' := abs_le.mp e
    have pe' := abs_le.mp pe
    have V0 : 0 < dv (Arc.twice a) := by norm_num at *; linarith
    have h0 := hi_pos o V0
    have ps := ok_parts o
    have sm := o.small
    rw [abs_of_pos h0, abs_of_pos V0] at ps
    rw [abs_of_pos h0] at sm
    have H0 : 0 < real AsIf.Acos.fullPi.hi + -real (Arc.twice a).hi := by
      rw [ph]; norm_num at *; linarith
    obtain ⟨oa, ea⟩ := df_add_real (r := AsIf.Acos.fullPi) (s := Arc.opp (Arc.twice a))
      (L := 1/2^24*(14668/10000 + real (Arc.twice a).hi)) hp.hi hp.lo on.hi on.lo
      (by change |_| + |real (fneg _)| ≤ _
          rw [real_neg, abs_neg, pl]; norm_num [abs_of_pos] at *; linarith)
      (by change _ ≤ _ * |_ + real (fneg _)|
          rw [real_neg, abs_of_pos H0, ph]; norm_num at *; linarith)
      (by change |_| + |real (fneg _)| ≤ _
          rw [real_neg, abs_neg, abs_of_pos h0, ph]; norm_num [abs_of_pos] at *; linarith)
    refine ⟨oa, ?_⟩
    have ne : dv (Arc.opp (Arc.twice a)) = -dv (Arc.twice a) := by
      change real (fneg _) + real (fneg _) = -(_ + _); rw [real_neg, real_neg]; ring
    have eH : |real AsIf.Acos.fullPi.hi + real (Arc.opp (Arc.twice a)).hi| =
        real AsIf.Acos.fullPi.hi + -real (Arc.twice a).hi := by
      change |_ + real (fneg _)| = _; rw [real_neg, abs_of_pos H0]
    rw [ne, eH, ph] at ea
    have ea' := abs_le.mp ea
    rw [abs_le]
    clear eH ne hp on sq H0 lo hi o oa sm ea e pe
    constructor <;> norm_num at * <;> linarith
  · refine ⟨o, e.trans ?_⟩
    have a1 : s ≤ φ/2 := by linarith
    have a3 : s^3 ≤ (φ/2)^3 := pow_le_pow_left₀ S0.le a1 3
    have a13 : s^13 ≤ (φ/2)^13 := pow_le_pow_left₀ S0.le a1 13
    have b3 : (φ/2)^3 = φ^3/8 := by ring
    rw [b3] at a3
    unfold nearE
    norm_num at *; linarith

/-! The walk over the midpoints of a result, for each function whose inverse is a sine or a cosine. -/

/-- A result far from all midpoints, or an input that has been checked. `V` is the inverse function,
which has no extremum inside `[0, B]`. -/
theorem walk {T : Bool → List ℤ} (len : ∀ c, (T c).length ≤ 36) {cells : List Arc.Cell}
    {good : W → Bool} {cos : Bool} {V : ℝ → ℝ} {B : ℝ}
    (cl : cells.all (·.clear T) = true) (ho : cells.all (·.hitsOk T good) = true)
    (en : cells.all (·.ends T) = true) (cs : ∀ u ∈ cells, u.cos = cos)
    (top : ∀ u ∈ cells, ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g ≤ B)
    (near : ∀ t, 0 ≤ t → t ≤ B → |ev (T cos) t/2^160 - V t| < 1/2^77)
    (mono : ∀ r s t c, 0 ≤ r → r ≤ s → s ≤ t → t ≤ B →
      (c ≤ V r → c ≤ V t → c ≤ V s) ∧ (V r ≤ c → V t ≤ c → V s ≤ c))
    {x : W} (fx : finite x) (x1 : |real x| < 1) {θ ε : ℝ} (hX : V θ = real x) {g a b : ℕ}
    (hg : g ≤ 150) (cov : Arc.cover g b a (cells.filter (·.g == g)) = true)
    (s0 : 2^24 ≤ θ*2^g) (s1 : θ*2^g ≤ 2^25) (δ : (ε + 1/2^88)*2^g ≤ 1/4)
    (range : ∀ z : ℕ, z % 2 = 1 → |θ*2^g - z| < 1/4 → a ≤ z ∧ z < b)
    (tol : ∀ u ∈ cells, u.g = g → ∀ t, (u.m0 : ℝ)/2^u.g ≤ t → t + 2/2^u.g ≤ ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g →
      |t - θ| < ε + 1/2^88 → |V t - V θ| ≤ u.d/2^88 - 1/2^77) :
    (∀ i, ε + 1/2^88 ≤ |θ - cut i|) ∨ good x = true := by
  have G0 : (0:ℝ) < 2^g := by positivity
  by_cases far : ∀ z : ℤ, z % 2 = 1 → (ε + 1/2^88)*2^g ≤ |θ*2^g - z|
  · exact .inl fun i => le_of_mul_le_mul_right (far_all hg s0 s1 (by linarith) far i) G0
  right
  push Not at far
  obtain ⟨z, zo, zn⟩ := far
  have zl := abs_lt.mp zn
  have z0 : 0 ≤ z := by
    by_contra n
    have : z ≤ -1 := by omega
    have : (z:ℝ) ≤ ((-1 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = m := ⟨z.toNat, by omega⟩
  rw [Int.cast_natCast] at zn
  obtain ⟨m0, m1⟩ := range m (by omega) (lt_of_lt_of_le zn δ)
  obtain ⟨u, mem, ug, i, hi, rfl⟩ := Arc.cover_sound cov (fun u hu =>
    (ends_real len (List.all_eq_true.mp en u (List.mem_of_mem_filter hu))).2.1) (z := m) (by omega) m0 m1
  have um := List.mem_of_mem_filter mem
  clear mem
  have all {p : Arc.Cell → Bool} (h : cells.all p = true) : p u = true := List.all_eq_true.mp h u um
  obtain ⟨n0, -, ends⟩ := ends_real len (all en)
  subst ug
  have hc := cs u um
  have hB := top u um
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((u.m0+2*i : ℕ) : ℝ)/2^u.g := ⟨_, rfl⟩
  have tn : |t - θ| < ε + 1/2^88 := by
    rw [ht, abs_sub_comm, show θ - ((u.m0+2*i : ℕ) : ℝ)/2^u.g =
      (θ*2^u.g - ((u.m0+2*i : ℕ) : ℝ))/2^u.g by field_simp, abs_div, abs_of_pos G0, div_lt_iff₀ G0]
    exact zn
  have m00 : 0 ≤ (u.m0 : ℝ)/2^u.g := by positivity
  have t0 : (u.m0 : ℝ)/2^u.g ≤ t := by
    rw [ht]; push_cast; gcongr; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have t2 : t ≤ ((u.m0+2*(u.n-1) : ℕ) : ℝ)/2^u.g := by
    rw [ht]; gcongr; omega
  have t3 : ((u.m0+2*(u.n-1) : ℕ) : ℝ)/2^u.g ≤ B := by
    refine le_trans ?_ hB
    gcongr; omega
  have t1 : t + 2/2^u.g ≤ ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g := by
    rw [ht, ← add_div]
    gcongr
    exact_mod_cast (by omega : u.m0+2*i+2 ≤ u.m0+2*u.n)
  have tr := tol u um rfl t t0 t1 tn
  rw [hX] at tr
  have low : 2^23/2^u.h ≤ |real x| := by
    have e0 := abs_lt.mp (near ((u.m0 : ℝ)/2^u.g) m00 ((t0.trans t2).trans t3))
    have e1 := abs_lt.mp (near (((u.m0+2*(u.n-1) : ℕ) : ℝ)/2^u.g) (by positivity) t3)
    have nr := abs_le.mp tr
    rw [hc] at ends
    simp only [Nat.mul_zero, Nat.add_zero] at ends
    rcases ends with ⟨p, q⟩ | ⟨p, q⟩
    · have := (mono _ t _ (2^23/2^u.h + u.d/2^88 - 1/2^77) m00 t0 t2 t3).1 (by linarith) (by linarith)
      exact le_trans (by linarith) (le_abs_self _)
    · have := (mono _ t _ (-(2^23/2^u.h + u.d/2^88 - 1/2^77)) m00 t0 t2 t3).2 (by linarith) (by linarith)
      exact le_trans (by linarith) (neg_le_abs _)
  exact cell_real len (all cl) (all ho) (all en) hi (V := V t)
    (by rw [← ht, hc]; exact near t (m00.trans t0) (t2.trans t3)) fx tr low x1

/-- The sum of a pair near a number far from all midpoints. -/
theorem sum_far {o : DF} (ok : Ok o) {θ ε : ℝ} (e : |dv o - θ| ≤ ε) (T0 : 0 < θ)
    (small : ε + 1/2^88 ≤ θ) (far : ∀ i, ε + 1/2^88 ≤ |θ - cut i|) : Nearest θ (fadd o.hi o.lo) := by
  have near : |dv o - θ| < ε + 1/2^88 :=
    lt_of_le_of_lt e (by linarith [(by positivity : (0:ℝ) < 1/2^88)])
  have ne : real o.hi + real o.lo ≠ 0 := by
    intro z
    have z : dv o = 0 := z
    rw [z, zero_sub, abs_neg, abs_of_pos T0] at near
    linarith
  rcases rounds_far (nearest_sum ok.hi ok.lo ne) near (by rw [abs_of_pos T0]; exact far)
    (by rw [abs_of_pos T0]; exact small) with r | r
  · exact r.2
  · linarith [r.1]

/-- The scale of a binade of results. -/
theorem scale_of {θ : ℝ} {n : ℕ} (hi : θ < 4) (lo : 1/2^n ≤ θ) :
    ∃ g, 23 ≤ g ∧ g ≤ 24+n ∧ 2^24 ≤ θ*2^g ∧ θ*2^g < 2^25 := by
  have pow (j : ℕ) : (2:ℝ)^(24+j) = 2^24*2^j := pow_add 2 24 j
  by_cases h : θ < 2
  · obtain ⟨j, hj, b0, b1⟩ := binade n h lo
    have J0 : (0:ℝ) < 2^j := by positivity
    rw [div_le_iff₀ J0] at b0
    rw [lt_div_iff₀ J0] at b1
    refine ⟨24+j, by omega, by omega, ?_, ?_⟩ <;> rw [pow j]
    · linarith [mul_le_mul_of_nonneg_left b0 (by norm_num : (0:ℝ) ≤ 2^24)]
    · linarith [mul_lt_mul_of_pos_left b1 (by norm_num : (0:ℝ) < 2^24)]
  · refine ⟨23, le_rfl, by omega, ?_, ?_⟩ <;> norm_num at * <;> linarith

/-! The assembly for the arccosine. -/

theorem good_real {x : W} (g : AsIf.Acos.good x = true) (x0 : -1 ≤ real x) (x1 : real x ≤ 1) :
    Nearest (arccos (real x)) (AsIf.Acos.fast x) := by
  unfold AsIf.Acos.good at g
  rw [forceWord_eq] at g
  generalize AsIf.Acos.fast x = y at *
  have pi1 := Real.pi_gt_d20
  have c0 : cut 0x40490fdb ≤ 63/20 := by
    unfold cut; rw [show mid 0x40490fdb = 26353591*2^127 by decide +kernel]; push_cast; norm_num
  have c1 : cut 0x40490fda ≤ Real.pi := by
    unfold cut; rw [show mid 0x40490fda = 26353589*2^127 by decide +kernel]; push_cast
    norm_num at *; linarith
  obtain ⟨y0, y1, h⟩ := between_real taylor_len (cos := true) (V := fun i => Real.cos (cut i))
    (fun i hi => taylor_near true (by rw [abs_of_pos (cut_pos i)]; exact (cut_mono hi).trans c0)) g
  simp only [ite_true] at h
  have s := Real.cos_arccos x0 x1
  have p0 := Real.arccos_nonneg (real x)
  have p1 := Real.arccos_le_pi (real x)
  refine nearest_between y0 (by omega) ?_ ?_
  · by_contra n
    have := Real.cos_le_cos_of_nonneg_of_le_pi p0
      ((cut_mono (by omega : y.toNat-1 ≤ 0x40490fda)).trans c1) (not_lt.mp n)
    linarith
  · by_contra n
    have := Real.cos_le_cos_of_nonneg_of_le_pi (cut_pos y.toNat).le p1 (not_lt.mp n)
    linarith

/-- Which of the three bounds of the arithmetic error holds for the input `X`. -/
def Kind (X ε : ℝ) : Prop := (|X| ≤ 1/2 ∧ ε = midE |X|) ∨ (X ≤ -1/2 ∧ ε = farE ((1+X)/2)) ∨
  (1/2 ≤ X ∧ ε = nearE (arccos X))

theorem third : arccos (1/2) = Real.pi/3 := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- Where the result lies for each kind. -/
theorem parts {X : ℝ} (x0 : -1 ≤ X) (x1 : X ≤ 1) :
    (|X| ≤ 1/2 → Real.pi/3 ≤ arccos X ∧ arccos X ≤ 2*Real.pi/3 ∧ |X| ≤ |Real.pi/2 - arccos X|) ∧
    (X ≤ -1/2 → 2*Real.pi/3 ≤ arccos X ∧ (1+X)/2 ≤ ((Real.pi - arccos X)/2)^2) ∧
    (1/2 ≤ X → arccos X ≤ Real.pi/3) := by
  have t2 : arccos (-(1/2)) = 2*Real.pi/3 := by rw [Real.arccos_neg, third]; ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h := abs_le.mp h
    have a := Real.arccos_le_arccos h.1
    have b := Real.arccos_le_arccos h.2
    rw [t2] at a
    rw [third] at b
    refine ⟨b, a, ?_⟩
    have s : Real.sin (Real.pi/2 - arccos X) = X := by
      rw [Real.sin_pi_div_two_sub, Real.cos_arccos x0 x1]
    calc |X| = |Real.sin (Real.pi/2 - arccos X)| := by rw [s]
      _ ≤ _ := Real.abs_sin_le_abs
  · have a := Real.arccos_le_arccos (show X ≤ -(1/2) by linarith)
    rw [t2] at a
    refine ⟨a, ?_⟩
    have e := arccos_half (X := -X) (by linarith) (by linarith)
    rw [Real.arccos_neg, sub_neg_eq_add] at e
    have p : 0 ≤ (1+X)/2 := by linarith
    have s := self_le_arcsin (Real.sqrt_nonneg ((1+X)/2)) (Real.sqrt_le_one.mpr (by linarith))
    calc (1+X)/2 = (√((1+X)/2))^2 := (Real.sq_sqrt p).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  · have := Real.arccos_le_arccos h; rwa [third] at this

theorem cos_steep {t θ : ℝ} (t0 : 0 ≤ t) (θ0 : 0 ≤ θ) :
    |Real.cos t - Real.cos θ| ≤ max t θ*|t - θ| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have a : |Real.sin ((t+θ)/2)| ≤ (t+θ)/2 := by
    have := Real.abs_sin_le_abs (x := (t+θ)/2)
    rwa [abs_of_nonneg (show 0 ≤ (t+θ)/2 by positivity)] at this
  have b : |Real.sin ((t-θ)/2)| ≤ |t-θ|/2 := by
    have := Real.abs_sin_le_abs (x := (t-θ)/2)
    rwa [abs_div, abs_two] at this
  have c : (t+θ)/2 ≤ max t θ := by linarith [le_max_left t θ, le_max_right t θ]
  have m := mul_le_mul (a.trans c) b (abs_nonneg _) ((abs_nonneg _).trans (a.trans c))
  calc 2 * |Real.sin ((t+θ)/2)| * |Real.sin ((t-θ)/2)| =
        2 * (|Real.sin ((t+θ)/2)| * |Real.sin ((t-θ)/2)|) := by ring
    _ ≤ 2*(max t θ*(|t-θ|/2)) := by linarith
    _ = _ := by ring

/-- The tolerance of a cell near `arccos X` covers the arithmetic error. -/
theorem tolerant_real {u : Arc.Cell} (ok : AsIf.Acos.tolerant u = true) (hg : u.g ≤ 36) {X t ε : ℝ}
    (x0 : -1 ≤ X) (x1 : X ≤ 1) (t0 : (u.m0 : ℝ)/2^u.g ≤ t)
    (t1 : t + 2/2^u.g ≤ ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g) (near : |t - arccos X| < ε + 1/2^88)
    (fine : ε + 1/2^88 ≤ 1/2^40) (kind : Kind X ε) :
    |Real.cos t - Real.cos (arccos X)| ≤ u.d/2^88 - 1/2^77 := by
  have pi1 := Real.pi_gt_d20
  have pi2 := Real.pi_lt_d20
  have near' := abs_lt.mp near
  have θ0 := Real.arccos_nonneg X
  have θπ := Real.arccos_le_pi X
  have T0 : 0 ≤ t := le_trans (by positivity) t0
  have step : (1:ℝ)/2^40 ≤ 2/2^u.g := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (2:ℝ)^u.g ≤ 2^36 := pow_le_pow_right₀ (by norm_num) hg
      _ ≤ _ := by norm_num
  have le {p q : ℚ} (h : p ≤ q) : (p:ℝ) ≤ q := by exact_mod_cast h
  obtain ⟨p1, p2, p3⟩ := parts x0 x1
  simp only [AsIf.Acos.tolerant, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨a, b⟩, c⟩ := ok
  have lip : |Real.cos t - Real.cos (arccos X)| ≤ |t - arccos X| := Real.abs_cos_sub_cos_le _ _
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (u.m0 : ℝ)/2^u.g := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g := ⟨_, rfl⟩
  have cL : (((u.m0 : ℚ)/2^u.g - 1/2^40 : ℚ) : ℝ) = L - 1/2^40 := by rw [hL]; push_cast; rfl
  have cH : ((((u.m0+2*u.n : ℕ) : ℚ)/2^u.g : ℚ) : ℝ) = H := by rw [hH]; push_cast; rfl
  have cD : (((u.d : ℚ)/2^88 - 1/2^77 : ℚ) : ℝ) = (u.d:ℝ)/2^88 - 1/2^77 := by push_cast; rfl
  rw [← hL] at t0
  rw [← hH] at t1
  generalize (u.m0 : ℚ)/2^u.g - 1/2^40 = qL at *
  generalize ((u.m0+2*u.n : ℕ) : ℚ)/2^u.g = qH at *
  generalize (u.d : ℚ)/2^88 - 1/2^77 = qD at *
  rw [← cD]
  unfold Kind at kind
  generalize arccos X = θ at *
  rcases kind with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · obtain ⟨q1, q2, q3⟩ := p1 h
    rcases b with (b | b) | b
    · have b := le b; push_cast at b; rw [cH] at b; norm_num at *; linarith
    · have b := le b; push_cast at b; rw [cL] at b; norm_num at *; linarith
    · refine lip.trans (near.le.trans ?_)
      generalize hq : (if 15708/10000 - qL ≤ qH - 15707/10000 then qH - 15707/10000 else
        15708/10000 - qL) = q at b
      have m1 : 15708/10000 - qL ≤ q := by rw [← hq]; split <;> [assumption; exact le_rfl]
      have m2 : qH - 15707/10000 ≤ q := by
        rw [← hq]; split
        · exact le_rfl
        · rename_i n; exact (not_le.mp n).le
      have m1 := le m1
      have m2 := le m2
      push_cast at m1 m2
      rw [cL] at m1
      rw [cH] at m2
      have hx : |X| ≤ q := by
        refine q3.trans (abs_le.mpr ⟨?_, ?_⟩) <;> norm_num at * <;> linarith
      generalize hr : (if q ≤ 1/2 then q else 1/2) = r at b
      have hx : |X| ≤ r := by
        rw [← hr]; split
        · exact hx
        · push_cast; exact h
      have b := le b
      have key : midE |X| ≤ midE r := by unfold midE; have := abs_nonneg X; gcongr
      have e : midE r = ((AsIf.Acos.midError r : ℚ) : ℝ) := by
        unfold midE AsIf.Acos.midError; push_cast; rfl
      push_cast at b; rw [← e] at b
      rw [k]; linarith
  · obtain ⟨q1, q2⟩ := p2 h
    rcases c with c | c
    · have c := le c; push_cast at c; rw [cH] at c; norm_num at *; linarith
    · refine lip.trans (near.le.trans ?_)
      generalize hq : (if ((31416/10000 - qL)/2)^2 ≤ 1/4 then ((31416/10000 - qL)/2)^2 else 1/4) = q at c
      have z0 : 0 ≤ (1+X)/2 := by linarith
      have hx : (1+X)/2 ≤ q := by
        rw [← hq]; split
        · refine q2.trans ?_
          push_cast; rw [cL]
          refine pow_le_pow_left₀ (by linarith) ?_ 2
          norm_num at *; linarith
        · push_cast; linarith
      have c := le c
      have key : farE ((1+X)/2) ≤ farE q := by unfold farE; gcongr
      have e : farE q = ((AsIf.Acos.farError q : ℚ) : ℝ) := by
        unfold farE AsIf.Acos.farError; push_cast; rfl
      push_cast at c; rw [← e] at c
      rw [k]; linarith
  · have q1 := p3 h
    rcases a with a | a
    · have a := le a; push_cast at a; rw [cL] at a; norm_num at *; linarith
    · generalize hq : (if qH ≤ 10471976/10^7 then qH else 10471976/10^7) = q at a
      have hy : max t θ ≤ q := by
        rw [← hq]; split
        · rw [cH]; refine max_le ?_ ?_ <;> linarith
        · push_cast; refine max_le ?_ ?_ <;> norm_num at * <;> linarith
      have Q0 : (0:ℝ) ≤ q := θ0.trans ((le_max_right t θ).trans hy)
      have θq : θ ≤ q := (le_max_right t θ).trans hy
      have a := le a
      have key : nearE θ ≤ nearE q := by unfold nearE; gcongr
      have e : nearE q = ((AsIf.Acos.nearError q : ℚ) : ℝ) := by
        unfold nearE AsIf.Acos.nearError; push_cast; rfl
      push_cast at a; rw [← e] at a
      refine (cos_steep T0 θ0).trans (le_trans ?_ a)
      rw [k] at near
      exact mul_le_mul hy (near.le.trans (by linarith)) (abs_nonneg _) Q0

/-- The error above 1/2 is small against the result. -/
theorem near_small {θ : ℝ} (T0 : 0 ≤ θ) (q : θ ≤ 10473/10000) : nearE θ ≤ 5/4/2^40*(θ/2) := by
  have t1 : θ/2 ≤ 5237/10000 := by linarith
  have t2 : 0 ≤ θ/2 := by linarith
  have h12 : (θ/2)^12 ≤ 1/2300 := by
    calc (θ/2)^12 ≤ (5237/10000)^12 := pow_le_pow_left₀ t2 t1 12
      _ ≤ _ := by norm_num
  have h13 : (θ/2)^13 ≤ 1/4600*θ := by
    rw [show (θ/2)^13 = (θ/2)^12*(θ/2) by ring]
    exact (mul_le_mul_of_nonneg_right h12 t2).trans (by linarith)
  have h3 : θ^3 ≤ 2*θ := by
    rw [show θ^3 = θ^2*θ by ring]; exact mul_le_mul_of_nonneg_right (by nlinarith) T0
  unfold nearE; norm_num at *; linarith

/-- The pair before the last rounding is close to the arccosine. -/
theorem core_real {x : W} (fx : finite x) (lo : 1/2^27 ≤ |real x|) (hi : |real x| < 1) :
    Ok (AsIf.Acos.core (x &&& 0x80000000#32 != 0) (x &&& 0x7fffffff#32)) ∧
      ∃ ε, 0 ≤ ε ∧ ε ≤ 3/4/2^40 ∧ ε ≤ 1/2^28*arccos (real x) ∧ Kind (real x) ε ∧
      |dv (AsIf.Acos.core (x &&& 0x80000000#32 != 0) (x &&& 0x7fffffff#32)) - arccos (real x)| ≤ ε := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have m := mag_eq x
  have ra := real_mag x
  have rc := real_code x
  have fa : finite (x &&& 0x7fffffff#32) := finite_of (by omega)
  have pi1 := Real.pi_gt_d4
  have pi2 := Real.pi_lt_d4
  obtain ⟨p1, p2, p3⟩ := parts (abs_lt.mp hi).1.le (abs_lt.mp hi).2.le
  rw [show (x &&& 0x80000000#32 != 0) = decide (2^31 ≤ x.toNat) from sign_test x]
  generalize x &&& 0x7fffffff#32 = a at *
  rw [← ra] at lo hi p1
  unfold AsIf.Acos.core
  by_cases c : a.toNat ≤ 0x3f000000
  · have b := (abs_between (x := a) (i := 0) (j := 0x3f000000) (by omega) (by omega)).2
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel, ra, abs_abs, ← ra] at b
    have b : real a ≤ 1/2 := b.trans (by push_cast; norm_num)
    rw [show BitVec.ule a 0x3f000000#32 = true by rw [BitVec.ule]; exact decide_eq_true c, cond_t]
    obtain ⟨⟨o1, e1⟩, o2, e2⟩ := mid_real fa lo b
    have A0 : 0 ≤ real a := le_trans (by positivity) lo
    have x3 : real a^3 ≤ 1/8 := by
      calc real a^3 ≤ (1/2)^3 := pow_le_pow_left₀ A0 b 3
        _ = _ := by norm_num
    have x13 : real a^13 ≤ 1/2^13 := by
      calc real a^13 ≤ (1/2)^13 := pow_le_pow_left₀ A0 b 13
        _ = _ := by norm_num
    have q := (p1 b).1
    have E0 : 0 ≤ midE (real a) := by unfold midE; positivity
    have E1 : midE (real a) ≤ 3/4/2^40 := by unfold midE; norm_num at *; linarith
    have k : Kind (real x) (midE (real a)) := .inl ⟨by rw [← ra]; exact b, by rw [ra]⟩
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, cond_t]
      rw [ra, ← rc.2 s] at e1
      rw [← ra] at e1
      exact ⟨o1, _, E0, E1, by norm_num at *; linarith, k, e1⟩
    · rw [decide_eq_false s, cond_f]
      rw [ra, ← rc.1 (by omega)] at e2
      rw [show midE (real x) = midE (real a) by rw [ra, ← rc.1 (by omega)]] at e2
      exact ⟨o2, _, E0, E1, by norm_num at *; linarith, k, e2⟩
  · have b := (abs_between (x := a) (i := 0x3f000000) (j := a.toNat % 2^31) (by omega) le_rfl).1
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel, ra, abs_abs, ← ra] at b
    have b : 1/2 ≤ real a := le_trans (by push_cast; norm_num) b
    rw [show BitVec.ule a 0x3f000000#32 = false by rw [BitVec.ule]; exact decide_eq_false c, cond_f]
    obtain ⟨⟨o1, e1⟩, o2, e2⟩ := outer_real fa b hi
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, cond_t]
      have r : -real a = real x := by rw [ra, ← rc.2 s]
      rw [r] at e1
      have q := (p2 (by linarith)).1
      have z0 : 0 ≤ (1 - real a)/2 := by linarith
      have p6 : ((1 - real a)/2)^6 ≤ 1/2^12 := by
        calc ((1 - real a)/2)^6 ≤ (1/4)^6 := pow_le_pow_left₀ z0 (by linarith) 6
          _ = _ := by norm_num
      have E1 : farE ((1 - real a)/2) ≤ 3/4/2^40 := by unfold farE; norm_num at *; linarith
      exact ⟨o1, _, by unfold farE; positivity, E1, by norm_num at *; linarith,
        .inr (.inl ⟨by linarith, by rw [← r]; rfl⟩), e1⟩
    · rw [decide_eq_false s, cond_f]
      have r : real a = real x := by rw [ra, ← rc.1 (by omega)]
      rw [r] at e2 b
      have q := p3 b
      have T0 := Real.arccos_nonneg (real x)
      have T1 : arccos (real x) ≤ 10473/10000 := by linarith
      have E1 := near_small T0 T1
      exact ⟨o2, _, by unfold nearE; positivity, E1.trans (by linarith), E1.trans (by linarith),
        .inr (.inr ⟨b, rfl⟩), e2⟩

theorem scale_ok : (AsIf.Acos.cells.all fun u => decide (u.g ≤ 36)) = true := by decide +kernel
theorem top_ok : (AsIf.Acos.cells.all fun u => decide ((u.m0+2*u.n)*10000 ≤ 31414*2^u.g)) = true := by
  decide +kernel

/-- The smallest and the largest result. -/
theorem range_real {X : ℝ} (h : |X| ≤ 1 - 1/2^24) :
    2/5793 ≤ arccos X ∧ arccos X ≤ Real.pi - 2/5793 := by
  have h := abs_le.mp h
  have hh := arccos_half (X := 1-1/2^24) (by norm_num) (by norm_num)
  have s := self_le_arcsin (Real.sqrt_nonneg ((1-(1-1/2^24))/2)) (Real.sqrt_le_one.mpr (by norm_num))
  have r : 1/5793 ≤ √((1-(1-1/2^24))/2) := Real.le_sqrt_of_sq_le (by norm_num)
  have a := Real.arccos_le_arccos h.1
  have b := Real.arccos_le_arccos h.2
  rw [Real.arccos_neg] at a
  constructor <;> linarith

theorem ordinary_input {x : W} (lo : 0x32000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000) :
    Nearest (arccos (real x)) (as_if_acosf_cr x) := by
  have fx := finite_of (x := x) (by omega)
  have size := abs_between (x := x) (i := 0x32000000) (j := 0x3f7fffff) lo (by omega)
  rw [show value F.n 0x32000000 = 2^122 by decide +kernel,
    show value F.n 0x3f7fffff = (2^24-1)*2^125 by decide +kernel] at size
  have x0 : 1/2^27 ≤ |real x| := le_trans (by push_cast; norm_num) size.1
  have x1 : |real x| ≤ 1 - 1/2^24 := size.2.trans (by norm_num)
  have X1 : |real x| < 1 := lt_of_le_of_lt x1 (by norm_num)
  have X := abs_lt.mp X1
  rw [← AsIf.Acos.fast_eq lo hi]
  by_cases hard : x ∈ AsIf.Acos.hardWords
  · exact good_real (List.all_eq_true.mp AsIf.Acos.entries_ok x hard) X.1.le X.2.le
  obtain ⟨o, ε, ε0, ε40, ε1, kind, e⟩ := core_real fx x0 X1
  have pi1 := Real.pi_gt_d20
  have pi2 := Real.pi_lt_d20
  obtain ⟨θ0, θ1⟩ := range_real x1
  have cosθ := Real.cos_arccos X.1.le X.2.le
  obtain ⟨g, g0, g1, s0, s1⟩ := scale_of (θ := arccos (real x)) (n := 12) (by linarith)
    (le_trans (by norm_num) θ0)
  have fine : ε + 1/2^88 ≤ 1/2^40 := by norm_num at *; linarith
  have G0 : (0:ℝ) < 2^g := by positivity
  have G2 : (2:ℝ)^g ≤ 2^36 := pow_le_pow_right₀ (by norm_num) (by omega)
  have δ : (ε + 1/2^88)*2^g ≤ 1/4 := by
    have k1 := mul_le_mul_of_nonneg_right ε1 G0.le
    have k2 : 1/2^28*(arccos (real x)*2^g) ≤ 1/2^28*2^25 := mul_le_mul_of_nonneg_left s1.le (by positivity)
    have k3 : (1:ℝ)/2^88*2^g ≤ 1/2^88*2^36 := mul_le_mul_of_nonneg_left G2 (by positivity)
    have k4 : (1:ℝ)/2^28*2^25 + 1/2^88*2^36 ≤ 1/4 := by norm_num
    linarith
  rcases walk taylor_len (B := 31414/10000) (V := Real.cos) (cos := true) AsIf.Acos.clear_ok
    AsIf.Acos.hits_ok AsIf.Acos.ends_ok
    (fun u hu => by simpa using List.all_eq_true.mp AsIf.Acos.cosines u hu)
    (fun u hu => by
      have h := of_decide_eq_true (List.all_eq_true.mp top_ok u hu)
      rw [div_le_iff₀ (by positivity)]
      have h : (((u.m0+2*u.n)*10000 : ℕ) : ℝ) ≤ ((31414*2^u.g : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h ⊢; linarith)
    (fun t t0 t1 => taylor_near true (by rw [abs_of_nonneg t0]; exact t1.trans (by norm_num)))
    (fun r s t c r0 rs st tB => by
      have a := Real.cos_le_cos_of_nonneg_of_le_pi r0 (by linarith) rs
      have b := Real.cos_le_cos_of_nonneg_of_le_pi (r0.trans rs) (by linarith) st
      exact ⟨fun _ h => h.trans b, fun h _ => a.trans h⟩)
    fx X1 cosθ (by omega) (AsIf.Acos.cover_ok g (by omega) g0) s0 s1.le δ
    (by
      intro z zo zn
      have zl := abs_lt.mp zn
      constructor
      · unfold AsIf.Acos.first
        split
        · rename_i h
          by_contra n
          have c : (z:ℝ) ≤ 23725000 := by exact_mod_cast (by omega : z ≤ 23725000)
          rw [h] at zl
          have a := mul_le_mul_of_nonneg_right θ0 (show (0:ℝ) ≤ 2^36 by positivity)
          have b : (23725000:ℝ) + 1/4 < 2/5793*2^36 := by norm_num
          linarith [zl.2]
        · by_contra n
          have c : ((z+1 : ℕ) : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast (by omega : z+1 ≤ 2^24)
          push_cast at c
          linarith [zl.2]
      · unfold AsIf.Acos.last
        split
        · rename_i h
          by_contra n
          have c : (26350697:ℝ) ≤ z := by exact_mod_cast (by omega : 26350697 ≤ z)
          rw [h] at zl
          have a := mul_le_mul_of_nonneg_right (θ1.trans (sub_le_sub_right pi2.le _))
            (show (0:ℝ) ≤ 2^23 by positivity)
          have b : ((3.14159265358979323847:ℝ) - 2/5793)*2^23 + 1/4 < 26350697 := by norm_num
          linarith [zl.1]
        · by_contra n
          have c : ((2^25+1 : ℕ) : ℝ) ≤ z := by exact_mod_cast (by omega : 2^25+1 ≤ z)
          push_cast at c
          linarith [zl.1])
    (fun u hu _ t t0 t1 tn => tolerant_real (List.all_eq_true.mp AsIf.Acos.tolerant_ok u hu)
      (of_decide_eq_true (List.all_eq_true.mp scale_ok u hu)) X.1.le X.2.le t0 t1 tn fine kind) with far | g
  · rw [AsIf.Acos.fast_eq lo hi, AsIf.Acos.ordinary lo hi hard]
    exact sum_far o e (by linarith) (by norm_num at *; linarith) far
  · exact good_real g X.1.le X.2.le

theorem arcsin_flat {x : ℝ} (h : |x| ≤ 1) : |arcsin x| ≤ Real.pi/2*|x| := by
  have key {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) : arcsin y ≤ Real.pi/2*y := by
    have := Real.mul_le_sin (Real.arcsin_nonneg.mpr y0) (Real.arcsin_le_pi_div_two y)
    rw [Real.sin_arcsin (by linarith) y1] at this
    have p := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ p] at this
    linarith
  rcases le_total 0 x with p | p
  · rw [abs_of_nonneg p] at h ⊢
    rw [abs_of_nonneg (Real.arcsin_nonneg.mpr p)]; exact key p h
  · rw [abs_of_nonpos p] at h ⊢
    rw [abs_of_nonpos (Real.arcsin_nonpos.mpr p), ← Real.arcsin_neg]; exact key (by linarith) h

/-- **`as_if_acosf_cr` is correctly rounded.** For every finite input from -1 to 1 the result is the
binary32 number nearest to the arccosine, ties to even. The arccosine of 1 is zero, and the result
is `+0`. -/
theorem _root_.AsIfReal.acosf_correct {x : W} (fx : finite x) (dom : |real x| ≤ 1) :
    (real x = 1 ∧ as_if_acosf_cr x = 0#32) ∨ Nearest (arccos (real x)) (as_if_acosf_cr x) := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have lx := x.isLt
  have a := abs_code x
  have pi1 := Real.pi_gt_d20
  have pi2 := Real.pi_lt_d20
  by_cases c : x.toNat % 2^31 < 0x32000000
  · right
    rw [AsIf.Acos.of_tiny c]
    have b := (abs_between (x := x) (Nat.zero_le _) c.le).2
    rw [show value F.n 0x32000000 = 2^122 by decide +kernel] at b
    have b : |real x| ≤ 1/2^27 := b.trans (by push_cast; norm_num)
    have f := arcsin_flat dom
    have f : |arcsin (real x)| ≤ 2/2^27*(8/10) := by
      refine f.trans ?_
      calc Real.pi/2*|real x| ≤ (16/10)*(1/2^27) :=
            mul_le_mul (by linarith) b (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    have f := abs_le.mp f
    refine nearest_between (by decide) (by decide) ?_ ?_
    · unfold cut Real.arccos
      rw [show mid ((0x3fc90fdb#32 : W).toNat-1) = 26353589*2^126 by decide +kernel]
      push_cast; norm_num at *; linarith
    · unfold cut Real.arccos
      rw [show mid (0x3fc90fdb#32 : W).toNat = 26353591*2^126 by decide +kernel]
      push_cast; norm_num at *; linarith
  by_cases one : 0x3f800000 ≤ x.toNat % 2^31
  · have v : x.toNat % 2^31 = 0x3f800000 := by
      by_contra n
      have := value_strict (show 0x3f800000 < x.toNat % 2^31 by omega)
      rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at this
      rw [a, div_le_one (by positivity)] at dom
      have : value F.n (x.toNat % 2^31) ≤ 2^149 := by exact_mod_cast dom
      omega
    obtain ⟨-, r1⟩ := real_one
    by_cases s : 2^31 ≤ x.toNat
    · right
      have e : x = 0xbf800000#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      have r2 : real 0xbf800000#32 = -1 :=
        of_val (k := -2^149) (by decide +kernel) (by push_cast; norm_num)
      rw [e, AsIf.Acos.of_one.2, r2, Real.arccos_neg_one]
      refine nearest_between (by decide) (by decide) ?_ ?_
      · unfold cut; rw [show mid ((0x40490fdb#32 : W).toNat-1) = 26353589*2^127 by decide +kernel]
        push_cast; norm_num at *; linarith
      · unfold cut; rw [show mid (0x40490fdb#32 : W).toNat = 26353591*2^127 by decide +kernel]
        push_cast; norm_num at *; linarith
    · left
      have e : x = 0x3f800000#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      rw [e]
      exact ⟨r1, AsIf.Acos.of_one.1⟩
  · exact .inr (ordinary_input (by omega) (by omega))

/-- The remaining inputs: outside [-1, 1], infinities included, the result is the default NaN. A NaN
gives a NaN. -/
theorem _root_.AsIfReal.acosf_special (x : W) :
    (0x3f800000 < x.toNat % 2^31 → x.toNat % 2^31 ≤ 0x7f800000 → as_if_acosf_cr x = 0x7fc00000#32) ∧
    (0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_acosf_cr x).toNat % 2^31) :=
  ⟨AsIf.Acos.of_outside, fun h => by rw [AsIf.Acos.of_nan h]; exact nan_add h⟩

end AsIfReal.Acos
