import AsIfReal.Acos
import AsIfReal.Atanpi
import AsIf.MathCore.AcospiAll

/-!
`as_if_acospif_cr` is correctly rounded. The arithmetic is that of the arccosine, multiplied by the
pair `1/pi`. The first parts also serve `asinpif`.
-/

namespace AsIfReal.Acospi
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg
open AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Rsqrt1p AsIfReal.Asin AsIfReal.Acos
open Real (arcsin arccos)
open Sqrt1pm1 (real_code finite_of)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! The Taylor polynomials of `sin (pi*t)` and `cos (pi*t)`. -/

theorem coeff_ok : ∀ cos : Bool, (AsIf.Acospi.taylorPi cos).length = 36 ∧ ∀ i < 36,
    |((AsIf.Acospi.taylorPi cos).getD i 0 : ℚ)/2^160 - coeff cos i*piQ^i| ≤ 1/2^160 := by decide +kernel

theorem taylorPi_len (c : Bool) : (AsIf.Acospi.taylorPi c).length ≤ 36 := (coeff_ok c).1.le

theorem taylorPi_near (cos : Bool) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |ev (AsIf.Acospi.taylorPi cos) t/2^160 - trig cos (Real.pi*t)| < 1/2^77 := by
  obtain ⟨len, co⟩ := coeff_ok cos
  have q1 : (piQ : ℝ) ≤ 31416/10000 := by
    have := (Rat.cast_le (K := ℝ)).mpr (show piQ ≤ 31416/10000 by decide +kernel)
    push_cast at this; exact this
  have q0 : (0:ℝ) ≤ piQ := by
    have := (Rat.cast_le (K := ℝ)).mpr (show 0 ≤ piQ by decide +kernel)
    push_cast at this; exact this
  obtain ⟨x, hx⟩ : ∃ x, x = (piQ:ℝ)*t := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have xB : |x| ≤ 31416/10000 := by
    rw [abs_of_nonneg x0, hx]
    calc (piQ:ℝ)*t ≤ 31416/10000*1 := mul_le_mul q1 t1 t0 (by norm_num)
      _ = _ := by ring
  have a := trig_near cos (x := x) (n := 36) (by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
  have s : series cos 36 x = ∑ i ∈ Finset.range 36, ((coeff cos i*piQ^i : ℚ) : ℝ)*t^i := by
    unfold series
    rw [hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rw [mul_pow]; ring
  have b : |ev (AsIf.Acospi.taylorPi cos) t/2^160 - series cos 36 x| ≤ 36*(1/2^160) := by
    rw [ev_sum, len, s, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1/2^160) fun i hi => ?_).trans (by simp)
    have c := (Rat.cast_le (K := ℝ)).mpr (co i (Finset.mem_range.mp hi))
    push_cast at c
    rw [mul_right_comm, ← div_eq_mul_inv, ← sub_mul, abs_mul, abs_pow, abs_of_nonneg t0]
    calc _ ≤ 1/2^160*1 := mul_le_mul (by push_cast; exact c) (pow_le_one₀ t0 t1) (by positivity) (by positivity)
      _ = _ := by ring
  have m : |trig cos x - trig cos (Real.pi*t)| ≤ 1/2^100 := by
    have l : |trig cos x - trig cos (Real.pi*t)| ≤ |x - Real.pi*t| := by
      cases cos
      · exact Real.abs_sin_sub_sin_le _ _
      · exact Real.abs_cos_sub_cos_le _ _
    refine l.trans ?_
    rw [hx, ← sub_mul, abs_mul, abs_of_nonneg t0, abs_sub_comm]
    calc _ ≤ 1/2^100*1 := mul_le_mul pi_near t1 t0 (by positivity)
      _ = _ := by ring
  have c : |x|^36/((Nat.factorial 36 : ℕ) : ℝ)*2 ≤ (31416/10000)^36/((Nat.factorial 36 : ℕ) : ℝ)*2 := by gcongr
  have d : (31416/10000:ℝ)^36/((Nat.factorial 36 : ℕ) : ℝ)*2 + 36*(1/2^160) + 1/2^100 < 1/2^77 := by
    norm_num [Nat.factorial]
  have t1 := abs_sub_le (ev (AsIf.Acospi.taylorPi cos) t/2^160) (series cos 36 x) (trig cos x)
  have t2 := abs_sub_le (ev (AsIf.Acospi.taylorPi cos) t/2^160) (trig cos x) (trig cos (Real.pi*t))
  rw [abs_sub_comm (series cos 36 x)] at t1
  linarith

/-! The arcsine of small numbers, with a relative error. -/

/-- `asif_df_mul` of a pair of size at most `R`. -/
theorem mul_rel {r s : DF} {R : ℝ} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi)
    (s2 : finite s.lo) (R0 : 0 ≤ R) (R1 : R ≤ 1) (rh : |real r.hi| ≤ R) (rl : |real r.lo| ≤ R/2^19)
    (sh : |real s.hi| ≤ 1/4) (sl : |real s.lo| ≤ 1/2^25) :
    finite (asif_df_mul r s).hi ∧ finite (asif_df_mul r s).lo ∧
      |real (asif_df_mul r s).hi| ≤ R + 1/2^140 ∧ |real (asif_df_mul r s).lo| ≤ R/2^22 + 1/2^140 ∧
      |dv (asif_df_mul r s) - dv r*dv s| ≤ R/2^40 + 1/2^140 := by
  have ml {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have m1 := ml rh sh
  have m2 := ml rl sh
  have m3 := ml rh sl
  have m4 := ml rl sl
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real r1 s1 (m1.trans (by linarith))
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

/-- The high part of the square of a small number. -/
theorem square_floor {a : W} {A : ℝ} (A0 : 0 < A) (o : Ok (asif_df_2prod a a)) (h : 0 < real (asif_df_2prod a a).hi)
    (e : dv (asif_df_2prod a a) = A*A) :
    (1-1/2^23)*(A*A) ≤ real (asif_df_2prod a a).hi ∧ real (asif_df_2prod a a).hi ≤ (1+1/2^23)*(A*A) := by
  have p := ok_parts o
  rw [abs_of_pos h, abs_of_pos (by rw [e]; positivity : 0 < dv (asif_df_2prod a a)), e] at p
  exact ⟨p.2.1, p.1⟩

theorem small_rel {a : W} (fa : finite a) (lo : 1/2^26 ≤ real a) (hi : real a ≤ 1/2) :
    Ok (Arc.small a) ∧ |dv (Arc.small a) - arcsin (real a)| ≤
      (21/10*real a + 31/10*real a^3)/2^48 + 13/10/2^30*real a^13 := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have x3 : 0 ≤ real a^3 := by positivity
  have x13 : 0 ≤ real a^13 := by positivity
  by_cases big : 1/2^14 ≤ real a
  · obtain ⟨o, e⟩ := Asin.small_real fa big hi
    exact ⟨o, e.trans (by linarith)⟩
  have hi := (not_le.mp big).le
  have sq0 := mul_le_mul lo lo (by positivity) A0.le
  have sq1 := mul_le_mul hi hi A0.le (by norm_num)
  obtain ⟨f2, -⟩ := mul_real fa fa (by rw [abs_of_pos (by positivity)]; norm_num at *; linarith)
  obtain ⟨o2, e2⟩ := prod_ok fa fa f2 (le_trans (by norm_num) lo) (le_trans (by norm_num) lo)
  have h2 := hi_pos o2 (by rw [e2]; positivity)
  obtain ⟨z0, z1⟩ := square_floor A0 o2 h2 e2
  obtain ⟨op, p0, p1, ep⟩ := poly_real o2 (by norm_num at *; linarith) (by norm_num at *; linarith)
  -- The cube, at most `T`.
  obtain ⟨T, hT⟩ : ∃ T, T = real (asif_df_2prod a a).hi*real a := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have T1 : T ≤ 1001/1000/2^28*real a := by
    rw [hT]
    refine mul_le_mul_of_nonneg_right ?_ A0.le
    norm_num at *; linarith
  obtain ⟨g1, g2, g3, g4, g5⟩ := mulf_crude o2 fa (by
    rw [← hT, abs_of_pos T0]; norm_num at *; linarith)
  rw [← hT, abs_of_pos T0] at g3 g4 g5
  have tiny : 1/2^146 ≤ real a/2^100 := by norm_num at *; linarith
  -- The polynomial.
  have pp := ok_parts op
  have z6 : (dv (asif_df_2prod a a))^6 ≤ 1 :=
    pow_le_one₀ (by rw [e2]; positivity) (by rw [e2]; norm_num at *; linarith)
  have ep' : |dv (asif_asin_poly_df (asif_df_2prod a a)) - polyP (dv (asif_df_2prod a a))| ≤ 1/2^24 := by
    norm_num [-abs_nonneg] at *; linarith
  have pv : |dv (asif_asin_poly_df (asif_df_2prod a a))| ≤ 192/1000 := by
    have := abs_near ep'
    rw [abs_of_nonneg (by linarith : 0 ≤ polyP (dv (asif_df_2prod a a)))] at this
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 1002/1000/2^28*real a := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨m1, m2, m3, m4, m5⟩ := mul_rel (r := asif_df_mul_f (asif_df_2prod a a) a)
    (s := asif_asin_poly_df (asif_df_2prod a a)) (R := R) g1 g2 op.hi op.lo R0
    (by rw [hR]; norm_num at *; linarith)
    (by rw [hR]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [hR]; norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  -- The product against the polynomial.
  have ap := arcsin_poly A0.le (hi.trans (by norm_num))
  have q : real a*real a = real a^2 := by ring
  have c3 : real a^3 ≤ 1/2^28*real a := by
    rw [show real a^3 = real a*real a*real a by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num at *; linarith) A0.le
  have c13 : real a^13 ≤ 1/2^28*real a := by
    rw [show real a^13 = real a^3*real a^10 by ring]
    calc real a^3*real a^10 ≤ 1/2^28*real a*1 :=
          mul_le_mul c3 (pow_le_one₀ A0.le (hi.trans (by norm_num))) (by positivity) (by positivity)
      _ = _ := by ring
  rw [e2, q] at ep' g5
  have e3 : |dv (asif_df_mul_f (asif_df_2prod a a) a)*dv (asif_asin_poly_df (asif_df_2prod a a)) -
      real a^3*polyP (real a^2)| ≤ 11/10/2^52*real a := by
    rw [show real a^2*real a = real a^3 by ring] at g5
    have a1 := abs_add_le ((dv (asif_df_mul_f (asif_df_2prod a a) a) - real a^3)*
      dv (asif_asin_poly_df (asif_df_2prod a a)))
      (real a^3*(dv (asif_asin_poly_df (asif_df_2prod a a)) - polyP (real a^2)))
    rw [show ((dv (asif_df_mul_f (asif_df_2prod a a) a) - real a^3)*
      dv (asif_asin_poly_df (asif_df_2prod a a))) +
      (real a^3*(dv (asif_asin_poly_df (asif_df_2prod a a)) - polyP (real a^2))) =
      dv (asif_df_mul_f (asif_df_2prod a a) a)*dv (asif_asin_poly_df (asif_df_2prod a a)) -
      real a^3*polyP (real a^2) by ring, abs_mul, abs_mul, abs_of_nonneg x3] at a1
    have b1 := mul_le_mul (g5.trans (show _ ≤ 1/2^60*real a by norm_num at *; linarith)) pv
      (abs_nonneg _) (by positivity)
    have b2 := mul_le_mul c3 ep' (abs_nonneg _) (by positivity)
    norm_num [-abs_nonneg] at *; linarith
  -- The sum.
  change Ok (asif_df_add _ (asif_df_mul _ _)) ∧ |dv (asif_df_add _ (asif_df_mul _ _)) - _| ≤ _
  generalize asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a) (asif_asin_poly_df (asif_df_2prod a a))
    = m at *
  have m3' := abs_le.mp m3
  have H0 : 0 < real a + real m.hi := by rw [hR] at m3'; norm_num at *; linarith
  obtain ⟨oa, ea⟩ := df_add_real (r := ⟨a, 0#32⟩) (s := m) (L := R/2^22 + 1/2^140) fa zero_word.1 m1 m2
    (by dsimp only; rw [zero_word.2, abs_zero, zero_add]; exact m4)
    (by dsimp only; rw [abs_of_pos H0]; rw [hR] at m3' ⊢; norm_num at *; linarith)
    (by dsimp only; rw [abs_of_pos A0]; rw [hR] at m3; norm_num [-abs_nonneg] at *; linarith)
  refine ⟨oa, ?_⟩
  dsimp only at ea
  rw [(word_pair fa).2, abs_of_pos H0] at ea
  generalize asif_df_add ⟨a, 0#32⟩ m = S at *
  have a1 := abs_le.mp ea
  have a2 := abs_le.mp m5
  have a3 := abs_le.mp e3
  have a4 := abs_le.mp ap
  clear pp g3 g4 g5 pv z6 sq0 sq1 e2 ea m5 e3 ap p0 p1 ep ep' m3 m4 hT T1 T0
  rw [hR] at a1 a2 m3'
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-! The products with `1/pi`. -/

/-- The error of `asin x / pi` up to 1/2. -/
noncomputable def smallP (x : ℝ) : ℝ := (264/100*x + 137/100*x^3)/2^48 + 42/100/2^30*x^13
/-- The error of `acos x / pi` above 1/2, from the result. -/
noncomputable def nearP (q : ℝ) : ℝ := (1172/100*q + 879/100*q^3)/2^48 + 294/2^30*q^13
/-- The same after a subtraction from 1. -/
noncomputable def farP (q : ℝ) : ℝ := nearP q + 1001/1000/2^48

theorem low_real {a : W} (fa : finite a) (lo : 1/2^26 ≤ real a) (hi : real a ≤ 1/2) :
    Ok (AsIf.Acospi.low a) ∧ |dv (AsIf.Acospi.low a) - 1/Real.pi*arcsin (real a)| ≤ smallP (real a) ∧
      0 < real (AsIf.Acospi.low a).hi ∧ real (AsIf.Acospi.low a).hi ≤ 0.35 := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨o, e⟩ := small_rel fa lo hi
  have pi2 := Real.pi_lt_d4
  have y1 : arcsin (real a) ≤ 5237/10000 := by
    have := Real.monotone_arcsin hi
    rw [sixth] at this; linarith
  have y0 := self_le_arcsin A0.le (hi.trans (by norm_num))
  have ap := (abs_le.mp (arcsin_poly A0.le hi)).1
  have pb := (poly_bound (sq_nonneg (real a)) (by nlinarith : real a^2 ≤ 1/4)).2
  have x3 : 0 ≤ real a^3 := by positivity
  have x13 : 0 ≤ real a^13 := by positivity
  have x31 : real a^3 ≤ 1/4*real a := by
    rw [show real a^3 = real a^2*real a by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) A0.le
  have x131 : real a^13 ≤ 1/2^12*real a := by
    rw [show real a^13 = real a^12*real a by ring]
    refine mul_le_mul_of_nonneg_right ?_ A0.le
    calc real a^12 ≤ (1/2)^12 := pow_le_pow_left₀ A0.le hi 12
      _ = _ := by norm_num
  have cp := mul_le_mul_of_nonneg_left pb x3
  obtain ⟨o', e', h0, h1⟩ := Atanpi.pi_step o (y := arcsin (real a)) (le_trans (by norm_num) (lo.trans y0))
    (by linarith) e (by norm_num at *; linarith)
  refine ⟨o', e'.trans ?_, h0, h1.trans (by linarith)⟩
  unfold smallP
  norm_num at *; linarith

theorem high_real {a : W} (fa : finite a) (lo : 1/2 ≤ real a) (hi : real a < 1) :
    Ok (AsIf.Acospi.high a) ∧
      |dv (AsIf.Acospi.high a) - 1/Real.pi*arccos (real a)| ≤ nearP (1/Real.pi*arccos (real a)) ∧
      0 < real (AsIf.Acospi.high a).hi ∧ real (AsIf.Acospi.high a).hi ≤ 0.35 := by
  obtain ⟨s, -, s0, -, sφ, o, -⟩ := twice_near fa lo hi
  obtain ⟨-, -, e⟩ := outer_real fa lo hi
  have pi0 := Real.pi_pos
  have pi1 := Real.pi_gt_d20
  have pi2 := Real.pi_lt_d20
  have φ1 : arccos (real a) ≤ Real.pi/3 := by rw [← third]; exact Real.arccos_le_arccos lo
  generalize arccos (real a) = φ at *
  have φ0 : 1/2^12 ≤ φ := by norm_num at *; linarith
  have ns := near_small (by linarith : 0 ≤ φ) (by linarith)
  obtain ⟨o', e', h0, h1⟩ := Atanpi.pi_step o (y := φ) (le_trans (by norm_num) φ0) (by linarith) e
    (by norm_num at *; linarith)
  refine ⟨o', e'.trans ?_, h0, h1.trans (by linarith)⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 1/Real.pi*φ := ⟨_, rfl⟩
  have hφ : φ = Real.pi*q := by rw [hq]; field_simp
  rw [← hq]
  have Q0 : 0 ≤ q := by rw [hq]; positivity
  have b1 : φ ≤ 31415927/10^7*q := by rw [hφ]; exact mul_le_mul_of_nonneg_right (by linarith) Q0
  have b3 : φ^3 ≤ (31415927/10^7*q)^3 := pow_le_pow_left₀ (by linarith) b1 3
  have b13 : (φ/2)^13 ≤ (31415927/10^7*q/2)^13 := pow_le_pow_left₀ (by linarith) (by linarith) 13
  rw [mul_pow] at b3
  rw [show 31415927/10^7*q/2 = 31415927/10^7/2*q by ring, mul_pow] at b13
  have q3 : 0 ≤ q^3 := by positivity
  have q13 : 0 ≤ q^13 := by positivity
  unfold nearE nearP
  generalize (φ/2)^13 = Y13 at *
  generalize φ^3 = Y3 at *
  generalize q^13 = Q13 at *
  generalize q^3 = Q3 at *
  norm_num at *; linarith

/-! The last roundings. -/

/-- The word of one rounding of a multiple of `2^-149`. -/
theorem nearest_code {w : W} {T : ℕ} (h : w.toNat = round F 1 T) : Nearest ((T:ℝ)/2^149) w := by
  have p : (0:ℝ) < 2^149 := by positivity
  have c := round_correct F (d := 1) (by decide) T
  rw [← h, F_inf] at c
  refine ⟨c.1, fun i hi => ?_⟩
  rw [c.2 i hi]
  unfold Above
  rw [Nat.one_mul, Nat.one_mul]
  have two : (2:ℝ)^150 = 2*2^149 := by norm_num
  have key : cut i = ((mid i : ℕ) : ℝ)/2/2^149 := by unfold cut; rw [two]; field_simp
  have r : (T : ℝ) = ((2*T : ℕ) : ℝ)/2 := by push_cast; ring
  rw [key, r, div_lt_div_iff_of_pos_right p, div_lt_div_iff_of_pos_right (by norm_num),
    div_left_inj₀ p.ne', div_left_inj₀ (by norm_num), Nat.cast_lt, Nat.cast_inj]
  exact Iff.rfl

theorem sum_code {p : DF} (o : Ok p) (h : 0 < dv p) : Nearest (dv p) (fadd p.hi p.lo) := by
  rcases Softsign.nearest_sum o.hi o.lo h.ne' with r | r
  · exact r.2
  · exact absurd r.1 (not_lt.mpr h.le)

/-- `1/2 + p`, rounded once. -/
theorem flop_code {p : DF} (ok : Ok p) (p0 : 0 < real p.hi) (p1 : real p.hi ≤ 0.35) :
    ∃ T : ℕ, 0 < T ∧ (AsIf.Acospi.flop p).toNat = round F 1 T ∧ (T:ℝ)/2^149 = 1/2 + dv p := by
  have hv : val 0x3f000000#32 = 2^148 := by decide +kernel
  have hf : finite 0x3f000000#32 := by unfold finite; decide +kernel
  have hr : real 0x3f000000#32 = 1/2 := by unfold real; rw [hv]; push_cast; norm_num
  have low := Atanpi.ok_low ok
  have H0 : 0 < val p.hi := by
    unfold real at p0
    have := pos_of_mul_pos_left (by rw [div_eq_mul_inv] at p0; exact p0) (by positivity : (0:ℝ) ≤ (2^149)⁻¹)
    exact_mod_cast this
  have H1 : val p.hi ≤ 3*2^146 := by
    unfold real at p1
    rw [div_le_iff₀ (by positivity)] at p1
    have : (val p.hi : ℝ) ≤ 3*2^146 := p1.trans (by norm_num)
    exact_mod_cast this
  have q := two_pair hf ok.hi (by
    rw [abs_of_pos p0, hr, abs_of_pos (by norm_num)]
    refine (add_le_add_right p1 _).trans ?_
    norm_num)
  rw [hv] at q
  have sm := q.small
  have ss := q.sum
  have r := LogTools.rto_sum q.hi q.lo ok.lo (by omega) (by omega) (by omega)
  change _ ∧ (AsIf.Acospi.flop p).toNat = _ ∧ _ at r
  rw [ss] at r
  obtain ⟨-, code, -⟩ := r
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (T:ℤ) = 2^148 + val p.hi + val p.lo :=
    ⟨(2^148 + val p.hi + val p.lo).toNat, by omega⟩
  rw [← hT, ite_eq_right (by omega), Nat.add_zero, Int.natAbs_natCast] at code
  refine ⟨T, by omega, code, ?_⟩
  have hT : (T:ℝ) = 2^148 + (val p.hi:ℝ) + (val p.lo:ℝ) := by exact_mod_cast hT
  rw [hT]; unfold dv real
  rw [show (1:ℝ)/2 = 2^148/2^149 by norm_num]; ring

/-- `c - p` for `c` from 1/2 to 1 and `p` up to 0.35. -/
theorem minus_real {c : W} {p : DF} (fc : finite c) (c0 : 1/2 ≤ real c) (c1 : real c ≤ 1) (ok : Ok p)
    (p0 : 0 < real p.hi) (p1 : real p.hi ≤ 0.35) : Ok (asif_df_add_f (Arc.opp p) c) ∧
      |dv (asif_df_add_f (Arc.opp p) c) - (real c - dv p)| ≤ 1001/1000/2^48*real c := by
  have on := ok_neg ok
  have s := ok.small
  rw [abs_of_pos p0] at s
  have H : 0 < -real p.hi + real c := by linarith
  obtain ⟨o, t, -, -, t3, e⟩ := addf_real (r := Arc.opp p) (q := c) on.hi on.lo
    (by change |real (fneg _)| ≤ _*|real (fneg _)|
        rw [real_neg, real_neg, abs_neg, abs_neg, abs_of_pos p0]; norm_num [-abs_nonneg] at *; linarith) fc
    (by change |real (fneg _)| + _ ≤ _
        rw [real_neg, abs_neg, abs_of_pos p0, abs_of_pos (by linarith)]; norm_num at *; linarith)
    (by change |real (fneg _)| ≤ _*|real (fneg _) + _|
        rw [real_neg, abs_neg, abs_of_pos p0, abs_of_pos H]; norm_num at *; linarith)
  refine ⟨o, ?_⟩
  change |t| ≤ _*|real (fneg _) + _| at t3
  change _ ≤ _*(|t| + |real (fneg _)|) at e
  rw [real_neg, abs_of_pos H] at t3
  rw [real_neg, abs_neg] at e
  have ne : dv (Arc.opp p) = -dv p := by
    change real (fneg _) + real (fneg _) = -(_ + _); rw [real_neg, real_neg]; ring
  rw [ne, show -dv p + real c = real c - dv p by ring] at e
  refine e.trans ?_
  norm_num [-abs_nonneg] at *; linarith

/-! The assembly. -/

/-- Which of the three bounds of the arithmetic error holds for the input `X` and the result `r`. -/
def Kind (X r ε : ℝ) : Prop := (|X| ≤ 1/2 ∧ ε = smallP |X|) ∨ (X ≤ -1/2 ∧ ε = farP (1-r)) ∨
  (1/2 ≤ X ∧ ε = nearP r)

theorem nearP_small {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1/3) : nearP q ≤ 1/2^40*q := by
  have h12 : q^12 ≤ 1/500000 := by
    calc q^12 ≤ (1/3)^12 := pow_le_pow_left₀ q0 q1 12
      _ ≤ _ := by norm_num
  have h13 : q^13 ≤ 1/500000*q := by
    rw [show q^13 = q^12*q by ring]; exact mul_le_mul_of_nonneg_right h12 q0
  have h3 : q^3 ≤ q := by
    rw [show q^3 = q^2*q by ring]
    calc q^2*q ≤ 1*q := mul_le_mul_of_nonneg_right (by nlinarith) q0
      _ = q := one_mul q
  unfold nearP
  norm_num at *; linarith

theorem core_real {x : W} (fx : finite x) (lo : 1/2^26 ≤ |real x|) (hi : |real x| < 1) :
    ∃ v ε, Nearest v (AsIf.Acospi.core (x &&& 0x80000000#32 != 0) (x &&& 0x7fffffff#32)) ∧
      |v - 1/Real.pi*arccos (real x)| ≤ ε ∧ 0 ≤ ε ∧ ε ≤ 3/4/2^40 ∧
      ε ≤ 1/2^28*(1/Real.pi*arccos (real x)) ∧ Kind (real x) (1/Real.pi*arccos (real x)) ε := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have m := mag_eq x
  have ra := real_mag x
  have rc := real_code x
  have fa : finite (x &&& 0x7fffffff#32) := finite_of (by omega)
  have pi0 := Real.pi_pos
  have third (r : ℝ) : 1/Real.pi*(Real.pi/2 + r) = 1/2 + 1/Real.pi*r := by field_simp
  obtain ⟨p1, p2, p3⟩ := parts (abs_lt.mp hi).1.le (abs_lt.mp hi).2.le
  have inv (y : ℝ) : 1/Real.pi*(Real.pi*y) = y := by field_simp
  have mono {y z : ℝ} (h : y ≤ z) : 1/Real.pi*y ≤ 1/Real.pi*z := mul_le_mul_of_nonneg_left h (by positivity)
  rw [show (x &&& 0x80000000#32 != 0) = decide (2^31 ≤ x.toNat) from sign_test x]
  generalize x &&& 0x7fffffff#32 = a at *
  rw [← ra] at lo hi p1
  unfold AsIf.Acospi.core
  by_cases c : a.toNat ≤ 0x3f000000
  · have b := (abs_between (x := a) (i := 0) (j := 0x3f000000) (by omega) (by omega)).2
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel, ra, abs_abs, ← ra] at b
    have b : real a ≤ 1/2 := b.trans (by push_cast; norm_num)
    rw [show BitVec.ule a 0x3f000000#32 = true by rw [BitVec.ule]; exact decide_eq_true c, cond_t]
    obtain ⟨o, e, h0, h1⟩ := low_real fa lo b
    have A0 : 0 ≤ real a := le_trans (by positivity) lo
    have x3 : real a^3 ≤ 1/8 := by
      calc real a^3 ≤ (1/2)^3 := pow_le_pow_left₀ A0 b 3
        _ = _ := by norm_num
    have x13 : real a^13 ≤ 1/2^13 := by
      calc real a^13 ≤ (1/2)^13 := pow_le_pow_left₀ A0 b 13
        _ = _ := by norm_num
    have q := mono (p1 b).1
    rw [show Real.pi/3 = Real.pi*(1/3) by ring, inv] at q
    have E0 : 0 ≤ smallP (real a) := by unfold smallP; positivity
    have E1 : smallP (real a) ≤ 1/2^30 := by unfold smallP; norm_num at *; linarith
    have E2 : smallP (real a) ≤ 3/4/2^40 := by unfold smallP; norm_num at *; linarith
    have k : Kind (real x) (1/Real.pi*arccos (real x)) (smallP (real a)) :=
      .inl ⟨by rw [← ra]; exact b, by rw [ra]⟩
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, cond_t]
      obtain ⟨T, -, code, val⟩ := flop_code o h0 h1
      refine ⟨_, _, nearest_code code, ?_, E0, E2, by norm_num at *; linarith, k⟩
      have r : real x = -real a := by rw [ra]; exact rc.2 s
      rw [val, r, Real.arccos_neg, show Real.pi - arccos (real a) = Real.pi/2 + arcsin (real a) by
        unfold Real.arccos; ring, third, add_sub_add_left_eq_sub]
      exact e
    · rw [decide_eq_false s, cond_f]
      obtain ⟨T, -, code, val⟩ := Atanpi.flip_code o h0 h1
      refine ⟨_, _, nearest_code code, ?_, E0, E2, by norm_num at *; linarith, k⟩
      have r : real x = real a := by rw [ra]; exact rc.1 (by omega)
      rw [val, r, show arccos (real a) = Real.pi/2 + -arcsin (real a) by unfold Real.arccos; ring, third,
        mul_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_left, abs_sub_comm]
      exact e
  · have b := (abs_between (x := a) (i := 0x3f000000) (j := a.toNat % 2^31) (by omega) le_rfl).1
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel, ra, abs_abs, ← ra] at b
    have b : 1/2 ≤ real a := le_trans (by push_cast; norm_num) b
    rw [show BitVec.ule a 0x3f000000#32 = false by rw [BitVec.ule]; exact decide_eq_false c, cond_f]
    obtain ⟨o, e, h0, h1⟩ := high_real fa b hi
    have φ1 : arccos (real a) ≤ Real.pi/3 := by rw [← Acos.third]; exact Real.arccos_le_arccos b
    have φ0 := Real.arccos_nonneg (real a)
    have q1 := mono φ1
    rw [show Real.pi/3 = Real.pi*(1/3) by ring, inv] at q1
    obtain ⟨q, hq⟩ : ∃ q, q = 1/Real.pi*arccos (real a) := ⟨_, rfl⟩
    have Q0 : 0 ≤ q := by rw [hq]; positivity
    rw [← hq] at q1 e
    have ns := nearP_small Q0 q1
    have n0 : 0 ≤ nearP q := by unfold nearP; positivity
    have e' := abs_le.mp e
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, cond_t]
      have r : real x = -real a := by rw [ra]; exact rc.2 s
      have hr : 1/Real.pi*arccos (real x) = 1 - q := by
        rw [r, Real.arccos_neg, mul_sub, ← hq]; field_simp
      obtain ⟨f1, v1⟩ := real_one
      obtain ⟨o1, e1⟩ := minus_real f1 (by rw [v1]; norm_num) v1.le o h0 h1
      rw [v1, mul_one] at e1
      change Ok (AsIf.Acospi.fromOne (AsIf.Acospi.high a)) at o1
      change |dv (AsIf.Acospi.fromOne (AsIf.Acospi.high a)) - (1 - dv (AsIf.Acospi.high a))| ≤ _ at e1
      have e1' := abs_le.mp e1
      have E : farP q ≤ 3/4/2^40 := by unfold farP; norm_num at *; linarith
      refine ⟨_, farP q, sum_code o1 (by norm_num at *; linarith), ?_, by unfold farP; positivity, E, ?_, ?_⟩
      · rw [hr]; unfold farP; rw [abs_le]; constructor <;> linarith
      · rw [hr]; norm_num at *; linarith
      · rw [hr]; exact .inr (.inl ⟨by rw [r]; linarith, by rw [sub_sub_cancel]⟩)
    · rw [decide_eq_false s, cond_f]
      have r : real x = real a := by rw [ra]; exact rc.1 (by omega)
      have q0 : 1/2^14 ≤ q := by
        obtain ⟨s, -, s0, -, sφ, -, -⟩ := twice_near fa b hi
        have := mono sφ
        rw [← hq] at this
        have i := Atanpi.inv_size.1
        have : 0.3183*(2*s) ≤ 1/Real.pi*(2*s) := mul_le_mul_of_nonneg_right i.le (by linarith [show (0:ℝ) < 1/2^13 by positivity])
        norm_num at *; linarith
      refine ⟨_, nearP q, sum_code o (by norm_num at *; linarith), ?_, n0, by norm_num at *; linarith, ?_, ?_⟩
      · rw [r, ← hq]; exact e
      · rw [r, ← hq]; norm_num at *; linarith
      · rw [r, ← hq]; exact .inr (.inr ⟨b, rfl⟩)

/-- The distance of two inputs from that of the results. -/
theorem cos_near {t r : ℝ} : |Real.cos (Real.pi*t) - Real.cos (Real.pi*r)| ≤ 31416/10^4*|t-r| := by
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d6]) (abs_nonneg _)

theorem cos_steep_pi {t r y : ℝ} (t0 : 0 ≤ t) (r0 : 0 ≤ r) (ty : t ≤ y) (ry : r ≤ y) :
    |Real.cos (Real.pi*t) - Real.cos (Real.pi*r)| ≤ 98697/10^4*y*|t-r| := by
  have p := Real.pi_pos
  have p2 := Real.pi_lt_d6
  refine (cos_steep (by positivity) (by positivity)).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos p]
  have m : max (Real.pi*t) (Real.pi*r) ≤ Real.pi*y :=
    max_le (mul_le_mul_of_nonneg_left ty p.le) (mul_le_mul_of_nonneg_left ry p.le)
  calc _ ≤ Real.pi*y*(Real.pi*|t-r|) := mul_le_mul_of_nonneg_right m (by positivity)
    _ = Real.pi^2*(y*|t-r|) := by ring
    _ ≤ 98697/10^4*(y*|t-r|) := mul_le_mul_of_nonneg_right (by nlinarith)
        (mul_nonneg (r0.trans ry) (abs_nonneg _))
    _ = _ := by ring

/-- The tolerance of a cell near the result covers the arithmetic error. -/
theorem tolerant_real {u : Arc.Cell} (ok : AsIf.Acospi.tolerant u = true) (hg : u.g ≤ 38) {X t ε r : ℝ}
    (x0 : -1 ≤ X) (x1 : X ≤ 1) (hr : r = 1/Real.pi*arccos X) (t0 : (u.m0 : ℝ)/2^u.g ≤ t)
    (t1 : t + 2/2^u.g ≤ ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g) (near : |t - r| < ε + 1/2^88)
    (fine : ε + 1/2^88 ≤ 1/2^40) (kind : Kind X r ε) :
    |Real.cos (Real.pi*t) - Real.cos (Real.pi*r)| ≤ u.d/2^88 - 1/2^77 := by
  have pi0 := Real.pi_pos
  have pi1 := Real.pi_gt_d6
  have pi2 := Real.pi_lt_d6
  have near' := abs_lt.mp near
  have hφ : arccos X = Real.pi*r := by rw [hr]; field_simp
  have φ0 := Real.arccos_nonneg X
  have φ1 := Real.arccos_le_pi X
  have T0 : 0 ≤ t := le_trans (by positivity) t0
  have step : (1:ℝ)/2^40 ≤ 2/2^u.g := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (2:ℝ)^u.g ≤ 2^38 := pow_le_pow_right₀ (by norm_num) hg
      _ ≤ _ := by norm_num
  have le {p q : ℚ} (h : p ≤ q) : (p:ℝ) ≤ q := by exact_mod_cast h
  obtain ⟨p1, p2, p3⟩ := parts x0 x1
  rw [hφ] at p1 p2 p3 φ0 φ1
  have scale {a b : ℝ} (h : Real.pi*a ≤ Real.pi*b) : a ≤ b := le_of_mul_le_mul_left h pi0
  have R0 : 0 ≤ r := scale (by linarith)
  have R1 : r ≤ 1 := scale (by linarith)
  simp only [AsIf.Acospi.tolerant, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨a, b⟩, c⟩ := ok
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
  clear hr hφ x0 x1 hL hH cD
  rcases kind with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · obtain ⟨q1, q2, q3⟩ := p1 h
    have q1 : 1/3 ≤ r := scale (by linarith)
    have q2 : r ≤ 2/3 := scale (by linarith)
    rw [show Real.pi/2 - Real.pi*r = Real.pi*(1/2-r) by ring, abs_mul, abs_of_pos pi0] at q3
    rcases b with (b | b) | b
    · have b := le b; push_cast at b; rw [cH] at b; norm_num at *; linarith
    · have b := le b; push_cast at b; rw [cL] at b; norm_num at *; linarith
    · refine cos_near.trans ?_
      generalize hq : (if 1/2 - qL ≤ qH - 1/2 then 31416/10^4*(qH - 1/2) else 31416/10^4*(1/2 - qL)) = q at b
      have m1 : 31416/10^4*(1/2 - qL) ≤ q := by
        rw [← hq]; split
        · rename_i n; exact mul_le_mul_of_nonneg_left n (by norm_num)
        · exact le_rfl
      have m2 : 31416/10^4*(qH - 1/2) ≤ q := by
        rw [← hq]; split
        · exact le_rfl
        · rename_i n; exact mul_le_mul_of_nonneg_left (not_le.mp n).le (by norm_num)
      have m1 := le m1
      have m2 := le m2
      push_cast at m1 m2
      rw [cL] at m1
      rw [cH] at m2
      have hx : |X| ≤ q := by
        have b1 : |1/2 - r| ≤ q/(31416/10^4) := by
          rw [abs_le]; constructor <;> norm_num at * <;> linarith
        refine q3.trans ((mul_le_mul_of_nonneg_left b1 pi0.le).trans ?_)
        have Q0 : 0 ≤ (q:ℝ)/(31416/10^4) := (abs_nonneg _).trans b1
        calc Real.pi*(q/(31416/10^4)) ≤ 31416/10^4*(q/(31416/10^4)) :=
              mul_le_mul_of_nonneg_right (by norm_num at *; linarith) Q0
          _ = q := by field_simp
      generalize hr : (if q ≤ 1/2 then q else 1/2) = r' at b
      have hx : |X| ≤ r' := by
        rw [← hr]; split
        · exact hx
        · push_cast; exact h
      have b := le b
      have key : smallP |X| ≤ smallP r' := by unfold smallP; have := abs_nonneg X; gcongr
      have e : smallP r' = ((AsIf.Acospi.midError r' : ℚ) : ℝ) := by
        unfold smallP AsIf.Acospi.midError; push_cast; rfl
      push_cast at b; rw [← e] at b
      refine le_trans ?_ b
      rw [k] at near
      exact mul_le_mul_of_nonneg_left (near.le.trans (by linarith)) (by norm_num)
  · obtain ⟨q1, -⟩ := p2 h
    have q1 : 2/3 ≤ r := scale (by linarith)
    rcases c with c | c
    · have c := le c; push_cast at c; rw [cH] at c; norm_num at *; linarith
    · refine cos_near.trans ?_
      generalize hq : (if 1 - qL ≤ 3333334/10^7 then 1 - qL else 3333334/10^7) = q at c
      have hx : 1 - r ≤ q := by
        rw [← hq]; split
        · push_cast; rw [cL]; norm_num at *; linarith
        · push_cast; norm_num at *; linarith
      have z0 : 0 ≤ 1 - r := by linarith
      have c := le c
      have key : farP (1-r) ≤ farP q := by unfold farP nearP; gcongr
      have e : farP q = ((AsIf.Acospi.farError q : ℚ) : ℝ) := by
        unfold farP nearP AsIf.Acospi.farError AsIf.Acospi.nearError; push_cast; rfl
      push_cast at c; rw [← e] at c
      refine le_trans ?_ c
      rw [k] at near
      exact mul_le_mul_of_nonneg_left (near.le.trans (by linarith)) (by norm_num)
  · have q1 : r ≤ 1/3 := scale (by linarith [p3 h])
    rcases a with a | a
    · have a := le a; push_cast at a; rw [cL] at a; norm_num at *; linarith
    · generalize hq : (if qH ≤ 3333334/10^7 then qH else 3333334/10^7) = q at a
      have hy : t ≤ q ∧ r ≤ q := by
        rw [← hq]; split
        · rw [cH]; constructor <;> linarith
        · push_cast; constructor <;> norm_num at * <;> linarith
      have a := le a
      have Q0 : (0:ℝ) ≤ q := R0.trans hy.2
      have key : nearP r ≤ nearP q := by have := hy.2; unfold nearP; gcongr
      have e : nearP q = ((AsIf.Acospi.nearError q : ℚ) : ℝ) := by
        unfold nearP AsIf.Acospi.nearError; push_cast; rfl
      push_cast at a; rw [← e] at a
      refine (cos_steep_pi T0 R0 hy.1 hy.2).trans (le_trans ?_ a)
      rw [k] at near
      exact mul_le_mul_of_nonneg_left (near.le.trans (by linarith)) (by positivity)

/-- The sum of a binary32 result and its midpoints below 1. -/
theorem cut_top : cut 0x3f7fffff ≤ 1 := by
  unfold cut; rw [show mid 0x3f7fffff = (2^25-1)*2^125 by decide +kernel]; push_cast; norm_num

theorem good_real {x y : W} (g : Arc.between AsIf.Acospi.taylorPi true 77 0x3f7fffff x y = true)
    (x0 : -1 ≤ real x) (x1 : real x ≤ 1) : Nearest (1/Real.pi*arccos (real x)) y := by
  have p := Real.pi_pos
  obtain ⟨y0, y1, h⟩ := between_real taylorPi_len (cos := true) (V := fun i => Real.cos (Real.pi*cut i))
    (fun i hi => taylorPi_near true (cut_pos i).le ((cut_mono hi).trans cut_top)) g
  simp only [ite_true] at h
  have s := Real.cos_arccos x0 x1
  have p0 := Real.arccos_nonneg (real x)
  have p1 := Real.arccos_le_pi (real x)
  obtain ⟨r, hr⟩ : ∃ r, r = 1/Real.pi*arccos (real x) := ⟨_, rfl⟩
  have hφ : arccos (real x) = Real.pi*r := by rw [hr]; field_simp
  rw [← hr]
  rw [hφ] at s p0 p1
  refine nearest_between y0 (by omega) ?_ ?_
  · by_contra n
    have c := (cut_mono (by omega : y.toNat-1 ≤ 0x3f7fffff)).trans cut_top
    have := Real.cos_le_cos_of_nonneg_of_le_pi p0 (by nlinarith : Real.pi*cut (y.toNat-1) ≤ Real.pi)
      (mul_le_mul_of_nonneg_left (not_lt.mp n) p.le)
    linarith
  · by_contra n
    have := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg p.le (cut_pos y.toNat).le) p1
      (mul_le_mul_of_nonneg_left (not_lt.mp n) p.le)
    linarith

theorem scale_ok : (AsIf.Acospi.cells.all fun u => decide (u.g ≤ 38)) = true := by decide +kernel
theorem top_ok : (AsIf.Acospi.cells.all fun u => decide (u.m0+2*u.n ≤ 2^u.g)) = true := by decide +kernel

theorem ordinary_input {x : W} (lo : 0x32800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000) :
    Nearest (1/Real.pi*arccos (real x)) (as_if_acospif_cr x) := by
  have fx := finite_of (x := x) (by omega)
  have size := abs_between (x := x) (i := 0x32800000) (j := 0x3f7fffff) lo (by omega)
  rw [show value F.n 0x32800000 = 2^123 by decide +kernel,
    show value F.n 0x3f7fffff = (2^24-1)*2^125 by decide +kernel] at size
  have x0 : 1/2^26 ≤ |real x| := le_trans (by push_cast; norm_num) size.1
  have x1 : |real x| ≤ 1 - 1/2^24 := size.2.trans (by norm_num)
  have X1 : |real x| < 1 := lt_of_le_of_lt x1 (by norm_num)
  have X := abs_lt.mp X1
  have good (h : AsIf.Acospi.good x = true) : Nearest (1/Real.pi*arccos (real x)) (as_if_acospif_cr x) := by
    unfold AsIf.Acospi.good at h
    rw [AsIf.Acospi.fast_eq lo hi] at h
    exact good_real h X.1.le X.2.le
  by_cases hard : x = 0x3f019994#32
  · exact good (hard ▸ AsIf.Acospi.entry_ok)
  obtain ⟨v, ε, nv, e, ε0, ε40, ε1, kind⟩ := core_real fx x0 X1
  have pi0 := Real.pi_pos
  have cosθ := Real.cos_arccos X.1.le X.2.le
  obtain ⟨θ0, θ1⟩ := range_real x1
  obtain ⟨r, hr⟩ : ∃ r, r = 1/Real.pi*arccos (real x) := ⟨_, rfl⟩
  have hφ : arccos (real x) = Real.pi*r := by rw [hr]; field_simp
  rw [← hr] at e ε1 kind ⊢
  rw [hφ] at cosθ
  have i := Atanpi.inv_size.1
  have r0 : 0.3183*(2/5793) ≤ r := by
    rw [hr]; exact mul_le_mul i.le θ0 (by norm_num) (by positivity)
  have r1 : r ≤ 1 - 0.3183*(2/5793) := by
    have a := mul_le_mul_of_nonneg_left θ1 (by positivity : 0 ≤ 1/Real.pi)
    rw [← hr, mul_sub, one_div_mul_cancel pi0.ne'] at a
    have b : 0.3183*(2/5793) ≤ 1/Real.pi*(2/5793) := mul_le_mul_of_nonneg_right i.le (by norm_num)
    linarith
  obtain ⟨g, g0, g1, s0, s1⟩ := scale_of (θ := r) (n := 14) (by norm_num at *; linarith)
    (le_trans (by norm_num) r0)
  have fine : ε + 1/2^88 ≤ 1/2^40 := by norm_num at *; linarith
  have G0 : (0:ℝ) < 2^g := by positivity
  have G2 : (2:ℝ)^g ≤ 2^38 := pow_le_pow_right₀ (by norm_num) (by omega)
  have g25 : 25 ≤ g := by
    by_contra n
    have : (2:ℝ)^g ≤ 2^24 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : r*2^g ≤ (1 - 0.3183*(2/5793))*2^24 := mul_le_mul r1 this G0.le (by norm_num)
    norm_num at *; linarith
  have δ : (ε + 1/2^88)*2^g ≤ 1/4 := by
    have k1 := mul_le_mul_of_nonneg_right ε1 G0.le
    have k2 : 1/2^28*(r*2^g) ≤ 1/2^28*2^25 := mul_le_mul_of_nonneg_left s1.le (by positivity)
    have k3 : (1:ℝ)/2^88*2^g ≤ 1/2^88*2^38 := mul_le_mul_of_nonneg_left G2 (by positivity)
    have k4 : (1:ℝ)/2^28*2^25 + 1/2^88*2^38 ≤ 1/4 := by norm_num
    linarith
  rcases walk taylorPi_len (B := 1) (V := fun t => Real.cos (Real.pi*t)) (cos := true) AsIf.Acospi.clear_ok
    AsIf.Acospi.hits_ok AsIf.Acospi.ends_ok
    (fun u hu => by simpa using List.all_eq_true.mp AsIf.Acospi.cosines u hu)
    (fun u hu => by
      have h := of_decide_eq_true (List.all_eq_true.mp top_ok u hu)
      rw [div_le_one (by positivity)]
      exact_mod_cast h)
    (fun t t0 t1 => taylorPi_near true t0 t1)
    (fun r s t c r0 rs st tB => by
      have a := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi0.le r0)
        (by nlinarith : Real.pi*s ≤ Real.pi) (mul_le_mul_of_nonneg_left rs pi0.le)
      have b := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi0.le (r0.trans rs))
        (by nlinarith : Real.pi*t ≤ Real.pi) (mul_le_mul_of_nonneg_left st pi0.le)
      exact ⟨fun _ h => h.trans b, fun h _ => a.trans h⟩)
    fx X1 cosθ (by omega) (AsIf.Acospi.cover_ok g (by omega) g25) s0 s1.le δ
    (by
      intro z zo zn
      have zl := abs_lt.mp zn
      constructor
      · unfold AsIf.Acospi.first
        split
        · rename_i h
          by_contra n
          have c : (z:ℝ) ≤ 30206674 := by exact_mod_cast (by omega : z ≤ 30206674)
          rw [h] at zl
          have a := mul_le_mul_of_nonneg_right r0 (show (0:ℝ) ≤ 2^38 by positivity)
          have b : (30206674:ℝ) + 1/4 < 0.3183*(2/5793)*2^38 := by norm_num
          linarith [zl.2]
        · by_contra n
          have c : ((z+1 : ℕ) : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast (by omega : z+1 ≤ 2^24)
          push_cast at c
          linarith [zl.2]
      · unfold AsIf.Acospi.last
        split
        · rename_i h
          by_contra n
          have c : (33550747:ℝ) ≤ z := by exact_mod_cast (by omega : 33550747 ≤ z)
          rw [h] at zl
          have a := mul_le_mul_of_nonneg_right r1 (show (0:ℝ) ≤ 2^25 by positivity)
          have b : ((1:ℝ) - 0.3183*(2/5793))*2^25 + 1/4 < 33550747 := by norm_num
          linarith [zl.1]
        · by_contra n
          have c : ((2^25+1 : ℕ) : ℝ) ≤ z := by exact_mod_cast (by omega : 2^25+1 ≤ z)
          push_cast at c
          linarith [zl.1])
    (fun u hu _ t t0 t1 tn => tolerant_real (List.all_eq_true.mp AsIf.Acospi.tolerant_ok u hu)
      (of_decide_eq_true (List.all_eq_true.mp scale_ok u hu)) X.1.le X.2.le hr t0 t1 tn fine kind) with far | g
  · rw [AsIf.Acospi.ordinary lo hi hard]
    exact nearest_far nv (lt_of_le_of_lt e (by linarith [(by positivity : (0:ℝ) < 1/2^88)])) far
  · rw [hr]; exact good g

/-- **`as_if_acospif_cr` is correctly rounded.** For every finite input from -1 to 1 the result is the
binary32 number nearest to `acos x / pi`, ties to even. For the input 1 this is zero, and the result
is `+0`. -/
theorem _root_.AsIfReal.acospif_correct {x : W} (fx : finite x) (dom : |real x| ≤ 1) :
    (real x = 1 ∧ as_if_acospif_cr x = 0#32) ∨ Nearest (arccos (real x)/Real.pi) (as_if_acospif_cr x) := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have lx := x.isLt
  have a := abs_code x
  have pi0 := Real.pi_pos
  rw [div_eq_mul_one_div, mul_comm]
  by_cases c : x.toNat % 2^31 < 0x32800000
  · right
    rw [AsIf.Acospi.of_tiny c]
    have b := (abs_between (x := x) (Nat.zero_le _) c.le).2
    rw [show value F.n 0x32800000 = 2^123 by decide +kernel] at b
    have b : |real x| ≤ 1/2^26 := b.trans (by push_cast; norm_num)
    have f := arcsin_flat dom
    have f : |1/Real.pi*arcsin (real x)| ≤ 1/2^27 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 1/Real.pi*|arcsin (real x)| ≤ 1/Real.pi*(Real.pi/2*|real x|) :=
            mul_le_mul_of_nonneg_left f (by positivity)
        _ = 1/2*|real x| := by field_simp
        _ ≤ _ := by norm_num at *; linarith
    have f := abs_le.mp f
    have e : 1/Real.pi*arccos (real x) = 1/2 - 1/Real.pi*arcsin (real x) := by
      unfold Real.arccos; field_simp
    rw [e]
    refine nearest_between (by decide) (by decide) ?_ ?_
    · rw [Atanpi.half_cuts.1]; norm_num at *; linarith
    · rw [Atanpi.half_cuts.2]; norm_num at *; linarith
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
      rw [e, AsIf.Acospi.of_one.2, r2, Real.arccos_neg_one, one_div_mul_cancel pi0.ne']
      exact nearest_exact (by decide) (by
        rw [show value F.n (0x3f800000#32 : W).toNat = 2^149 by decide +kernel]; push_cast; norm_num)
    · left
      have e : x = 0x3f800000#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      rw [e]
      exact ⟨r1, AsIf.Acospi.of_one.1⟩
  · exact .inr (ordinary_input (by omega) (by omega))

/-- The remaining inputs: outside [-1, 1], infinities included, the result is the default NaN. A NaN
gives a NaN. -/
theorem _root_.AsIfReal.acospif_special (x : W) :
    (0x3f800000 < x.toNat % 2^31 → x.toNat % 2^31 ≤ 0x7f800000 → as_if_acospif_cr x = 0x7fc00000#32) ∧
    (0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_acospif_cr x).toNat % 2^31) :=
  ⟨AsIf.Acospi.of_outside, fun h => by rw [AsIf.Acospi.of_nan h]; exact nan_add h⟩

end AsIfReal.Acospi
