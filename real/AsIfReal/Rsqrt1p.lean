import AsIfReal.Sqrt1pm1
import AsIfReal.Rsqrt
import AsIf.MathCore.Rsqrt1pListed
import AsIf.MathCore.Rsqrt1pPosClear
import AsIf.MathCore.Rsqrt1pNegClear
import AsIf.MathCore.Rsqrt1pTailClear

/-!
`1/sqrt(1+x)` on real numbers. The first part is the error of `asif_rsqrt_df_pos`, which
`lorentz_gammaf` uses too.
-/

namespace AsIfReal.Rsqrt1p
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg
open AsIfReal.Softsign AsIfReal.Hypot1

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {a : W} {r s y : DF}

/-- The parts of a pair against its value. -/
theorem ok_parts (o : Ok r) : |real r.hi| ≤ (1+1/2^23) * |dv r| ∧ (1-1/2^23) * |dv r| ≤ |real r.hi| ∧
    |real r.lo| ≤ 1/2^23 * |dv r| := by
  have s := o.small
  have t1 := abs_add_le (dv r) (-real r.lo)
  rw [abs_neg, show dv r + -real r.lo = real r.hi by unfold dv; ring] at t1
  have t2 := abs_add_le (real r.hi) (real r.lo)
  rw [show real r.hi + real r.lo = dv r from rfl] at t2
  have := abs_nonneg (real r.lo)
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [-abs_nonneg] at * <;> linarith

theorem hi_pos (o : Ok r) (h : 0 < dv r) : 0 < real r.hi := by
  have s := abs_le.mp o.small
  have d : dv r = real r.hi + real r.lo := rfl
  by_contra n
  rw [abs_of_nonpos (not_lt.mp n)] at s
  norm_num at s; linarith

/-- `asif_df_add` when the second pair is much smaller than the first. -/
theorem df_add_small (o : Ok r) (lo : 1/2^60 ≤ |real r.hi|) (hi : |real r.hi| ≤ 2^90)
    (s1 : finite s.hi) (s2 : finite s.lo) (sh : |real s.hi| ≤ 1/2^19*(1+1/2^16) * |real r.hi|)
    (sl : |real s.lo| ≤ 1/2^40*(1+1/2^16) * |real r.hi|) : Ok (asif_df_add r s) ∧
      |dv (asif_df_add r s) - (dv r + dv s)| ≤ 302/100/2^48 * |real r.hi| := by
  have rs := o.small
  obtain ⟨M, hM⟩ : ∃ M, M = |real r.hi| := ⟨_, rfl⟩
  rw [← hM] at lo hi sh sl rs ⊢
  obtain ⟨o1, e1⟩ := two_real o.hi s1 (by rw [← hM]; norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨o2, e2⟩ := two_real o.lo s2 (by norm_num [-abs_nonneg] at *; linarith)
  unfold asif_df_add
  dsimp only
  have p1 := ok_parts o1
  have p2 := ok_parts o2
  have q1 := o1.small
  have q2 := o2.small
  rw [e1] at p1
  rw [e2] at p2
  have t1 := abs_add_le (real r.hi) (real s.hi)
  have t2 := abs_add_le (real r.lo) (real s.lo)
  have t3 := abs_add_le (real r.hi + real s.hi) (-real s.hi)
  rw [abs_neg, add_neg_cancel_right] at t3
  rw [← hM] at t1 t3
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  have Sh1 : (1-1/2^18)*M ≤ |real S.hi| := by norm_num [-abs_nonneg] at *; linarith
  have Sh2 : |real S.hi| ≤ (1+1/2^18)*M := by norm_num [-abs_nonneg] at *; linarith
  have Sl : |real S.lo| ≤ 1/2^24*(1+1/2^18)*M := by norm_num [-abs_nonneg] at *; linarith
  have Th : |real T.hi| ≤ 1/2^24*(1+1/2^15)*M := by norm_num [-abs_nonneg] at *; linarith
  have Tl : |real T.lo| ≤ 1/2^47*M := by norm_num [-abs_nonneg] at *; linarith
  clear p1 p2 q1 q2 t1 t2 t3 sh sl rs
  have t4 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by norm_num [-abs_nonneg] at *; linarith)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = L at *
  have Lb : |real L| ≤ 2/2^24*(1+1/2^14)*M := by norm_num [-abs_nonneg] at *; linarith
  have t5 := abs_add_le (real S.hi) (real L)
  obtain ⟨o3, e3⟩ := fast_real o1.hi f1 (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  have p3 := ok_parts o3
  have q3 := o3.small
  rw [e3] at p3
  have t6 := abs_add_le (real S.hi + real L) (-real L)
  rw [abs_neg, add_neg_cancel_right] at t6
  generalize asif_df_fast2sum S.hi L = V at *
  have Vh1 : (1-1/2^17)*M ≤ |real V.hi| := by norm_num [-abs_nonneg] at *; linarith
  have Vh2 : |real V.hi| ≤ (1+1/2^17)*M := by norm_num [-abs_nonneg] at *; linarith
  have Vl : |real V.lo| ≤ 1/2^24*(1+1/2^17)*M := by norm_num [-abs_nonneg] at *; linarith
  clear p3 q3 t5 t6 t4 n1
  have t7 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real o3.lo o2.lo (by norm_num [-abs_nonneg] at *; linarith)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = N at *
  have Nb : |real N| ≤ 1/2^24*(1+1/2^14)*M := by norm_num [-abs_nonneg] at *; linarith
  have t8 := abs_add_le (real V.hi) (real N)
  obtain ⟨o4, e4⟩ := fast_real o3.hi f2 (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o4, ?_⟩
  have split : real V.hi + real N - (dv r + dv s) =
      (real L - (real S.lo + real T.hi)) + (real N - (real V.lo + real T.lo)) := by
    have a1 : dv S = real S.hi + real S.lo := rfl
    have a2 : dv T = real T.hi + real T.lo := rfl
    have a3 : dv V = real V.hi + real V.lo := rfl
    have a4 : dv r = real r.hi + real r.lo := rfl
    have a5 : dv s = real s.hi + real s.lo := rfl
    linarith
  rw [e4, split]
  refine (abs_add_le _ _).trans ?_
  norm_num [-abs_nonneg] at d1 d2 Lb Nb ⊢; linarith

/-- `asif_df_mul` without a lower bound, relative to a bound `D` for the second pair. -/
theorem df_mul_crude {D : ℝ} (o : Ok r) (lo : 1/2^40 ≤ |real r.hi|) (hi : |real r.hi| ≤ 2^60)
    (D0 : 1/2^40 ≤ D) (D1 : D ≤ 1) (s1 : finite s.hi) (s2 : finite s.lo) (sh : |real s.hi| ≤ D)
    (sl : |real s.lo| ≤ 1/2^20 * D) :
    finite (asif_df_mul r s).hi ∧ finite (asif_df_mul r s).lo ∧
    |real (asif_df_mul r s).hi| ≤ (1+1/2^18) * (|real r.hi| * D) ∧
    |real (asif_df_mul r s).lo| ≤ 1/2^21 * (|real r.hi| * D) ∧
    |dv (asif_df_mul r s) - dv r * dv s| ≤ 1/2^38 * (|real r.hi| * D) := by
  have rs := o.small
  have R0 := abs_nonneg (real r.hi)
  obtain ⟨K, hK⟩ : ∃ K, K = |real r.hi| * D := ⟨_, rfl⟩
  have K1 : 1/2^80 ≤ K := by
    rw [hK]
    calc (1:ℝ)/2^80 = 1/2^40*(1/2^40) := by norm_num
      _ ≤ _ := mul_le_mul lo D0 (by positivity) R0
  have K2 : K ≤ 2^60 := by
    rw [hK]
    calc |real r.hi| * D ≤ 2^60*1 := mul_le_mul hi D1 (by linarith) (by positivity)
      _ = _ := by norm_num
  have m1 : |real r.hi * real s.hi| ≤ K := by
    rw [hK, abs_mul]; exact mul_le_mul_of_nonneg_left sh R0
  have m2 : |real r.lo * real s.hi| ≤ 1/2^24*K := by
    rw [hK, abs_mul, ← mul_assoc]; exact mul_le_mul rs sh (abs_nonneg _) (by positivity)
  have m3 : |real r.hi * real s.lo| ≤ 1/2^20*K := by
    rw [hK, abs_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left sl R0
  have m4 : |real r.lo * real s.lo| ≤ 1/2^44*K := by
    rw [hK, abs_mul]
    refine (mul_le_mul rs sl (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  rw [← hK]
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real o.hi s1 (m1.trans (K2.trans (by norm_num)))
  unfold asif_df_mul
  dsimp only
  have n0 := abs_near p4
  have dr : dv r * dv s = real r.hi*real s.hi + real r.lo*real s.hi + real r.hi*real s.lo +
      real r.lo*real s.lo := by unfold dv; ring
  rw [dr]
  generalize asif_df_2prod r.hi s.hi = P at *
  have dP : dv P = real P.hi + real P.lo := rfl
  clear hK dr rs sh sl lo hi R0
  obtain ⟨f1, e1⟩ := fma_real o.lo s1 p2 (by
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  have t1 := abs_add_le (real r.lo * real s.hi) (real P.lo)
  have n1 := abs_near e1
  generalize fmaf r.lo s.hi P.lo = L1 at *
  obtain ⟨f2, e2⟩ := fma_real o.hi s2 f1 (by
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  have t2 := abs_add_le (real r.hi * real s.lo) (real L1)
  have n2 := abs_near e2
  generalize fmaf r.hi s.lo L1 = L2 at *
  generalize real r.hi*real s.hi = A at *
  generalize real r.lo*real s.hi = B at *
  generalize real r.hi*real s.lo = C at *
  generalize real r.lo*real s.lo = E at *
  have Ph : |real P.hi| ≤ (1+1/2^20)*K := by norm_num [-abs_nonneg] at *; linarith
  have Lb : |real L2| ≤ 1/2^19*K := by norm_num [-abs_nonneg] at *; linarith
  have err : |real P.hi + real L2 - (A + B + C + E)| ≤ 1/2^39*K := by
    rw [show real P.hi + real L2 - (A + B + C + E) = (dv P - A) + (real L1 - (B + real P.lo)) +
      (real L2 - (C + real L1)) + -E by rw [dP]; ring]
    have a1 := abs_add_le (dv P - A) (real L1 - (B + real P.lo))
    have a2 := abs_add_le (dv P - A + (real L1 - (B + real P.lo))) (real L2 - (C + real L1))
    have a3 := abs_add_le (dv P - A + (real L1 - (B + real P.lo)) + (real L2 - (C + real L1))) (-E)
    rw [abs_neg] at a3
    norm_num [-abs_nonneg] at *; linarith
  clear p3 p4 p5 e1 e2 n0 n1 n2 t1 t2 m1 m2 m3 m4 dP
  obtain ⟨f3, f4, e3, h3, l3⟩ := fast_crude p1 f2 (by norm_num [-abs_nonneg] at *; linarith)
  have t3 := abs_add_le (real P.hi) (real L2)
  generalize asif_df_fast2sum P.hi L2 = V at *
  refine ⟨f3, f4, ?_, ?_, ?_⟩
  · norm_num [-abs_nonneg] at *; linarith
  · norm_num [-abs_nonneg] at *; linarith
  · have a := abs_add_le (dv V - (real P.hi + real L2)) (real P.hi + real L2 - (A + B + C + E))
    rw [sub_add_sub_cancel] at a
    norm_num [-abs_nonneg] at *; linarith

/-- Halving is exact outside the subnormal range. -/
theorem half_any (ha : finite a) : finite (fmul 0x3f000000#32 a) ∧
    |real (fmul 0x3f000000#32 a) - real a/2| ≤ 1/2^148 := by
  by_cases h : 2^24 ≤ a.toNat % 2^31
  · obtain ⟨f, e⟩ := Sqrt1pm1.half_word h ha
    exact ⟨f, by rw [e, _root_.sub_self, abs_zero]; positivity⟩
  · have half : finite 0x3f000000#32 := by unfold finite; decide +kernel
    have hv : real 0x3f000000#32 = 1/2 := by
      unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; push_cast; norm_num
    have b := (abs_between (x := a) (Nat.zero_le _) (by omega : _ ≤ 2^24)).2
    rw [show value F.n (2^24) = 2^24 by decide +kernel] at b
    have b : |real a| ≤ 1/2^125 := b.trans (le_of_eq (by norm_num))
    have e : |1/2*real a| = 1/2*|real a| := by rw [abs_mul]; norm_num
    obtain ⟨f, d⟩ := mul_real half ha (by rw [hv, e]; norm_num [-abs_nonneg] at *; linarith)
    rw [hv, e] at d
    refine ⟨f, ?_⟩
    rw [show real a/2 = 1/2*real a by ring]
    norm_num [-abs_nonneg] at *; linarith

/-- The residual `1 - p` of a pair that is close to 1. -/
theorem residual_real {p : DF} (o : Ok p) (h : |dv p - 1| ≤ 1/2^19) :
    let d := asif_df_add_f ⟨fneg p.hi, fneg p.lo⟩ 0x3f800000#32
    finite d.hi ∧ finite d.lo ∧ |real d.hi| ≤ 1/2^18 ∧ |real d.lo| ≤ 1/2^40 ∧
      |dv d - (1 - dv p)| ≤ 303/100/2^48 := by
  obtain ⟨one, r1⟩ := real_one
  have ps := ok_parts o
  have dp : dv p = real p.hi + real p.lo := rfl
  have h' := abs_le.mp h
  have dpa : |dv p| = dv p := abs_of_pos (by norm_num at *; linarith)
  rw [dpa] at ps
  have q := o.small
  rw [abs_of_pos (hi_pos o (by norm_num at *; linarith))] at ps q
  have L := abs_le.mp q
  have f1 : finite (fneg p.hi) := finite_neg o.hi
  have f2 : finite (fneg p.lo) := finite_neg o.lo
  have v1 : real (fneg p.hi) = -real p.hi := real_neg _
  have v2 : real (fneg p.lo) = -real p.lo := real_neg _
  intro d
  change finite (asif_df_add_f _ _).hi ∧ finite (asif_df_add_f _ _).lo ∧
    |real (asif_df_add_f _ _).hi| ≤ _ ∧ |real (asif_df_add_f _ _).lo| ≤ _ ∧
    |dv (asif_df_add_f _ _) - _| ≤ _
  unfold asif_df_add_f
  dsimp only
  clear d
  generalize fneg p.hi = a at *
  generalize fneg p.lo = b at *
  have sz : |real a + 1| ≤ 17/16/2^19 := by
    rw [v1, abs_le]; constructor <;> norm_num at * <;> linarith
  have Ab : |real a| ≤ 2 := by rw [v1, abs_le]; constructor <;> norm_num at * <;> linarith
  have Bb : |real b| ≤ 1/2^24*(1+1/2^18) := by rw [v2, abs_neg]; norm_num at *; linarith
  obtain ⟨o1, e1⟩ := two_real f1 one (by rw [r1, abs_one]; norm_num at *; linarith)
  have p1 := ok_parts o1
  have q1 := o1.small
  rw [e1, r1] at p1
  rw [r1] at e1
  generalize asif_df_2sum a 0x3f800000#32 = S at *
  clear ps q L h h' dpa
  have t1 := abs_add_le (real S.lo) (real b)
  obtain ⟨f3, e3⟩ := add_real o1.lo f2 (by norm_num [-abs_nonneg] at *; linarith)
  have n3 := abs_near e3
  generalize fadd S.lo b = N at *
  have Nb : |real N| ≤ 1/2^24*(1+1/2^16) := by norm_num [-abs_nonneg] at *; linarith
  obtain ⟨f4, f5, e4, h4, l4⟩ := fast_crude o1.hi f3 (by norm_num [-abs_nonneg] at *; linarith)
  have t2 := abs_add_le (real S.hi) (real N)
  generalize asif_df_fast2sum S.hi N = V at *
  refine ⟨f4, f5, ?_, ?_, ?_⟩
  · norm_num [-abs_nonneg] at *; linarith
  · norm_num [-abs_nonneg] at *; linarith
  · have a1 := abs_add_le (dv V - (real S.hi + real N)) (real N - (real S.lo + real b))
    rw [show dv V - (real S.hi + real N) + (real N - (real S.lo + real b)) = dv V - (1 - dv p) by
      have : dv S = real S.hi + real S.lo := rfl
      linarith] at a1
    norm_num [-abs_nonneg] at *; linarith

/-- The first two products of a Newton step: `y*r*r` is `(1+a)^2` for `r = Y*(1+a)`. -/
theorem newton_square {Y a : ℝ} (oy : Ok y) (z0 : 0 < dv y) (o : Ok r) (Y0 : 0 < Y)
    (hY : Y^2 * dv y = 1) (Ylo : 1/2^29 ≤ Y) (Yhi : Y ≤ 2^16) (ra : dv r = Y*(1+a))
    (rl : (1-1/2^20)*Y ≤ real r.hi) (ru : real r.hi ≤ (1+1/2^20)*Y) (ab : |a| ≤ 1/2^21) :
    Ok (asif_df_mul y (asif_df_mul r r)) ∧
      |dv (asif_df_mul y (asif_df_mul r r)) - (1+a)^2| ≤ 1203/100/2^48 := by
  have Y2 : 0 < Y^2 := by positivity
  have ph : 0 < real r.hi := lt_of_lt_of_le (by positivity) rl
  have ab' := abs_le.mp ab
  have l := mul_le_mul rl rl (by positivity) ph.le
  have u := mul_le_mul ru ru ph.le (by positivity)
  rw [show (1-1/2^20)*Y*((1-1/2^20)*Y) = (1-1/2^20)^2*Y^2 by ring] at l
  rw [show (1+1/2^20)*Y*((1+1/2^20)*Y) = (1+1/2^20)^2*Y^2 by ring] at u
  have Y2lo : 1/2^58 ≤ Y^2 := by
    calc (1:ℝ)/2^58 = (1/2^29)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) Ylo 2
  have Y2hi : Y^2 ≤ 2^32 := by
    calc Y^2 ≤ (2^16)^2 := pow_le_pow_left₀ Y0.le Yhi 2
      _ = _ := by norm_num
  have M0 : 0 < real r.hi*real r.hi := mul_pos ph ph
  have small : |real r.lo| ≤ 1/2^24*(1+1/2^20) * |real r.hi| :=
    o.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  obtain ⟨o2, e2⟩ := df_mul_real o.hi o.lo o.hi o.lo small small
    (by rw [abs_of_pos M0]; norm_num at l Y2lo ⊢; linarith)
    (by rw [abs_of_pos M0]; norm_num at u Y2hi ⊢; linarith)
  rw [abs_of_pos M0, ra] at e2
  have e2' : |dv (asif_df_mul r r) - Y^2*(1+a)^2| ≤ 601/100/2^48*Y^2 := by
    rw [show Y^2*(1+a)^2 = Y*(1+a)*(Y*(1+a)) by ring]
    refine e2.trans ?_
    norm_num at u Y2lo ⊢; linarith
  clear e2 small M0 l u ph rl ru
  generalize asif_df_mul r r = P at *
  obtain ⟨g, hg⟩ : ∃ g, g = dv P/Y^2 := ⟨_, rfl⟩
  have Pg : dv P = Y^2*g := by rw [hg]; field_simp
  have Pv : |g - (1+a)^2| ≤ 601/100/2^48 := by
    rw [Pg, ← mul_sub, abs_mul, abs_of_pos Y2, mul_comm] at e2'
    exact le_of_mul_le_mul_right e2' Y2
  have w0 : |(1+a)^2 - 1| ≤ 1/2^19 := by
    rw [abs_le]; constructor <;> nlinarith [ab'.1, ab'.2]
  have w1 := abs_le.mp w0
  have g1 := abs_le.mp Pv
  have g2 : 1 - 1/2^18 ≤ g ∧ g ≤ 1 + 1/2^18 := by
    constructor <;> norm_num at w1 g1 ⊢ <;> linarith
  have g0 : 0 < g := lt_of_lt_of_le (by norm_num) g2.1
  have P0 : 0 < dv P := by rw [Pg]; exact mul_pos Y2 g0
  have zg : dv y*dv P = g := by rw [Pg, ← mul_assoc, mul_comm (dv y), hY, one_mul]
  have Php := hi_pos o2 P0
  have Pp := ok_parts o2
  have yp := ok_parts oy
  have yhp := hi_pos oy z0
  rw [abs_of_pos P0, abs_of_pos Php] at Pp
  rw [abs_of_pos z0, abs_of_pos yhp] at yp
  have l := mul_le_mul yp.2.1 Pp.2.1 (mul_nonneg (by norm_num) P0.le) yhp.le
  have u := mul_le_mul yp.1 Pp.1 Php.le (mul_nonneg (by norm_num) z0.le)
  rw [show (1-1/2^23)*dv y*((1-1/2^23)*dv P) = (1-1/2^23)*(1-1/2^23)*(dv y*dv P) by ring, zg] at l
  rw [show (1+1/2^23)*dv y*((1+1/2^23)*dv P) = (1+1/2^23)*(1+1/2^23)*(dv y*dv P) by ring, zg] at u
  have N0 : 0 < real y.hi*real P.hi := mul_pos yhp Php
  obtain ⟨o3, e3⟩ := df_mul_real oy.hi oy.lo o2.hi o2.lo
    (oy.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (o2.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (by rw [abs_of_pos N0]; norm_num at l g2 ⊢; linarith)
    (by rw [abs_of_pos N0]; norm_num at u g2 ⊢; linarith)
  rw [abs_of_pos N0, zg] at e3
  refine ⟨o3, ?_⟩
  generalize asif_df_mul y P = Q at *
  have t := abs_add_le (dv Q - g) (g - (1+a)^2)
  rw [sub_add_sub_cancel] at t
  norm_num at t u g2 e3 Pv ⊢; linarith

/-- Half of the residual `1 - q`, where `q` is close to `(1+a)^2`. -/
theorem newton_half {q : DF} {a : ℝ} (o : Ok q) (ab : |a| ≤ 1/2^21)
    (h : |dv q - (1+a)^2| ≤ 1203/100/2^48) :
    let d := asif_df_add_f ⟨fneg q.hi, fneg q.lo⟩ 0x3f800000#32
    let u := fmul 0x3f000000#32 d.hi
    let v := fmul 0x3f000000#32 d.lo
    finite u ∧ finite v ∧ |real u| ≤ 1/2^19*(1+1/2^18) ∧ |real v| ≤ 1/2^20*(1/2^19*(1+1/2^18)) ∧
      |real u + real v - (1 - (1+a)^2)/2| ≤ 754/100/2^48 := by
  have ab' := abs_le.mp ab
  obtain ⟨d1, d2, d3, d4, d5⟩ := residual_real o (by
    have t := abs_add_le (dv q - (1+a)^2) ((1+a)^2 - 1)
    rw [sub_add_sub_cancel] at t
    have : |(1+a)^2 - 1| ≤ 33/32/2^20 := by rw [abs_le]; constructor <;> nlinarith [ab'.1, ab'.2]
    norm_num at t h this ⊢; linarith)
  dsimp only
  generalize asif_df_add_f ⟨fneg q.hi, fneg q.lo⟩ 0x3f800000#32 = d at *
  obtain ⟨h1, k1⟩ := half_any d1
  obtain ⟨h2, k2⟩ := half_any d2
  have n1 := abs_near k1
  have n2 := abs_near k2
  rw [abs_div, abs_two] at n1 n2
  have dd : dv d = real d.hi + real d.lo := rfl
  generalize fmul 0x3f000000#32 d.hi = u at *
  generalize fmul 0x3f000000#32 d.lo = v at *
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · norm_num at n1 d3 ⊢; linarith
  · norm_num at n2 d4 ⊢; linarith
  · have a1 := abs_add_le (real u - real d.hi/2) (real v - real d.lo/2)
    have a2 := abs_add_le (real u - real d.hi/2 + (real v - real d.lo/2)) ((dv d - (1 - dv q))/2)
    have a3 := abs_add_le (real u - real d.hi/2 + (real v - real d.lo/2) + (dv d - (1 - dv q))/2)
      (-((dv q - (1+a)^2)/2))
    rw [show real u - real d.hi/2 + (real v - real d.lo/2) + (dv d - (1 - dv q))/2 +
      -((dv q - (1+a)^2)/2) = real u + real v - (1 - (1+a)^2)/2 by rw [dd]; ring, abs_neg,
      abs_div (dv q - (1+a)^2), abs_two] at a3
    rw [abs_div, abs_two] at a2
    norm_num at a1 a2 a3 k1 k2 d5 h ⊢; linarith

/-- One Newton step for `Y = 1/sqrt(dv y)`. -/
def newton (y r : DF) : DF :=
  let d := asif_df_add_f ⟨fneg (asif_df_mul y (asif_df_mul r r)).hi,
    fneg (asif_df_mul y (asif_df_mul r r)).lo⟩ 0x3f800000#32
  asif_df_add r (asif_df_mul r ⟨fmul 0x3f000000#32 d.hi, fmul 0x3f000000#32 d.lo⟩)

theorem inverse_range {Y z : ℝ} (z0 : 1/2^30 ≤ z) (z1 : z ≤ 2^58) (Y0 : 0 < Y) (h : Y^2*z = 1) :
    1/2^29 ≤ Y ∧ Y ≤ 2^16 := by
  have zp : 0 < z := lt_of_lt_of_le (by positivity) z0
  constructor
  · by_contra n
    have := pow_lt_pow_left₀ (not_le.mp n) Y0.le two_ne_zero
    have : Y^2*z < (1/2^29)^2*z := mul_lt_mul_of_pos_right this zp
    norm_num at this z1; linarith
  · by_contra n
    have := pow_lt_pow_left₀ (not_le.mp n) (by positivity) two_ne_zero
    have : (2^16)^2*z < Y^2*z := mul_lt_mul_of_pos_right this zp
    norm_num at this z0; linarith

/-- The exact step takes the relative error `a` to `-(3*a^2+a^3)/2`. -/
theorem newton_exact {Y a δ e f t : ℝ} (Y0 : 0 < Y) (ab : |a| ≤ δ) (δ1 : δ ≤ 1/2^21)
    (h1 : |t - (Y*(1+a) + e)| ≤ 303/100/2^48*Y) (h2 : |e - Y*(1+a)*f| ≤ 1/100/2^48*Y)
    (h3 : |f - (1 - (1+a)^2)/2| ≤ 754/100/2^48) : |t - Y| ≤ (1068/100/2^48 + 1/2^20*δ) * Y := by
  have ab' := abs_le.mp (ab.trans δ1)
  have rest : |(1+a)*(f - (1 - (1+a)^2)/2)| ≤ 755/100/2^48 := by
    rw [abs_mul]
    have : |1+a| ≤ 1+1/2^20 := by rw [abs_le]; constructor <;> norm_num at ab' ⊢ <;> linarith
    exact (mul_le_mul this h3 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have cube : |a*(a*(3+a)/2)| ≤ 1/2^20*δ := by
    rw [abs_mul, mul_comm (1/2^20)]
    refine mul_le_mul ab ?_ (abs_nonneg _) ((abs_nonneg _).trans ab)
    rw [abs_le]; constructor <;> nlinarith [ab'.1, ab'.2]
  have total : t - Y = (t - (Y*(1+a) + e)) + (e - Y*(1+a)*f) +
      Y*((1+a)*(f - (1 - (1+a)^2)/2) + -(a*(a*(3+a)/2))) := by ring
  rw [total]
  have b1 := abs_add_le (t - (Y*(1+a) + e)) (e - Y*(1+a)*f)
  have b3 : |Y*((1+a)*(f - (1 - (1+a)^2)/2) + -(a*(a*(3+a)/2)))| ≤ Y*(755/100/2^48 + 1/2^20*δ) := by
    rw [abs_mul, abs_of_pos Y0]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) Y0.le
    rw [abs_neg]; exact add_le_add rest cube
  refine (abs_add_le _ _).trans ?_
  have : (1068/100/2^48 + 1/2^20*δ)*Y = 303/100/2^48*Y + 1/100/2^48*Y +
      Y*(755/100/2^48 + 1/2^20*δ) + 9/100/2^48*Y := by ring
  rw [this]
  have : 0 < 9/100/2^48*Y := by positivity
  linarith

theorem newton_real {Y δ : ℝ} (oy : Ok y) (y0 : 1/2^30 ≤ dv y) (y1 : dv y ≤ 2^58) (o : Ok r)
    (Y0 : 0 < Y) (hY : Y^2 * dv y = 1) (δ1 : δ ≤ 1/2^21) (h : |dv r - Y| ≤ δ*Y) :
    Ok (newton y r) ∧ |dv (newton y r) - Y| ≤ (1068/100/2^48 + 1/2^20*δ) * Y := by
  have z0 : 0 < dv y := lt_of_lt_of_le (by positivity) y0
  obtain ⟨Ylo, Yhi⟩ := inverse_range y0 y1 Y0 hY
  obtain ⟨a, ha⟩ : ∃ a, a = dv r / Y - 1 := ⟨_, rfl⟩
  have ra : dv r = Y*(1+a) := by rw [ha]; field_simp; ring
  have ab : |a| ≤ δ := by
    rw [ra, show Y*(1+a) - Y = a*Y by ring, abs_mul, abs_of_pos Y0] at h
    exact le_of_mul_le_mul_right h Y0
  have ab2 := ab.trans δ1
  have ab' := abs_le.mp ab2
  have r1 : (1-1/2^21)*Y ≤ dv r ∧ dv r ≤ (1+1/2^21)*Y := by
    rw [ra, mul_comm Y]
    constructor <;> refine mul_le_mul_of_nonneg_right ?_ Y0.le <;> norm_num at ab' ⊢ <;> linarith
  have r0 : 0 < dv r := lt_of_lt_of_le (mul_pos (by norm_num) Y0) r1.1
  have ph := hi_pos o r0
  have rhi : |real r.hi| = real r.hi := abs_of_pos ph
  have rp := ok_parts o
  rw [abs_of_pos r0, rhi] at rp
  have rl : (1-1/2^20)*Y ≤ real r.hi := by norm_num at r1 rp ⊢; linarith
  have ru : real r.hi ≤ (1+1/2^20)*Y := by norm_num at r1 rp ⊢; linarith
  obtain ⟨o3, e3⟩ := newton_square oy z0 o Y0 hY Ylo Yhi ra rl ru ab2
  unfold newton
  dsimp only
  generalize asif_df_mul y (asif_df_mul r r) = Q at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := newton_half o3 ab2 e3
  generalize asif_df_add_f ⟨fneg Q.hi, fneg Q.lo⟩ 0x3f800000#32 = d at *
  generalize fmul 0x3f000000#32 d.hi = u at *
  generalize fmul 0x3f000000#32 d.lo = v at *
  obtain ⟨j1, j2, j3, j4, j5⟩ := df_mul_crude (r := r) (s := ⟨u, v⟩) (D := 1/2^19*(1+1/2^18)) o
    (by rw [rhi]; norm_num at rl Ylo ⊢; linarith) (by rw [rhi]; norm_num at ru Yhi ⊢; linarith)
    (by norm_num) (by norm_num) h1 h2 h3 h4
  rw [show dv (⟨u, v⟩ : DF) = real u + real v from rfl] at j5
  generalize asif_df_mul r ⟨u, v⟩ = t at *
  rw [rhi] at j3 j4 j5
  obtain ⟨o4, e4⟩ := df_add_small o (by rw [rhi]; norm_num at rl Ylo ⊢; linarith)
    (by rw [rhi]; norm_num at ru Yhi ⊢; linarith) j1 j2 (by rw [rhi]; norm_num at j3 ⊢; linarith)
    (by rw [rhi]; norm_num at j4 ⊢; linarith)
  refine ⟨o4, ?_⟩
  rw [rhi] at e4
  generalize asif_df_add r t = V at *
  rw [ra] at e4 j5
  exact newton_exact Y0 ab δ1 (e4.trans (by norm_num at ru ⊢; linarith))
    (j5.trans (by norm_num at ru ⊢; linarith)) h5

/-- `asif_rsqrt_df_pos` gives `1/sqrt y`. -/
theorem df_rsqrt_real {Y : ℝ} (oy : Ok y) (y0 : 1/2^30 ≤ dv y) (y1 : dv y ≤ 2^58)
    (Y0 : 0 < Y) (hY : Y^2 * dv y = 1) :
    Ok (asif_rsqrt_df_pos y) ∧ |dv (asif_rsqrt_df_pos y) - Y| ≤ 107/10/2^48 * Y := by
  have form : asif_rsqrt_df_pos y =
      newton y (newton y ⟨fdiv 0x3f800000#32 (sqrtf y.hi), 0#32⟩) := rfl
  rw [form]
  obtain ⟨one, r1⟩ := real_one
  have z0 : 0 < dv y := lt_of_lt_of_le (by positivity) y0
  have hp := hi_pos oy z0
  have yp := ok_parts oy
  rw [abs_of_pos z0, abs_of_pos hp] at yp
  obtain ⟨fs, S0, se⟩ := sqrt_real oy.hi hp
  generalize sqrtf y.hi = s at *
  obtain ⟨S, hS⟩ : ∃ S, S = real s := ⟨_, rfl⟩
  rw [← hS] at S0 se
  have se' := abs_le.mp se
  have S1 : 1/2^16 ≤ S := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) S0.le S0.le
    norm_num at *; linarith
  -- The first guess is within `2^-21`.
  obtain ⟨fr, e⟩ := div_real one fs (by rw [← hS]; exact S0.ne') (by
    rw [r1, ← hS, abs_one, abs_of_pos S0]; norm_num at *; linarith)
  rw [r1, ← hS, abs_of_pos S0] at e
  generalize fdiv 0x3f800000#32 s = q at *
  have P0 : 0 < Y*S := mul_pos Y0 S0
  have PS : |(Y*S)^2 - 1^2| ≤ 1/2^22*1 := by
    have k : (Y*S)^2 - 1^2 = Y^2*(S*S - dv y) := by rw [mul_sub, hY]; ring
    have Y2 : 0 < Y^2 := by positivity
    rw [k, abs_mul, abs_of_pos Y2, show (1:ℝ)/2^22*1 = Y^2*(1/2^22*dv y) by rw [mul_left_comm, hY]]
    refine mul_le_mul_of_nonneg_left ?_ Y2.le
    have dy : dv y = real y.hi + real y.lo := rfl
    have l := abs_le.mp oy.small
    rw [abs_of_pos hp] at l
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have PS := abs_le.mp (root_close P0.le one_pos PS)
  have qs : |S*real q - 1| ≤ 1/2^23 := by
    have t := abs_near e
    rw [abs_mul, abs_of_pos S0, abs_one] at t
    have a0 : 0 ≤ S * |real q| := by positivity
    have : S*(1/2^24*|real q| + 1/2^150) = 1/2^24*(S*|real q|) + S/2^150 := by ring
    rw [this] at e t
    have S2 : S ≤ 2^30 := by
      by_contra n
      have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) (by positivity) (by positivity)
      norm_num at *; linarith
    norm_num at *; linarith
  have start : |real q - Y| ≤ 1/2^21*Y := by
    have k : Y*S*|real q - Y| ≤ Y*S*(1/2^21*Y) := by
      have : |Y*S*(real q - Y)| ≤ 27/64/2^20*Y := by
        rw [show Y*S*(real q - Y) = Y*((S*real q - 1) - (Y*S - 1)) by ring, abs_mul, abs_of_pos Y0,
          mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ Y0.le
        have qs := abs_le.mp qs
        rw [abs_le]; constructor <;> norm_num at * <;> linarith
      rw [abs_mul, abs_of_pos P0] at this
      refine this.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ Y0.le
      norm_num at *; linarith
    exact le_of_mul_le_mul_left k P0
  have fz : finite 0#32 := by unfold finite; decide +kernel
  have rz : real 0#32 = 0 := by unfold real; rw [show val 0#32 = 0 by decide +kernel]; simp
  have oq : Ok ⟨q, 0#32⟩ := ⟨fr, fz, by dsimp only; rw [rz, abs_zero]; positivity⟩
  have dq : dv (⟨q, 0#32⟩ : DF) = real q := by unfold dv; dsimp only; rw [rz, add_zero]
  obtain ⟨o1, n1⟩ := newton_real oy y0 y1 oq Y0 hY (δ := 1/2^21) le_rfl
    (by rw [dq]; exact start)
  obtain ⟨o2, n2⟩ := newton_real oy y0 y1 o1 Y0 hY (by norm_num) n1
  exact ⟨o2, n2.trans (mul_le_mul_of_nonneg_right (by norm_num) Y0.le)⟩

/-! Rounding for inverse curves. -/

/-- `P` is close to `Y = 1/sqrt Z` when `P^2*Z` is close to 1. -/
theorem inverse_close {P Y Z E : ℝ} (P0 : 0 ≤ P) (Y0 : 0 < Y) (h : Y^2*Z = 1)
    (e : |P^2*Z - 1| ≤ E) : |P - Y| ≤ E * Y := by
  have a : (P/Y)^2 = P^2*Z := by
    rw [div_pow, div_eq_iff (by positivity), mul_assoc, mul_comm Z, h, mul_one]
  have c := root_close (P := P/Y) (Y := 1) (E := E) (div_nonneg P0 Y0.le) one_pos (by
    rw [a, one_pow, mul_one]; exact e)
  rw [show P - Y = (P/Y - 1)*Y by field_simp, abs_mul, abs_of_pos Y0]
  exact mul_le_mul_of_nonneg_right c Y0.le

/-- The sum of two words rounds like the number `y` that it approximates. -/
theorem sum_nearest {e : ℕ} {a b : W} {y η : ℝ} (fa : finite a) (fb : finite b) (y0 : 0 < y)
    (h : |real a + real b - y| ≤ η * y) (lt : η < (e:ℝ)/10/2^48) (he : e ≤ 1000)
    (far : ∀ i, (e:ℝ)/10/2^48 * y ≤ |y - cut i|) : Nearest y (fadd a b) := by
  have he : (e:ℝ) ≤ 1000 := by exact_mod_cast he
  have small : (e:ℝ)/10/2^48 * y ≤ 1/2*y := mul_le_mul_of_nonneg_right (by norm_num; linarith) y0.le
  have near : |real a + real b - y| < (e:ℝ)/10/2^48 * y :=
    lt_of_le_of_lt h (mul_lt_mul_of_pos_right lt y0)
  have ne : real a + real b ≠ 0 := by
    intro z
    rw [z, zero_sub, abs_neg, abs_of_pos y0] at near
    linarith
  rcases rounds_far (nearest_sum fa fb ne) near (by rw [abs_of_pos y0]; exact far)
    (by rw [abs_of_pos y0]; linarith) with r | r
  · exact r.2
  · linarith [r.1]

/-- A point of an inverse curve that is far enough from the two odd numbers around it. -/
theorem gap_far {q : Curve} {h m t : ℕ} {y : ℝ} (inv : q.inv = true) (hC : 0 < q.C)
    (h1 : h ≤ 190) (c : Curved q m y) (l1 : 2^24 ≤ y*(2^h/2^40))
    (l2 : y*(2^h/2^40) ≤ 2^25) (g : gapOk q h m t = true) (i : ℕ) : 1/2^54 * y ≤ |y - cut i| := by
  unfold Curved at c
  rw [ite_eq_left inv] at c
  unfold gapOk at g
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at g
  obtain ⟨⟨⟨h0, odd⟩, lo⟩, hi⟩ := g
  have C0 : (0:ℝ) < q.C := by exact_mod_cast hC
  have S0 : (0:ℝ) < q.S m := by
    by_contra n
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (not_lt.mp n)
    linarith
  have Sn : (((q.S m).toNat : ℕ) : ℝ) = q.S m := by
    have : 0 ≤ q.S m := by exact_mod_cast S0.le
    exact_mod_cast Int.toNat_of_nonneg this
  have U : (2:ℝ)^h/2^40 = 2^(h-40) := by
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
  have H : (0:ℝ) < 2^(h-40) := by positivity
  rw [U] at l1 l2
  have Q : ((q.C*4^(h-40) : ℕ) : ℝ) = (y*2^(h-40))^2 * q.S m := by
    push_cast
    rw [← c, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]; ring
  have lo : (2^51*((t:ℝ)*t*((q.S m).toNat : ℕ)) + ((q.C*4^(h-40) : ℕ) : ℝ)) ≤
    2^51*((q.C*4^(h-40) : ℕ) : ℝ) := by exact_mod_cast lo
  have hi : (2^51*((q.C*4^(h-40) : ℕ) : ℝ) + ((q.C*4^(h-40) : ℕ) : ℝ)) ≤
    2^51*(((t:ℝ)+2)*(t+2)*((q.S m).toNat : ℕ)) := by exact_mod_cast hi
  rw [Q, Sn] at lo hi
  generalize ((q.S m : ℤ) : ℝ) = S at *
  obtain ⟨z, hz⟩ : ∃ z, z = y*2^(h-40) := ⟨_, rfl⟩
  rw [← hz] at lo hi l1 l2
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) l1
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have lo : (t:ℝ)^2 ≤ (z*(1-1/2^52))^2 := by
    apply le_of_mul_le_mul_right _ S0
    have : (z*(1-1/2^52))^2*S = z^2*S - z^2*S/2^51 + z^2*S/2^104 := by ring
    rw [this]
    have : 0 ≤ z^2*S := by positivity
    generalize z^2*S = A at *
    rw [show (t:ℝ)*t*S = t^2*S by ring] at lo
    norm_num at lo ⊢; linarith
  have hi : (z*(1+1/2^53))^2 ≤ ((t:ℝ)+2)^2 := by
    apply le_of_mul_le_mul_right _ S0
    have : (z*(1+1/2^53))^2*S = z^2*S + z^2*S/2^52 + z^2*S/2^106 := by ring
    rw [this]
    have : 0 ≤ z^2*S := by positivity
    generalize z^2*S = A at *
    rw [show ((t:ℝ)+2)*(t+2)*S = (t+2)^2*S by ring] at hi
    norm_num at hi ⊢; linarith
  have lo := le_of_sq_le_sq lo (mul_pos z0 (by norm_num)).le
  have hi := le_of_sq_le_sq hi (by linarith)
  have all := far_unit (y := y) (δ := 1/2^29) (d := 190-h) H (by rw [← pow_add]; congr 1; omega)
    (by rw [← hz]; exact l1) (by rw [← hz]; exact l2) (by norm_num) (fun k ok => by
      rw [← hz]
      rcases (by omega : k ≤ t ∨ (t:ℤ)+2 ≤ k) with n | n
      · have n : (k:ℝ) ≤ t := by exact_mod_cast n
        refine le_trans ?_ (le_abs_self _)
        norm_num at lo l1 ⊢; linarith
      · have n : (t:ℝ)+2 ≤ k := by exact_mod_cast n
        refine le_trans ?_ (neg_le_abs _)
        norm_num at hi l1 ⊢; linarith) i
  apply le_of_mul_le_mul_right _ H
  refine le_trans ?_ all
  rw [mul_assoc, ← hz]
  norm_num at l2 ⊢; linarith

/-- Midpoints of normal numbers scale with powers of two. -/
theorem cut_scale {i : ℕ} (s : ℕ) (h : 2^23 ≤ i) : cut (i + s*2^23) = cut i * 2^s := by
  have v {c : ℕ} (h : 2^23 ≤ c) : value F.n (c + s*2^23) = value F.n c * 2^s := by
    rw [value_fields (by omega), value_fields h, show (c + s*2^23) % 2^23 = c % 2^23 by omega,
      show (c + s*2^23)/2^23 - 1 = (c/2^23 - 1) + s by omega, pow_add, mul_assoc]
  unfold cut mid
  rw [show i + s*2^23 + 1 = i + 1 + s*2^23 by omega, v h, v (by omega), ← Nat.add_mul]
  push_cast; ring

open AsIf.Rsqrt1p
open AsIfReal.Sqrt1pm1 (real_code fields finite_of)

variable {x : W}

/-- The product with `-1/2` is exact. -/
theorem neg_half (h : 2^24 ≤ x.toNat % 2^31) (fx : finite x) :
    finite (fmul (fneg 0x3f000000#32) x) ∧ real (fmul (fneg 0x3f000000#32) x) = -(real x/2) := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have half : finite (fneg 0x3f000000#32) := by unfold finite; decide +kernel
  have v := (val_code x).1
  have e : value F.n (x.toNat % 2^31) = 2*value F.n (x.toNat % 2^31 - 2^23) := by
    rw [value_fields (by omega), value_fields (c := x.toNat % 2^31 - 2^23) (by omega)]
    rw [show (x.toNat % 2^31 - 2^23) % 2^23 = x.toNat % 2^31 % 2^23 by omega,
      show x.toNat % 2^31 / 2^23 - 1 = ((x.toNat % 2^31 - 2^23)/2^23 - 1) + 1 by omega, Nat.pow_succ]
    ring
  rw [e] at v
  obtain ⟨y, hy, m⟩ : ∃ y : ℤ, val x = -(2*y) ∧ y.natAbs = value F.n (x.toNat % 2^31 - 2^23) :=
    ⟨-(val x/2), by omega, by omega⟩
  obtain ⟨f, r⟩ := mul_exact (y := y) half fx (by
    rw [hy, show val (fneg 0x3f000000#32) = -2^148 by decide +kernel]; ring)
    ⟨_, by rw [F_inf]; omega, m.symm⟩
  refine ⟨f, ?_⟩
  unfold real
  rw [show val (fmul (fneg 0x3f000000#32) x) = y from r, hy]
  push_cast; ring

/-! The arithmetic. `Y` is the exact result. -/

theorem main_real {Y : ℝ} (fx : finite x) (lo : -1 + 1/2^24 ≤ real x) (hi : real x ≤ 2^57)
    (Y0 : 0 < Y) (hY : Y^2 * (1 + real x) = 1) :
    Ok (main x) ∧ |dv (main x) - Y| ≤ 107/10/2^48 * Y := by
  obtain ⟨one, r1⟩ := real_one
  have ax : |real x| ≤ 2^57 := abs_le.mpr ⟨by norm_num at lo ⊢; linarith, hi⟩
  obtain ⟨o, e⟩ := two_real one fx (by rw [r1, abs_one]; norm_num at ax ⊢; linarith)
  rw [r1] at e
  exact df_rsqrt_real o (by rw [e]; norm_num at lo ⊢; linarith) (by rw [e]; norm_num at hi ⊢; linarith)
    Y0 (by rw [e]; exact hY)

/-- Four terms of the series. -/
theorem series {X Y : ℝ} (h : |X| ≤ 1/2^15) (Y0 : 0 < Y) (hY : Y^2 * (1+X) = 1) :
    |1 - X/2 + X^2*(3/8 - 5*X/16) - Y| ≤ 1/2^60 * Y := by
  have b := abs_le.mp h
  have X2 : X^2 ≤ 1/2^30 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg X) h 2).trans (by norm_num)
  have X4 : X^4 ≤ 1/2^60 := by
    rw [show X^4 = X^2*X^2 by ring]
    exact (mul_le_mul X2 X2 (sq_nonneg X) (by positivity)).trans (by norm_num)
  have p0 := sq_nonneg X
  have X40 : 0 ≤ X^4 := by positivity
  refine inverse_close ?_ Y0 hY ?_
  · have : 0 ≤ X^2*(3/8 - 5*X/16) := mul_nonneg p0 (by norm_num at b ⊢; linarith)
    norm_num at b ⊢; linarith
  · rw [show (1 - X/2 + X^2*(3/8 - 5*X/16))^2*(1+X) - 1 =
      X^4*(-35/64 + 7/32*X - 35/256*X^2 + 25/256*(X^2*X)) by ring, abs_mul, abs_of_nonneg X40]
    have c : |X^2*X| ≤ 1/2^45 := by
      rw [abs_mul, abs_of_nonneg p0]
      exact (mul_le_mul X2 h (abs_nonneg X) (by positivity)).trans (by norm_num)
    have c := abs_le.mp c
    have : |-35/64 + 7/32*X - 35/256*X^2 + 25/256*(X^2*X)| ≤ 1 := by
      rw [abs_le]; constructor <;> norm_num at b c X2 ⊢ <;> linarith
    exact (mul_le_mul X4 this (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem coef_real (fx : finite x) (hi : |real x| ≤ 1/2^15) :
    Ok (coef x) ∧ |dv (coef x) - (3/8 - 5*real x/16)| ≤ 1/2^40 := by
  have fc {w : W} (h : w.toNat % 2^31 < 0x7f800000) : finite w := by
    unfold finite; rwa [F_sign, F_inf]
  have k1 : real 0x3ec00000#32 = 3/8 := by
    unfold real; rw [show val 0x3ec00000#32 = 3*2^146 by decide +kernel]; push_cast; norm_num
  have k2 : real (fneg 0x3ea00000#32) = -5/16 := by
    rw [real_neg]; unfold real; rw [show val 0x3ea00000#32 = 5*2^145 by decide +kernel]
    push_cast; norm_num
  have A : |-5/16*real x| = 5/16*|real x| := by rw [abs_mul]; norm_num
  have f2 : finite (fneg 0x3ea00000#32) := finite_neg (fc (by decide))
  obtain ⟨g1, e1⟩ := mul_real f2 fx (by
    rw [k2, A]; norm_num at hi ⊢; linarith)
  unfold coef
  rw [k2, A] at e1
  have n1 := abs_near e1
  rw [A] at n1
  generalize fmul (fneg 0x3ea00000#32) x = a at *
  obtain ⟨o, e⟩ := two_real (a := 0x3ec00000#32) (b := a) (fc (by decide)) g1 (by
    rw [k1, show |(3:ℝ)/8| = 3/8 by norm_num]; norm_num at n1 hi ⊢; linarith)
  refine ⟨o, ?_⟩
  rw [e, k1, show 3/8 + real a - (3/8 - 5*real x/16) = real a - -5/16*real x by ring]
  norm_num at e1 hi ⊢; linarith

theorem tail_real (fx : finite x) (lo : 1/2^25 ≤ |real x|) (hi : |real x| ≤ 1/2^15) :
    Ok (tail x) ∧ |dv (tail x) - (real x)^2*(3/8 - 5*real x/16)| ≤ 1/2^69 ∧
      |real (tail x).hi| ≤ 1/2^31 := by
  obtain ⟨o4, ce⟩ := coef_real fx hi
  obtain ⟨X, hX⟩ : ∃ X, X = real x := ⟨_, rfl⟩
  have X0 := sq_nonneg X
  have X2 : |X*X| = X^2 := by rw [← sq, abs_of_nonneg X0]
  unfold tail
  rw [← hX] at lo hi ce ⊢
  generalize coef x = C at *
  have L2 : 1/2^50 ≤ X^2 := by
    rw [← sq_abs]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) lo 2)
  have H2 : X^2 ≤ 1/2^30 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg X) hi 2).trans (by norm_num)
  have hi' := abs_le.mp hi
  have ce' := abs_le.mp ce
  have C1 : 37/100 ≤ dv C ∧ dv C ≤ 38/100 := by
    constructor <;> norm_num at hi' ce' ⊢ <;> linarith
  have C0 : 0 < dv C := by linarith [C1.1]
  have Cp := ok_parts o4
  have Ch := hi_pos o4 C0
  rw [abs_of_pos C0, abs_of_pos Ch] at Cp
  have C2 : 36/100 ≤ real C.hi ∧ real C.hi ≤ 39/100 := by
    constructor <;> norm_num at Cp ⊢ <;> linarith
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real fx fx (by rw [← hX, X2]; norm_num at H2 ⊢; linarith)
  rw [← hX] at p3 p4 p5
  rw [X2] at p4 p5
  generalize asif_df_2prod x x = P at *
  have p4' := abs_le.mp p4
  have ph2 : 9/10*X^2 ≤ real P.hi := by norm_num at p4' L2 ⊢; linarith
  have ph1 : real P.hi ≤ 11/10*X^2 := by norm_num at p4' L2 ⊢; linarith
  have P0 : 0 < real P.hi := lt_of_lt_of_le (by norm_num at L2 ⊢; linarith) ph2
  have M0 : 0 < real P.hi * real C.hi := mul_pos P0 Ch
  have M1 : real P.hi * real C.hi ≤ 45/100 * X^2 := by
    calc real P.hi * real C.hi ≤ (11/10*X^2) * (39/100) := mul_le_mul ph1 C2.2 Ch.le (by positivity)
      _ ≤ _ := by linarith
  have M2 : 3/10 * X^2 ≤ real P.hi * real C.hi := by
    calc 3/10 * X^2 ≤ (9/10*X^2)*(36/100) := by linarith
      _ ≤ _ := mul_le_mul ph2 C2.1 (by norm_num) P0.le
  obtain ⟨o5, e5⟩ := df_mul_real p1 p2 o4.hi o4.lo
    (by rw [abs_of_pos P0]; norm_num at p5 ph2 L2 ⊢; linarith)
    (o4.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (by rw [abs_of_pos M0]; norm_num at M1 H2 ⊢; linarith)
    (by rw [abs_of_pos M0]; norm_num at M2 L2 ⊢; linarith)
  rw [abs_of_pos M0] at e5
  generalize asif_df_mul P C = Q at *
  have main : |dv Q - X^2*(3/8 - 5*X/16)| ≤ 1/2^69 := by
    have a1 : |(dv P - X*X)*dv C| ≤ 1/2^150*(38/100) := by
      rw [abs_mul, abs_of_pos C0]; exact mul_le_mul p3 C1.2 C0.le (by positivity)
    have a2 : |X^2*(dv C - (3/8 - 5*X/16))| ≤ 1/2^30*(1/2^40) := by
      rw [abs_mul, abs_of_nonneg X0]; exact mul_le_mul H2 ce (abs_nonneg _) (by positivity)
    have t1 := abs_add_le (dv Q - dv P*dv C) ((dv P - X*X)*dv C)
    have t2 := abs_add_le (dv Q - dv P*dv C + (dv P - X*X)*dv C) (X^2*(dv C - (3/8 - 5*X/16)))
    rw [show dv Q - dv P*dv C + (dv P - X*X)*dv C + X^2*(dv C - (3/8 - 5*X/16)) =
      dv Q - X^2*(3/8 - 5*X/16) by ring] at t2
    norm_num at t1 t2 a1 a2 e5 M1 H2 ⊢; linarith
  refine ⟨o5, main, ?_⟩
  have Qp := ok_parts o5
  have b : |X^2*(3/8 - 5*X/16)| ≤ 1/2^30*(2/5) := by
    rw [abs_mul, abs_of_nonneg X0]
    refine mul_le_mul H2 ?_ (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> norm_num at hi' ⊢ <;> linarith
  have t := abs_near main
  norm_num at Qp b t ⊢; linarith

theorem small_real {Y : ℝ} (fx : finite x) (c : 2^24 ≤ x.toNat % 2^31) (lo : 1/2^25 ≤ |real x|)
    (hi : |real x| ≤ 1/2^15) (Y0 : 0 < Y) (hY : Y^2 * (1 + real x) = 1) :
    ∃ a b, small x = fadd a b ∧ finite a ∧ finite b ∧
      |real a + real b - Y| ≤ 107/10/2^48 * Y := by
  obtain ⟨one, r1⟩ := real_one
  obtain ⟨oq, qe, qh⟩ := tail_real fx lo hi
  obtain ⟨fh, eh⟩ := neg_half c fx
  have ser := series hi Y0 hY
  have hi' := abs_le.mp hi
  have Y1 : 99/100 ≤ Y := by
    by_contra n
    have : Y^2 ≤ (99/100)^2 := pow_le_pow_left₀ Y0.le (not_le.mp n).le 2
    have : Y^2*(1+real x) ≤ (99/100)^2*(1+real x) :=
      mul_le_mul_of_nonneg_right this (by norm_num at hi' ⊢; linarith)
    norm_num at this hi'; linarith
  have Y2 : Y ≤ 101/100 := by
    by_contra n
    have : (101/100)^2 ≤ Y^2 := pow_le_pow_left₀ (by norm_num) (not_le.mp n).le 2
    have : (101/100)^2*(1+real x) ≤ Y^2*(1+real x) :=
      mul_le_mul_of_nonneg_right this (by norm_num at hi' ⊢; linarith)
    norm_num at this hi'; linarith
  unfold small
  rw [rto_eq]
  have lf : line x = asif_df_2sum 0x3f800000#32 (fmul (fneg 0x3f000000#32) x) := rfl
  have ah : |real (fmul (fneg 0x3f000000#32) x)| = 1/2*|real x| := by
    rw [eh, abs_neg, abs_div, abs_two]; ring
  obtain ⟨ol, el⟩ := two_real one fh (by rw [ah, r1, abs_one]; norm_num at hi ⊢; linarith)
  rw [← lf, r1, eh] at el
  rw [← lf] at ol
  generalize line x = L at *
  generalize tail x = q at *
  generalize real x = X at *
  have Lp := ok_parts ol
  have L1 : |dv L| ≤ 1 + 1/2^16 := by
    rw [el, abs_le]; constructor <;> norm_num at hi' ⊢ <;> linarith
  have Ls := ol.small
  have Ll : |real L.lo| ≤ 1/2^24*(1+1/2^14) := by norm_num at Ls Lp L1 ⊢; linarith
  have qs := oq.small
  obtain ⟨o1, e1⟩ := two_real ol.lo oq.hi (by norm_num at Ll qh ⊢; linarith)
  have s1 := o1.small
  have Sp := ok_parts o1
  have t1 := abs_add_le (real L.lo) (real q.hi)
  rw [← e1] at t1
  generalize asif_df_2sum L.lo q.hi = S at *
  have Sv : |dv S| ≤ 1/2^24*(1+1/2^6) := by norm_num at t1 Ll qh ⊢; linarith
  have Sh : |real S.hi| ≤ 1/2^24*(1+1/2^5) := by norm_num at Sp Sv ⊢; linarith
  have Sl : |real S.lo| ≤ 1/2^48*(1+1/2^5) := by norm_num at s1 Sh ⊢; linarith
  have ql : |real q.lo| ≤ 1/2^55 := by norm_num at qs qh ⊢; linarith
  have t2 := abs_add_le (real S.lo) (real q.lo)
  obtain ⟨g, eg⟩ := add_real o1.lo oq.lo (by norm_num at Sl ql t2 ⊢; linarith)
  have ng := abs_near eg
  generalize fadd S.lo q.lo = e at *
  have eb : |real e| ≤ 1/2^48*(1+1/2^4) := by norm_num at ng t2 Sl ql ⊢; linarith
  have t3 := abs_add_le (real S.hi) (real e)
  obtain ⟨o2, e2⟩ := two_real o1.hi g (by norm_num at Sh eb ⊢; linarith)
  have s2 := o2.small
  have Tp := ok_parts o2
  rw [← e2] at t3
  generalize asif_df_2sum S.hi e = t at *
  have Th : |real t.hi| ≤ 1/2^24*(1+1/2^4) := by norm_num at Tp t3 Sh eb ⊢; linarith
  have Tl : |real t.lo| ≤ 1/2^48*(1+1/2^4) := by norm_num at s2 Th ⊢; linarith
  obtain ⟨w, we, fw, wd⟩ := Sqrt1pm1.odd_step (x := L.hi) (e := t.lo) o2.hi
  refine ⟨L.hi, w, we, ol.hi, fw, ?_⟩
  have a1 := abs_add_le (real w - real t.hi) (-real t.lo)
  have a2 := abs_add_le (real w - real t.hi + -real t.lo) (real e - (real S.lo + real q.lo))
  have a3 := abs_add_le (real w - real t.hi + -real t.lo + (real e - (real S.lo + real q.lo)))
    (dv q - X^2*(3/8 - 5*X/16))
  have a4 := abs_add_le (real w - real t.hi + -real t.lo + (real e - (real S.lo + real q.lo)) +
    (dv q - X^2*(3/8 - 5*X/16))) (1 - X/2 + X^2*(3/8 - 5*X/16) - Y)
  have d1 : dv L = real L.hi + real L.lo := rfl
  have d2 : dv S = real S.hi + real S.lo := rfl
  have d3 : dv t = real t.hi + real t.lo := rfl
  have d4 : dv q = real q.hi + real q.lo := rfl
  rw [show real w - real t.hi + -real t.lo + (real e - (real S.lo + real q.lo)) +
    (dv q - X^2*(3/8 - 5*X/16)) + (1 - X/2 + X^2*(3/8 - 5*X/16) - Y) =
      real L.hi + real w - Y by linarith] at a4
  rw [abs_neg] at a1
  norm_num at a1 a2 a3 a4 wd Th Tl eg eb qe ser Y1 Y2 ⊢; linarith

/-- The arithmetic returns the sum of two words that is close to the result. -/
theorem rest_real {Y : ℝ} (fx : finite x) (c : 0x33000000 ≤ x.toNat % 2^31)
    (lo : -1 + 1/2^24 ≤ real x) (hi : real x ≤ 2^57) (Y0 : 0 < Y) (hY : Y^2 * (1 + real x) = 1) :
    ∃ a b, rest x = fadd a b ∧ finite a ∧ finite b ∧ |real a + real b - Y| ≤ 107/10/2^48 * Y := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  unfold rest
  by_cases s : x.toNat % 2^31 < 0x38000000
  · have b := abs_between (x := x) c s.le
    rw [show value F.n 0x38000000 = 2^134 by decide +kernel,
      show value F.n 0x33000000 = 2^124 by decide +kernel] at b
    rw [mag_ult_t (by simpa using s), cond_t]
    exact small_real fx (by omega) (le_trans (le_of_eq (by norm_num)) b.1)
      (b.2.trans (le_of_eq (by norm_num))) Y0 hY
  · rw [mag_ult_f (by simp; omega), cond_f]
    obtain ⟨o, h⟩ := main_real fx lo hi Y0 hY
    exact ⟨_, _, rfl, o.hi, o.lo, h⟩

/-! The sweeps. -/

/-- The exact result. -/
theorem exact_result (h : -1 < real x) :
    0 < 1/√(1+real x) ∧ (1/√(1+real x))^2 * (1+real x) = 1 := by
  have p : 0 < 1 + real x := by linarith
  have s := Real.sqrt_pos.mpr p
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt p.le]; field_simp

theorem curved_pos {Y : ℝ} (h : 2^23 ≤ x.toNat % 2^31) (s : x.toNat < 2^31)
    (hY : Y^2 * (1 + real x) = 1) :
    Curved (curvePos (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23) Y := by
  have m := fields h
  rw [← (real_code x).1 s] at m
  generalize x.toNat % 2^31 / 2^23 = b at *
  generalize 2^23 + x.toNat % 2^23 = n at *
  unfold Curved curvePos Curve.S
  simp only [ite_true]
  push_cast at m ⊢
  linear_combination (2:ℝ)^(150-b) * hY - Y^2 * m

theorem curved_neg {Y : ℝ} (h : 2^23 ≤ x.toNat % 2^31) (s : 2^31 ≤ x.toNat)
    (hi : x.toNat % 2^31 < 0x3f800000) (hY : Y^2 * (1 + real x) = 1) :
    Curved (curveNeg (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23) Y := by
  have m := fields h
  have r := (real_code x).2 s
  rw [show |real x| = -real x by linarith, show x.toNat % 2^31 / 2^23 - 150 = 0 by omega] at m
  generalize x.toNat % 2^31 / 2^23 = b at *
  generalize 2^23 + x.toNat % 2^23 = n at *
  unfold Curved curveNeg Curve.S
  simp only [ite_true]
  push_cast at m ⊢
  linear_combination (2:ℝ)^(150-b) * hY + Y^2 * m

theorem positive_input (lo : 0x33000000 ≤ x.toNat) (hi : x.toNat < 0x5c000000) :
    Nearest (1/√(1+real x)) (as_if_rsqrt1pf_cr x) := by
  have fx := finite_of (x := x) (by omega)
  have ra := (real_code x).1 (by omega)
  have x0 : 0 ≤ real x := by rw [ra]; exact abs_nonneg _
  obtain ⟨Y0, hY⟩ := exact_result (x := x) (by linarith)
  generalize 1/√(1+real x) = Y at *
  have cur := curved_pos (x := x) (by omega) (by omega) hY
  by_cases h : x ∈ hardWords ∨
      ∃ u ∈ runsPos, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip
  · obtain ⟨s, p⟩ := point_pos lo hi h
    rw [show (as_if_rsqrt1pf_cr x).toNat % 2^31 = (as_if_rsqrt1pf_cr x).toNat by omega] at p
    exact nearest_point (Nat.pow_pos (by norm_num)) Y0 cur p
  push Not at h
  obtain ⟨u, hu, e, m0, m1⟩ := covered_run runsPos_cover (b := x.toNat % 2^31 / 2^23)
    (m := 2^23 + x.toNat % 2^23) (by omega) (by omega) (by omega) (by omega)
  rw [← e] at cur
  have far := curve_far (List.all_eq_true.mp runsPos_ok u hu) (by norm_num) (pos_run hu) m0 m1
    (h.2 u hu e) Y0 cur
  rw [ordinary (by omega) (.inl hi) h.1]
  have up := (abs_between (x := x) (j := 0x5c000000) (Nat.zero_le _) (by omega)).2
  rw [show value F.n 0x5c000000 = 2^206 by decide +kernel, ← ra] at up
  obtain ⟨a, b, r, fa, fb, near⟩ := rest_real fx (by omega) (by norm_num; linarith)
    (up.trans (le_of_eq (by norm_num))) Y0 hY
  rw [r]
  exact sum_nearest fa fb Y0 near (by norm_num) (by norm_num) far

theorem negative_input (s : 2^31 ≤ x.toNat) (lo : 0x33000000 ≤ x.toNat % 2^31)
    (hi : x.toNat % 2^31 < 0x3f800000) : Nearest (1/√(1+real x)) (as_if_rsqrt1pf_cr x) := by
  have fx := finite_of (x := x) (by omega)
  have ra := (real_code x).2 s
  have size := (abs_between (x := x) (j := 0x3f7fffff) lo (by omega)).2
  rw [show value F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel, Nat.cast_sub (by norm_num)] at size
  have up : |real x| ≤ 1 - 1/2^24 := size.trans (le_of_eq (by norm_num))
  have a0 := abs_nonneg (real x)
  have x1 : -1 + 1/2^24 ≤ real x := by rw [ra]; linarith
  obtain ⟨Y0, hY⟩ := exact_result (x := x) (by norm_num at x1 ⊢; linarith)
  generalize 1/√(1+real x) = Y at *
  have cur := curved_neg (x := x) (by omega) s hi hY
  by_cases h : x ∈ hardWords ∨
      ∃ u ∈ runsNeg, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip
  · obtain ⟨t, p⟩ := point_neg s lo hi h
    rw [show (as_if_rsqrt1pf_cr x).toNat % 2^31 = (as_if_rsqrt1pf_cr x).toNat by omega] at p
    exact nearest_point (Nat.pow_pos (by norm_num)) Y0 cur p
  push Not at h
  obtain ⟨u, hu, e, m0, m1⟩ := covered_run runsNeg_cover (b := x.toNat % 2^31 / 2^23)
    (m := 2^23 + x.toNat % 2^23) (by omega) (by omega) (by omega) (by omega)
  rw [← e] at cur
  have far := curve_far (List.all_eq_true.mp runsNeg_ok u hu) (by norm_num) (neg_run hu) m0 m1
    (h.2 u hu e) Y0 cur
  rw [ordinary lo (.inr hi) h.1]
  obtain ⟨a, b, r, fa, fb, near⟩ := rest_real fx lo x1 (by rw [ra]; norm_num; linarith) Y0 hY
  rw [r]
  exact sum_nearest fa fb Y0 near (by norm_num) (by norm_num) far

/-! Inputs from `2^57` on. -/

/-- The last two binades stay away from every midpoint. -/
theorem tail_far {b m : ℕ} {Y : ℝ} (hb : b = 184 ∨ b = 185) (m0 : 2^23 ≤ m) (m1 : m < 2^24)
    (Y0 : 0 < Y) (c : Curved (curvePos b) m Y) (i : ℕ) : 1/2^54 * Y ≤ |Y - cut i| := by
  obtain ⟨u, hu, e, a0, a1⟩ := covered_run runsTail_cover (b := b) (m := m) (by omega) (by omega)
    m0 m1
  rw [← e] at c
  have ok := List.all_eq_true.mp runsTail_ok u hu
  by_cases s : m ∈ u.skip
  · have g := List.all_eq_true.mp (List.all_eq_true.mp gaps_ok u hu) m s
    obtain ⟨g, _, hg⟩ := List.any_eq_true.mp g
    rw [Bool.and_eq_true] at hg
    obtain ⟨hh, _, hC, _, _, neg⟩ := ok_facts ok
    obtain ⟨l1, l2⟩ := curve_binade hC Y0 (fun n => (neg n).2) c (inside_all ok a0 a1)
    exact gap_far rfl hC (by omega) c l1 l2 hg.2 i
  · have far := curve_far ok (by norm_num) (tail_run hu) a0 a1 s Y0 c i
    refine le_trans (mul_le_mul_of_nonneg_right ?_ Y0.le) far
    norm_num

theorem huge_input (lo : 0x5c000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Nearest (1/√(1+real x)) (as_if_rsqrt1pf_cr x) := by
  have fx := finite_of (x := x) (by omega)
  have ra := (real_code x).1 (by omega)
  have size := abs_between (x := x) (j := 0x7f800000) (i := 0x5c000000) (by omega) (by omega)
  rw [show value F.n 0x5c000000 = 2^206 by decide +kernel,
    show value F.n 0x7f800000 = 2^277 by decide +kernel, ← ra] at size
  have x0 : 2^57 ≤ real x := le_trans (le_of_eq (by norm_num)) size.1
  have x1 : real x ≤ 2^128 := size.2.trans (le_of_eq (by norm_num))
  have xp : 0 < real x := lt_of_lt_of_le (by positivity) x0
  rw [of_huge lo hi]
  have near := rsqrtf_correct fx xp
  have R0 : 0 < 1/√(real x) := by have := Real.sqrt_pos.mpr xp; positivity
  have hR : (1/√(real x))^2 * real x = 1 := by
    rw [div_pow, Real.sq_sqrt xp.le]; field_simp
  obtain ⟨Y0, hY⟩ := exact_result (x := x) (by linarith)
  generalize 1/√(1+real x) = Y at *
  generalize 1/√(real x) = R at *
  have m := fields (x := x) (by omega)
  rw [← ra] at m
  obtain ⟨b, hb⟩ : ∃ b, b = x.toNat % 2^31 / 2^23 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2^23 + x.toNat % 2^23 := ⟨_, rfl⟩
  rw [← hb, ← hn, show 150 - b = 0 by omega, pow_zero, Nat.cast_one, mul_one] at m
  -- `x` is `4^s` times a number in the last two binades.
  obtain ⟨s, hs⟩ : ∃ s, s = (b-184)/2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 2^(b-2*s-150)*n := ⟨_, rfl⟩
  have T0 : (0:ℝ) < 2^s := by positivity
  have T1 : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have xZ : real x = (2^s)^2 * Z := by
    rw [m, hZ, ← mul_assoc, ← pow_mul, ← pow_add]
    push_cast
    rw [show b - 150 = s*2 + (b-2*s-150) by omega]
  have Zlo : 2^57 ≤ Z := by
    have n0 : (2:ℝ)^23 ≤ n := by exact_mod_cast (by omega : 2^23 ≤ n)
    have : (2:ℝ)^34 ≤ 2^(b-2*s-150) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hZ]
    calc (2:ℝ)^57 = 2^34*2^23 := by norm_num
      _ ≤ _ := mul_le_mul this n0 (by positivity) (by positivity)
  have Zp : 0 < Z := lt_of_lt_of_le (by positivity) Zlo
  have V0 : 0 < 1/√(1+Z) := by have := Real.sqrt_pos.mpr (by linarith : 0 < 1+Z); positivity
  have hV : (1/√(1+Z))^2 * (1+Z) = 1 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp
  generalize 1/√(1+Z) = V at *
  have cur : Curved (curvePos (b-2*s)) n V := by
    unfold Curved curvePos Curve.S
    simp only [ite_true]
    rw [show 150 - (b-2*s) = 0 by omega]
    push_cast
    rw [hZ] at hV
    linear_combination hV
  have far := tail_far (b := b-2*s) (m := n) (by omega) (by omega) (by omega) V0 cur
  -- Both roots are close to the scaled number.
  have tiny {P : ℝ} (P0 : 0 < P) (h0 : 0 ≤ 1 - P^2*Z) (h : 1 - P^2*Z ≤ P^2) : |P - V| ≤ 1/2^57 * V := by
    have P2 : P^2 ≤ 1/2^57 := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left Zlo (sq_nonneg P)).trans (by linarith)
    refine inverse_close P0.le V0 hV ?_
    rw [abs_le]; constructor <;> linarith
  have y1 := tiny (P := 2^s*Y) (by positivity) (by
      rw [show 1 - (2^s*Y)^2*Z = Y^2 by rw [mul_pow, ← hY, xZ]; ring]; positivity) (by
      rw [show 1 - (2^s*Y)^2*Z = Y^2 by rw [mul_pow, ← hY, xZ]; ring, mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg Y) (one_le_pow₀ T1))
  have r1 := tiny (P := 2^s*R) (by positivity) (by
      rw [show 1 - (2^s*R)^2*Z = 0 by rw [mul_pow, ← hR, xZ]; ring]) (by
      rw [show 1 - (2^s*R)^2*Z = 0 by rw [mul_pow, ← hR, xZ]; ring]; positivity)
  have close : |R - Y| < 1/2^55*V/2^s := by
    rw [lt_div_iff₀ T0, ← abs_of_pos T0, ← abs_mul]
    have t := abs_sub_le (2^s*R) V (2^s*Y)
    rw [abs_sub_comm V, show 2^s*R - 2^s*Y = (R-Y)*2^s by ring] at t
    norm_num at t y1 r1 V0 ⊢; linarith
  have normal {i : ℕ} (h : 2^23 ≤ i) : 1/2^55*V/2^s ≤ |Y - cut i| := by
    rw [div_le_iff₀ T0, ← abs_of_pos T0, ← abs_mul, sub_mul, ← cut_scale s h]
    have f := far (i + s*2^23)
    have t := abs_sub_le V (2^s*Y) (cut (i + s*2^23))
    rw [abs_sub_comm V (2^s*Y), mul_comm (2^s) Y] at t
    rw [mul_comm (2^s) Y] at y1
    norm_num at f t y1 V0 ⊢; linarith
  refine nearest_far near close fun i => ?_
  by_cases h : 2^23 ≤ i
  · exact normal h
  -- The subnormal midpoints are smaller than the result.
  have c1 : cut (2^23) ≤ 1/2^100 := by
    unfold cut mid
    rw [show value F.n (2^23) + value F.n (2^23+1) = 2^24+1 by decide +kernel]; push_cast; norm_num
  have c2 : cut i ≤ cut (2^23) := by
    unfold cut
    have : (mid i : ℝ) ≤ mid (2^23) := by exact_mod_cast mid_mono (by omega)
    gcongr
  have big : 1/2^65 ≤ Y := by
    by_contra n
    have := pow_lt_pow_left₀ (not_le.mp n) Y0.le two_ne_zero
    have : Y^2*(1+real x) < (1/2^65)^2*(1+real x) := mul_lt_mul_of_pos_right this (by linarith)
    norm_num at this x1; linarith
  have f := normal le_rfl
  rw [abs_of_pos (by norm_num at c1 big ⊢; linarith)] at f
  exact f.trans ((by linarith : Y - cut (2^23) ≤ Y - cut i).trans (le_abs_self _))

/-- **`as_if_rsqrt1pf_cr` is correctly rounded.** For every finite input `x > -1`, zeros and
subnormal numbers included, the result is the binary32 number nearest to the real number
`1/sqrt(1+x)`, ties to even. -/
theorem _root_.AsIfReal.rsqrt1pf_correct (fx : finite x) (dom : -1 < real x) :
    Nearest (1/√(1+real x)) (as_if_rsqrt1pf_cr x) := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have lx := x.isLt
  have a := abs_code x
  by_cases c : x.toNat % 2^31 < 0x33000000
  · -- The result is 1.
    obtain ⟨one, r1⟩ := real_one
    have v := value_strict c
    rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at v
    have v : (value F.n (x.toNat % 2^31) : ℝ) < 2^124 := by exact_mod_cast v
    have t : |real x| < 1/2^25 := by
      rw [a, div_lt_iff₀ (by positivity)]; exact lt_of_lt_of_eq v (by norm_num)
    have t := abs_lt.mp t
    obtain ⟨Y0, hY⟩ := exact_result dom
    rw [of_tiny c]
    generalize 1/√(1+real x) = Y at *
    have up : Y < 1 + 1/2^25 := by
      by_contra n
      have : (1+1/2^25)^2 ≤ Y^2 := pow_le_pow_left₀ (by norm_num) (not_lt.mp n) 2
      have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ 1+real x)
      norm_num at this t; linarith
    have low : 1 - 1/2^25 < Y := by
      by_contra n
      have : Y^2 ≤ (1-1/2^25)^2 := pow_le_pow_left₀ Y0.le (not_lt.mp n) 2
      have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ 1+real x)
      norm_num at this t; linarith
    rcases rounds_close (y := Y) one (by
      rw [r1, abs_one, abs_lt]; constructor <;> linarith) with r | r
    · exact r.2
    · linarith [r.1]
  by_cases s : 2^31 ≤ x.toNat
  · refine negative_input s (by omega) ?_
    by_contra n
    have v := value_le.mpr (show 0x3f800000 ≤ x.toNat % 2^31 by omega)
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at v
    have v : (2:ℝ)^149 ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast v
    have : 1 ≤ |real x| := by rw [a, le_div_iff₀ (by positivity), one_mul]; exact v
    linarith [(real_code x).2 s]
  by_cases h : x.toNat < 0x5c000000
  · exact positive_input (by omega) h
  · exact huge_input (by omega) (by omega)

/-- The remaining inputs: `-1` gives `+inf`, `+inf` gives `+0`, everything below `-1` the default
NaN, and a NaN gives a NaN. -/
theorem _root_.AsIfReal.rsqrt1pf_special : as_if_rsqrt1pf_cr 0x7f800000#32 = 0#32 ∧
    as_if_rsqrt1pf_cr 0xff800000#32 = 0x7fc00000#32 ∧
    (∀ x : W, finite x → real x = -1 → as_if_rsqrt1pf_cr x = 0x7f800000#32) ∧
    (∀ x : W, finite x → real x < -1 → as_if_rsqrt1pf_cr x = 0x7fc00000#32) ∧
    ∀ x : W, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_rsqrt1pf_cr x).toNat % 2^31 := by
  refine ⟨of_special.2, of_below (by decide) (by decide), fun x fx h => ?_, fun x fx h => ?_,
    fun x h => by rw [of_nan h]; exact nan_add h⟩
  · have s : 2^31 ≤ x.toNat := (Softsign.real_sign x).2 (by linarith)
    have a := abs_code x
    rw [h, abs_neg, abs_one, eq_div_iff (by positivity), one_mul] at a
    have v : value F.n (x.toNat % 2^31) = value F.n 0x3f800000 := by
      rw [show value F.n 0x3f800000 = 2^149 by decide +kernel]; exact_mod_cast a.symm
    have c : x.toNat % 2^31 = 0x3f800000 :=
      Nat.le_antisymm (value_le.mp v.le) (value_le.mp v.ge)
    have lx := x.isLt
    rw [show x = 0xbf800000#32 from BitVec.eq_of_toNat_eq (by
      rw [show (0xbf800000#32).toNat = 2^31 + 0x3f800000 from rfl]; omega)]
    exact of_special.1
  · have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
    have a := abs_code x
    have s : 2^31 ≤ x.toNat := (Softsign.real_sign x).2 (by linarith)
    refine of_below ?_ fin.le
    by_contra n
    have v := value_le.mpr (show x.toNat % 2^31 ≤ 0x3f800000 by omega)
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at v
    have v : (value F.n (x.toNat % 2^31) : ℝ) ≤ 2^149 := by exact_mod_cast v
    have : |real x| ≤ 1 := by rw [a, div_le_iff₀ (by positivity), one_mul]; exact v
    linarith [(real_code x).2 s]

end AsIfReal.Rsqrt1p
