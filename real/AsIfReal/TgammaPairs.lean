import AsIfReal.TgammaPoly
import AsIfReal.Sigmoid1
import AsIf.MathCore.Coshm1Low

/-!
The pair operations of `tgammaf` outside the polynomial: quotients by small and by large pairs, differences that are exact.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT.Lane Softsign AsIfReal.Erf
open AsIfReal.Softplus (Rel)

set_option maxRecDepth 10000

/-! ### Division -/

section Division
open AsIf.EFT AsIf.Alg AsIfReal.Rsqrt1p AsIfReal.Sigmoid1

variable {r d : DF}

theorem quotient_full {a b : W} (ha : finite a) (hb : finite b) (lo : 1/2^30 ≤ |real b|) (hi : |real b| ≤ 2^70)
    (h : |real a| ≤ 2^60) : finite (fdiv a b) ∧
      |real b * real (fdiv a b) - real a| ≤ 1/2^24 * |real b * real (fdiv a b)| + 1/2^80 := by
  obtain ⟨f, e⟩ := div_real ha hb (by intro z; rw [z, abs_zero] at lo; norm_num at lo) (by
    norm_num [-abs_nonneg] at *; linarith)
  refine ⟨f, e.trans ?_⟩
  rw [mul_add, abs_mul, ← mul_assoc, mul_comm |real b| (1/2^24), mul_assoc]
  norm_num [-abs_nonneg] at *; linarith

set_option maxHeartbeats 2000000 in
/-- `asif_df_div` for a wider range of divisors than `Sigmoid1.div_any`, with the same proof. -/
theorem div_full (hr : Ok r) (hd : Ok d) (dl : 1/2^30 ≤ |real d.hi|) (dh : |real d.hi| ≤ 2^70)
    (xl : 1/2 ≤ |real r.hi|) (xh : |real r.hi| ≤ 2^50) :
    Ok (asif_df_div r d) ∧ (∃ x, Alg.Pair x (asif_df_div r d)) ∧
      |dv d * dv (asif_df_div r d) - dv r| ≤ (7/2^48 + 1/2^53) * |real r.hi| := by
  have ds := hd.small
  have rs := hr.small
  have Bp : 0 < |real d.hi| := lt_of_lt_of_le (by positivity) dl
  unfold asif_df_div
  dsimp only
  obtain ⟨A, hA⟩ : ∃ A, |real r.hi| = A := ⟨_, rfl⟩
  -- The first quotient.
  obtain ⟨f1, e1⟩ := quotient_full hr.hi hd.hi dl dh (by crunch)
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
  have own : Alg.Pair (val (asif_df_mul_f d q1).hi + val (asif_df_mul_f d q1).lo) (asif_df_mul_f d q1) := by
    rw [sum1]; exact pair
  generalize asif_df_mul_f d q1 = p1 at *
  obtain ⟨o1, o1', v1, R1l⟩ := sub_near hr own hA (by linarith) c1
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
  obtain ⟨f2, e2⟩ := quotient_full o1 hd.hi dl dh (by crunch)
  have n2 := abs_near e2
  generalize fdiv R1.hi d.hi = q2 at *
  obtain ⟨k1, k2, h2, l2, g2⟩ := mulf_crude hd f2 (by crunch)
  generalize asif_df_mul_f d q2 = p2 at *
  obtain ⟨j1, j2, g3, l3⟩ := add_crude (r := R1) (s := ⟨fneg p2.hi, fneg p2.lo⟩) (M := 1/2^21 * A)
    o1 o1' (finite_neg k1) (finite_neg k2) (by crunch) (by crunch)
    (by dsimp only; rw [Softsign.real_neg, abs_neg]; crunch)
    (by dsimp only; rw [Softsign.real_neg, abs_neg]; crunch) (by crunch)
  rw [show dv (⟨fneg p2.hi, fneg p2.lo⟩ : DF) = -dv p2 by
    unfold dv; dsimp only; rw [Softsign.real_neg, Softsign.real_neg]; ring] at g3 l3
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
  obtain ⟨f3, e3⟩ := quotient_full j1 hd.hi dl dh (by crunch)
  have n3 := abs_near e3
  generalize fdiv R2.hi d.hi = q3 at *
  have b3 := mul_small (z := real q3) ds
  have scale {y z c : ℝ} (h : |real d.hi * y| ≤ c * |real d.hi * z|) : |y| ≤ c * |z| := by
    rw [abs_mul, abs_mul, mul_left_comm] at h
    exact le_of_mul_le_mul_left h Bp
  have plain (y : ℝ) : |y| ≤ 2^30 * |real d.hi * y| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right dl (abs_nonneg y)
    norm_num [-abs_nonneg] at this ⊢; linarith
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
  have norm := addf_norm o4.hi o4.lo (by crunch) f3 (by crunch) (by crunch)
  obtain ⟨o5, t, t1, _, _, g5⟩ := addf_real o4.hi o4.lo (by crunch) f3 (by crunch) (by crunch)
  refine ⟨o5, norm, ?_⟩
  clear norm
  generalize asif_df_add_f S q3 = V at *
  -- Collect the errors.
  have last : |dv d * (dv V - (dv S + real q3))| ≤ (1/2^48 + 1/2^57) * A := by
    have D : |dv d| ≤ (1 + 1/2^24) * |real d.hi| := by
      have := abs_add_le (real d.hi) (real d.lo)
      unfold dv
      linarith
    have e : |dv V - (dv S + real q3)| ≤ (1/2^48 + 1/2^58) * |real q1| := by crunch
    calc |dv d * (dv V - (dv S + real q3))|
        ≤ (1 + 1/2^24) * |real d.hi| * ((1/2^48 + 1/2^58) * |real q1|) := by
          rw [abs_mul]
          exact mul_le_mul D e (abs_nonneg _) (by positivity)
      _ = (1 + 1/2^24) * (1/2^48 + 1/2^58) * |real d.hi * real q1| := by rw [abs_mul]; ring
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

end Division

/-- The quotient of two pairs, for a divisor of either sign and of any size that occurs here. -/
theorem quot_rel {r d : DF} {V D δ ε τ : ℝ} (hr : Rel r V δ) (hd : Rel d D ε) (d1 : δ ≤ 2^12) (e1 : ε ≤ 2^12)
    (D0 : 1/2^29 ≤ |D|) (D1 : |D| ≤ 2^69) (lo : 0.51 ≤ |V|) (hi : |V| ≤ 2^49) (hτ : δ + ε + 7.1 ≤ τ) :
    Rel (asif_df_div r d) (V/D) τ ∧ ∃ x, Alg.Pair x (asif_df_div r d) := by
  have d2 : δ ≤ 2^24 := d1.trans (by norm_num)
  have e2 : ε ≤ 2^24 := e1.trans (by norm_num)
  obtain ⟨r1, r2⟩ := hr.hi d2
  obtain ⟨s1, s2⟩ := hd.hi e2
  obtain ⟨o, own, e⟩ := div_full hr.ok hd.ok (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨⟨o, ?_⟩, own⟩
  generalize asif_df_div r d = Z at *
  have Dp : 0 < |D| := lt_of_lt_of_le (by positivity) D0
  have V0 := abs_nonneg V
  have D' : D ≠ 0 := abs_pos.mp Dp
  obtain ⟨K, hK⟩ : ∃ K, K = |D*dv Z| := ⟨_, rfl⟩
  have K0 : 0 ≤ K := hK ▸ abs_nonneg _
  have c : |(D - dv d)*dv Z| ≤ ε/2^48*K := by
    rw [abs_mul, abs_sub_comm, hK, abs_mul]
    calc |dv d - D| * |dv Z| ≤ ε/2^48*|D| * |dv Z| := by gcongr; exact hd.err
      _ = _ := by ring
  have c' : ε/2^48*K ≤ 1/2^36*K := by
    refine mul_le_mul_of_nonneg_right ?_ K0; rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at e1 ⊢; linarith
  have E := hr.err
  have E' : δ/2^48*|V| ≤ 1/2^36*|V| := by
    refine mul_le_mul_of_nonneg_right ?_ V0; rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at d1 ⊢; linarith
  have a1 := abs_add_le (dv d*dv Z - dv r) (dv r - V)
  have a2 := abs_add_le (dv d*dv Z - dv r + (dv r - V)) ((D - dv d)*dv Z)
  rw [show dv d*dv Z - dv r + (dv r - V) + (D - dv d)*dv Z = D*dv Z - V by ring] at a2
  have a3 := abs_near (le_refl |D*dv Z - V|)
  rw [← hK] at a3
  have Kb : K ≤ (1 + 1/2^30)*|V| := by norm_num [-abs_nonneg] at *; linarith
  have f : ε/2^48*K ≤ ε/2^48*|V| + 0.01/2^48*|V| := by
    rcases le_total 0 ε with h | h
    · have : ε*(1/2^30) ≤ 0.01 := by norm_num at e1 ⊢; linarith
      calc _ ≤ ε/2^48*((1 + 1/2^30)*|V|) := by gcongr
        _ = ε/2^48*|V| + ε*(1/2^30)/2^48*|V| := by ring
        _ ≤ _ := by gcongr
    · have := (abs_nonneg _).trans hd.err
      have := nonneg_of_mul_nonneg_left this Dp
      have : 0 ≤ ε := by by_contra q; rw [not_le] at q; have : ε/2^48 < 0 := div_neg_of_neg_of_pos q (by positivity); linarith
      rw [le_antisymm h this]; simp; positivity
  have key : |D*dv Z - V| ≤ (δ + ε + 7.1)/2^48*|V| := by
    rw [show (δ + ε + 7.1)/2^48*|V| = δ/2^48*|V| + ε/2^48*|V| + 7.1/2^48*|V| by ring]
    norm_num [-abs_nonneg] at *; linarith
  rw [show dv Z - V/D = (D*dv Z - V)/D by field_simp, abs_div, abs_div, ← mul_div_assoc]
  gcongr
  exact key.trans (by gcongr)

/-! ### Exact steps -/

section Words
open AsIf.EFT AsIf.Alg

/-- `y + q` for a word `q`, when the first of its additions is exact. -/
theorem shift_pair {y : DF} {q : W} (oy : Ok y) (fq : finite q) (fit : Fits F (val y.hi + val q))
    (h : |real y.hi| ≤ 2^60) (h' : |real q| ≤ 2^60)
    (order : (val y.lo).natAbs ≤ (val y.hi + val q).natAbs ∨ val y.hi + val q = 0) :
    Pair (val y.hi + val y.lo + val q) (asif_df_add_f y q) := by
  have p := two_pair oy.hi fq (by norm_num [-abs_nonneg] at *; linarith)
  have s := p.near.exact fit
  have l : val (asif_df_2sum y.hi q).lo = 0 := by have := p.sum; omega
  have e := fadd_exact p.lo oy.lo (by rw [l, Int.zero_add]; exact fits oy.lo)
  rw [l, Int.zero_add] at e
  have b1 := abs_add_le (real y.hi) (real q)
  have S : real (asif_df_2sum y.hi q).hi = real y.hi + real q := by unfold real; rw [s]; push_cast; ring
  have E : real (fadd (asif_df_2sum y.hi q).lo y.lo) = real y.lo := by unfold real; rw [e.2]
  have small := oy.small
  have f := (add_real p.hi e.1 (by
    rw [S, E]
    have := abs_add_le (real y.hi + real q) (real y.lo)
    norm_num [-abs_nonneg] at *; linarith)).1
  have r := pair_fast p.hi e.1 f (by rw [s, e.2]; exact order)
  rw [s, e.2] at r
  rw [show val y.hi + val y.lo + val q = val y.hi + val q + val y.lo by ring]
  exact r

/-- `x + q` is exact for a pair with an empty second word. -/
theorem shift_word {x l q : W} (fx : finite x) (fl : finite l) (zl : val l = 0) (fq : finite q) (h : |real x| ≤ 2^60) (h' : |real q| ≤ 2^60) :
    Pair (val x + val q) (asif_df_add_f ⟨x, l⟩ q) := by
  have p := two_pair fx fq (by norm_num [-abs_nonneg] at *; linarith)
  have z : finite l ∧ val l = 0 := ⟨fl, zl⟩
  have e := fadd_exact p.lo z.1 (by rw [z.2, Int.add_zero]; exact fits p.lo)
  rw [z.2, Int.add_zero] at e
  have o := ok_of_pair p
  have b := parts_of o.1
  have t := abs_add_le (real x) (real q)
  have D : dv (asif_df_2sum x q) = real x + real q := by rw [o.2]; unfold real; push_cast; ring
  rw [D] at b
  have E : real (fadd (asif_df_2sum x q).lo l) = real (asif_df_2sum x q).lo := by unfold real; rw [e.2]
  have f := (add_real p.hi e.1 (by
    rw [E]
    have := abs_add_le (real (asif_df_2sum x q).hi) (real (asif_df_2sum x q).lo)
    norm_num [-abs_nonneg] at *; linarith)).1
  have r := pair_fast p.hi e.1 f (.inl (by rw [e.2]; have := p.small; omega))
  rw [e.2, p.sum] at r
  exact r

/-- A pair for a number that is a word has nothing in its second word. -/
theorem pair_single {x : ℤ} {r : DF} (p : Pair x r) (fit : Fits F x) : val r.hi = x ∧ val r.lo = 0 := by
  have := p.near.exact fit
  have := p.sum
  exact ⟨‹_›, by omega⟩

theorem real_zero {w : W} (h : val w = 0) : real w = 0 := by unfold real; rw [h]; simp

theorem pair_rel {x : ℤ} {r : DF} (p : Pair x r) : Rel r ((x:ℝ)/2^149) 0 := by
  obtain ⟨o, e⟩ := ok_of_pair p
  exact ⟨o, by rw [e]; simp⟩

/-- The product by a pair whose second word is zero is the product by a word. -/
theorem mul_word {r s : DF} (hr : Ok r) (fs : finite s.hi) (fl : finite s.lo) (z : val s.lo = 0) (h : |real r.hi * real s.hi| ≤ 2^89)
    (low : 1/2^60 ≤ |real r.hi * real s.hi|) :
    Ok (asif_df_mul r s) ∧ dv (asif_df_mul r s) = dv (asif_df_mul_f r s.hi) ∧ ∃ x, Pair x (asif_df_mul r s) := by
  obtain ⟨fp, l1, ph, ll, e⟩ := mulf_parts hr fs (h.trans (by norm_num))
  have k := fused_exact (a := r.hi) (b := s.lo) (c := fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo)
    (y := val (fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo)) hr.hi fl l1 (by rw [z]; ring) (fits l1)
  have k : finite (fmaf r.hi s.lo (fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo)) ∧
    val (fmaf r.hi s.lo (fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo)) = val (fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo) := k
  have E : real (fmaf r.hi s.lo (fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo)) = real (fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo) := by
    unfold real; rw [k.2]
  have near := abs_near ph
  have back := abs_near (x := real r.hi * real s.hi) (y := real (asif_df_2prod r.hi s.hi).hi) (le_of_eq_of_le (abs_sub_comm _ _) ph)
  have tri := abs_add_le (real (asif_df_2prod r.hi s.hi).hi) (real (fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo))
  have small : |real (asif_df_2prod r.hi s.hi).hi + real (fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo)| ≤ 2^100 := by crunch
  have order : |real (fmaf r.lo s.hi (asif_df_2prod r.hi s.hi).lo)| ≤ |real (asif_df_2prod r.hi s.hi).hi| := by crunch
  have a := fast_real fp l1 small order
  have b := fast_pair fp k.1 (by rw [E]; exact small) (by rw [E]; exact order)
  have c := fast_real fp k.1 (by rw [E]; exact small) (by rw [E]; exact order)
  exact ⟨c.1, by rw [show dv (asif_df_mul_f r s.hi) = _ from a.2, show dv (asif_df_mul r s) = _ from c.2, E], _, b⟩

/-- The same as an error bound. -/
theorem mul_word_rel {r s : DF} {V Q δ τ : ℝ} (hr : Rel r V δ) (fs : finite s.hi) (fl : finite s.lo) (z : val s.lo = 0) (hQ : real s.hi = Q)
    (d1 : δ ≤ 2^24) (lo : 1/2^59 ≤ |V*Q|) (hi : |V*Q| ≤ 2^88) (hτ : δ + 2.002 ≤ τ) :
    Rel (asif_df_mul r s) (V*Q) τ ∧ ∃ x, Pair x (asif_df_mul r s) := by
  subst hQ
  have R : Rel (asif_df_mul_f r s.hi) (V*real s.hi) τ := hr.mulf fs (ε := 0) (Q := real s.hi) (by simp) (by norm_num) d1 (by simp) lo (hi.trans (by norm_num)) (by linarith)
  obtain ⟨r1, r2⟩ := hr.hi d1
  have m : |real r.hi * real s.hi| ≤ (1 + 1/2^22)*|V*real s.hi| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; gcongr
  have m' : (1 - 1/2^22)*|V*real s.hi| ≤ |real r.hi * real s.hi| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; gcongr
  obtain ⟨a, b, c⟩ := mul_word hr.ok fs fl z (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) (by norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  exact ⟨⟨a, by rw [b]; exact R.err⟩, c⟩

end Words

end AsIfReal.Tgamma
