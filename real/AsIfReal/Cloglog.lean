import AsIfReal.LogitLog
import AsIfReal.CloglogLog
import AsIfReal.Invcloglog
import AsIf.MathCore.CloglogTable

/-! Correct rounding of `as_if_cloglogf_cr`: `log(-log(1 - x))`, the inverse of `1 - e^(-e^t)`. Below 1/4 the proof walks over the
midpoints of the results, from there on it sweeps over the inputs. The value is 0 at `1 - 1/e`, and the inputs next to that are computed one
by one. -/

namespace AsIfReal.Cloglog
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIfReal.Softplus hiding tailR
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (const Near Make scaleP pointIs pointOk of_pointRange coverOk_sound)
open AsIf.Invsoftplus (logPart slope tiny)
open AsIf.Logit (floorOf)
open AsIf.Cloglog
open AsIfReal.Invsoftplus (real_value binadeOf negative_sum mag_test tiny_value)
open AsIfReal.Invcloglog (cloglog cloglog_pos cloglog_makes)
open AsIfReal.Logit (Inverse of_rate of_step walk_rounds edge_real between quarter binade_bounds slope_rel code_le less_exact)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The function and its inverse -/

/-- `-log(1 - x)`. -/
noncomputable def inner (x : ℝ) : ℝ := -log (1 - x)

/-- `log(-log(1 - x))`. -/
noncomputable def size (x : ℝ) : ℝ := log (inner x)

theorem inner_pos {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : 0 < inner x := by
  have := log_neg (show 0 < 1 - x by linarith) (by linarith)
  unfold inner; linarith

theorem inner_mono {x y : ℝ} (h : x ≤ y) (y1 : y < 1) : inner x ≤ inner y := by
  have := log_le_log (show 0 < 1 - y by linarith) (show 1 - y ≤ 1 - x by linarith)
  unfold inner; linarith

theorem cloglog_size {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : cloglog (size x) = x := by
  unfold cloglog size
  rw [exp_log (inner_pos x0 x1), inner, neg_neg, exp_log (by linarith), sub_sub_cancel]

theorem inner_low {x : ℝ} (x1 : x < 1) : x ≤ inner x := by
  have := log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
  unfold inner; linarith

theorem inner_third {x : ℝ} (x1 : x ≤ 1/4) : inner x ≤ 1/3 := by
  have p : 0 < 1 - x := by linarith
  have a := one_sub_inv_le_log_of_pos p
  have : (1 - x)⁻¹ ≤ 4/3 := by rw [inv_le_comm₀ p (by norm_num)]; norm_num; linarith
  unfold inner; linarith

/-- The first terms of the series. -/
theorem inner_series {a x : ℝ} (a0 : 0 < a) (h : a ≤ x) (x1 : x < 1) (n : ℕ) : ∑ i ∈ Finset.range n, a^(i+1)/((i:ℝ)+1) ≤ inner x := by
  have hs := hasSum_pow_div_log_of_abs_lt_one (x := a) (by rw [abs_of_pos a0]; linarith)
  exact (sum_le_hasSum (Finset.range n) (fun i _ => by positivity) hs).trans (inner_mono h x1)

theorem size_neg {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/4) : size x < 0 :=
  log_neg (inner_pos x0 (by linarith)) (by linarith [inner_third x1])

/-- `|log(-log(1-x))|` is at least `|1 - e*(1-x)|`, and the signs agree. -/
theorem size_far {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : (exp 1*(1 - x) ≤ 1 → 1 - exp 1*(1 - x) ≤ size x) ∧
    (1 ≤ exp 1*(1 - x) → exp 1*(1 - x) - 1 ≤ -size x) := by
  obtain ⟨v, hv⟩ : ∃ v, v = exp 1*(1 - x) := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; exact mul_pos (exp_pos 1) (by linarith)
  have li : inner x = 1 - log v := by
    rw [hv, log_mul (exp_pos 1).ne' (by linarith), log_exp, inner]; ring
  have mono : MonotoneOn (fun w : ℝ => log w + exp (1 - w)) (Set.Ioi 0) := by
    have d {w : ℝ} (w0 : 0 < w) : HasDerivAt (fun w : ℝ => log w + exp (1 - w)) (w⁻¹ + exp (1 - w)*(0 - 1)) w :=
      (hasDerivAt_log w0.ne').add (((hasDerivAt_const w (1:ℝ)).sub (hasDerivAt_id w)).exp)
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun w w0 => (d w0).continuousAt.continuousWithinAt) (fun w w0 => ?_) fun w w0 => ?_
    · rw [interior_Ioi] at w0; exact (d w0).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at w0
      have w0 : 0 < w := w0
      rw [(d w0).deriv]
      have a := add_one_le_exp (w - 1)
      have b : exp (1 - w) = (exp (w - 1))⁻¹ := by rw [← exp_neg, neg_sub]
      have : exp (1 - w) ≤ w⁻¹ := by rw [b]; exact inv_anti₀ w0 (by linarith)
      linarith
  have one : (fun w : ℝ => log w + exp (1 - w)) 1 = 1 := by simp
  rw [← hv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have a := mono v0 (Set.mem_Ioi.mpr one_pos) h
    rw [one] at a
    dsimp only at a
    unfold size
    rw [le_log_iff_exp_le (inner_pos x0 x1), li]; linarith
  · have a := mono (Set.mem_Ioi.mpr one_pos) v0 h
    rw [one] at a
    dsimp only at a
    unfold size
    rw [← neg_sub, neg_le_neg_iff, log_le_iff_le_exp (inner_pos x0 x1), li]; linarith

theorem hasDerivAt_cloglog (t : ℝ) : HasDerivAt cloglog (exp t*exp (-exp t)) t := by
  have a : HasDerivAt (fun x => 1 - exp (-exp x)) (-(exp (-exp t)*-exp t)) t := (((hasDerivAt_exp t).neg).exp).const_sub 1
  have e : -(exp (-exp t)*-exp t) = exp t*exp (-exp t) := by ring
  rw [e] at a
  exact a

theorem cloglog_step {a b d : ℝ} (d0 : 0 ≤ d) (h : b ≤ a + d) : cloglog b ≤ exp d*cloglog a := by
  have c1 : 1 ≤ exp d := one_le_exp d0
  have w : exp b ≤ exp a*exp d := by rw [← exp_add]; exact exp_le_exp.mpr h
  have p := one_add_mul_self_le_rpow_one_add (s := exp (-exp a) - 1) (by linarith [exp_pos (-exp a)]) c1
  rw [show 1 + (exp (-exp a) - 1) = exp (-exp a) by ring, ← exp_mul] at p
  have q : exp (-exp a*exp d) ≤ exp (-exp b) := exp_le_exp.mpr (by linarith)
  unfold cloglog; linarith

theorem inverse : Inverse cloglog size 1.0001 where
  pos := fun _ => cloglog_pos _
  grow := fun h hb => of_rate (S := cloglog) (r := fun t => exp t*exp (-exp t)/cloglog t) (fun _ => cloglog_pos _)
    (fun {t} _ => by rw [div_mul_cancel₀ _ (cloglog_pos t).ne']; exact hasDerivAt_cloglog t)
    (fun {t} ht => by
      have w0 := exp_pos t
      have w1 : exp t ≤ 1 := exp_le_one_iff.mpr ht.le
      rw [le_div_iff₀ (cloglog_pos t)]
      have a := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := exp t) (by rw [abs_of_pos w0]; exact w1))).2
      have b : exp t^2 ≤ exp t := by rw [pow_two]; exact mul_le_of_le_one_left w0.le w1
      have c : exp (-exp t)*exp (exp t) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      have E := exp_pos (-exp t)
      have : exp (-exp t)*exp (exp t) ≤ exp (-exp t)*(1 + 2*exp t) := mul_le_mul_of_nonneg_left (by linarith) E.le
      unfold cloglog; linarith) h hb
  neg := fun x0 x1 => size_neg x0 x1
  back := fun x0 x1 => cloglog_size x0 (by linarith)
  close := fun _ _ _ h d1 => of_step (fun _ => cloglog_pos _) (fun d0 h => cloglog_step d0 h) h d1

/-! ### The makers -/

/-- `|log(-log(1 - x))|`. -/
noncomputable def sided (up : Bool) (x : ℝ) : ℝ := cond up (size x) (-size x)

theorem inv_makes (n d l : ℕ) : Makes (job.inv n d l) (fun t => t < 0) cloglog :=
  fun R z f hR h y hy _ => cloglog_makes n d l R z f hR h y hy trivial

theorem neg_is {y v : ℝ} {m : Near} (h : Is y m v) : Is y ⟨scaleP (-1) m.p, m.e⟩ (-v) := by
  unfold Is at h ⊢
  dsimp only
  rw [line_scale, show -v*2^100 - ((-1:ℤ):ℝ)*line m.p y = -(v*2^100 - line m.p y) by push_cast; ring, abs_neg]
  exact h

/-- **The function itself, as a maker.** -/
theorem size_makes (up : Bool) (n l c c' : ℕ) : Makes (sizeAt up n l c c') (fun x => 0 < x ∧ x < 1) (sided up) := by
  intro R z f hR h y hy ⟨x0, x1⟩
  unfold sizeAt at h
  obtain ⟨u, hu, h⟩ := sub_is (one_is y) (argument_is z y) h
  obtain ⟨-, L, hL, h⟩ := log_is hy hR hu h
  rw [hold_eq] at h
  have hL := neg_is hL
  change Is y _ (inner (z/2^80 + y)) at hL
  cases up
  · rw [cond_f] at h
    obtain ⟨-, M, hM, h⟩ := log_is hy hR hL h
    rw [hold_eq] at h
    exact ⟨_, 0, by rw [zpow_zero, div_one]; exact neg_is hM, h⟩
  · rw [cond_t] at h
    obtain ⟨-, q, hq, h⟩ := div_is hy (one_is y) hL h
    obtain ⟨-, M, hM, h⟩ := log_is hy hR hq h
    rw [hold_eq] at h
    refine ⟨_, 0, ?_, h⟩
    rw [zpow_zero, div_one]
    have := neg_is hM
    rwa [one_div, log_inv, neg_neg] at this

theorem out {x : W} {f : W → Bool} (h : job.out x f = true) : f (outcome x) = true := by
  change outcomeF x f = true at h
  rwa [outcomeF_eq] at h

/-! ### The logarithm of `1 - x` -/

/-- The logarithm of a pair near `Z`, with the opposite sign, relative to the result. -/
theorem minus_ln {y : DF} {Z δ m τ : ℝ} (R : Rel y Z δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 10^4) {k : ℕ} (k1 : k ≤ 60) (lo : 1.001/2^k ≤ Z)
    (hi : Z ≤ 0.999) (m0 : 1/2^6 ≤ m) (hm : m ≤ -log Z) (τ1 : τ ≤ 10^4) (h : 7.5*((k:ℝ) + 1) + 6.16 + 1.0001*δ ≤ τ*m) :
    Rel ⟨fneg (asif_lgamma_log_df_pos y).hi, fneg (asif_lgamma_log_df_pos y).lo⟩ (-log Z) τ := by
  obtain ⟨-, -, ok, near⟩ := ln_any R δ0 δ1 (j := 0) (n := k + 1) k1 lo (by rw [pow_zero, mul_one]; exact hi) (by norm_num) le_rfl (by omega)
  have L0 : 0 < -log Z := by linarith [show (0:ℝ) < 1/2^6 by norm_num]
  have τ0 : 0 ≤ τ := by
    by_contra n
    have : τ*m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp n).le (by linarith [show (0:ℝ) < 1/2^6 by norm_num])
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have err : |dv (asif_lgamma_log_df_pos y) - log Z| ≤ τ/2^48*(-log Z) := by
    refine near.trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    push_cast
    exact h.trans (by gcongr)
  have small : τ/2^48*(-log Z) ≤ 1/2^30*(-log Z) :=
    mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; exact τ1.trans (by norm_num)) L0.le
  have e := abs_le.mp (err.trans small)
  have big : 1/2^8 ≤ |dv (asif_lgamma_log_df_pos y)| := by
    rw [abs_of_neg (by norm_num at e m0 ⊢; linarith [e.2])]; norm_num at e m0 ⊢; linarith [e.2]
  exact Rel.neg ⟨ok big, by rwa [abs_of_neg (show log Z < 0 by linarith)]⟩

theorem minus_low {x : W} (h : x.toNat ≤ 0x3f000000) : minus x = ⟨fneg (logPart ⟨fneg x, 0#32⟩).hi, fneg (logPart ⟨fneg x, 0#32⟩).lo⟩ := by
  unfold minus rest
  rw [show BitVec.ule x 0x3f000000#32 = true by rw [BitVec.ule, decide_eq_true_eq]; exact h, cond_t]

/-- `-log(1 - x)` below 1/64. -/
theorem minus_slope {x : W} (fx : finite x) (h : x.toNat ≤ 0x3f000000) (x0 : 1/2^26 ≤ real x) (x1 : real x < 1/2^6) :
    Rel (minus x) (inner (real x)) 30 := by
  have fn : finite (fneg x) := finite_neg fx
  have R := rel_word fn
  rw [real_neg] at R
  have S := slope_rel R le_rfl (by norm_num) (by norm_num at x0 ⊢; linarith) (by norm_num at x1 ⊢; linarith)
  rw [minus_low h]
  unfold logPart
  rw [mag_test fn, real_neg, abs_neg, abs_of_pos (lt_of_lt_of_le (by norm_num) x0), decide_eq_true x1, cond_t]
  have := S.neg.mono (ε := 30) (by norm_num)
  rwa [← sub_eq_add_neg] at this

/-- `-log(1 - x)` from 1/64 to 1/2. -/
theorem minus_middle {x : W} (fx : finite x) (h : x.toNat ≤ 0x3f000000) (x0 : 1/2^6 ≤ real x) (x2 : real x ≤ 1/2) {k : ℕ} {m τ σ : ℝ}
    (hσ : 1.01 ≤ σ*(1 - real x)) (σ1 : σ ≤ 10) (k1 : k ≤ 60) (lo : 1.001/2^k ≤ 1 - real x) (m0 : 1/2^6 ≤ m) (hm : m ≤ inner (real x)) (τ1 : τ ≤ 10^4)
    (fin : 7.5*((k:ℝ) + 1) + 6.16 + 1.0001*σ ≤ τ*m) : Rel (minus x) (inner (real x)) τ := by
  have fn : finite (fneg x) := finite_neg fx
  have R := rel_word fn
  rw [real_neg] at R
  obtain ⟨f1, r1⟩ := one_word
  have p : 0 < real x := lt_of_lt_of_le (by norm_num) x0
  have V0 : |-real x + 1| = 1 - real x := by rw [abs_of_pos (by linarith)]; ring
  have σ0 : 0 ≤ σ := by
    by_contra n
    have : σ*(1 - real x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp n).le (by linarith)
    linarith
  have A := R.addf f1 (by norm_num) (τ := σ) (by rw [r1, V0, abs_neg, abs_of_pos p]; norm_num; linarith)
    (by rw [r1, abs_one, abs_neg, abs_of_pos p]; norm_num; linarith)
    (by rw [r1, V0, abs_neg, abs_of_pos p]; linarith)
  rw [r1, show -real x + 1 = 1 - real x by ring] at A
  rw [minus_low h]
  unfold logPart
  rw [mag_test fn, real_neg, abs_neg, abs_of_pos p, decide_eq_false (not_lt.mpr x0), cond_f]
  exact minus_ln A σ0 (by linarith) k1 lo (by norm_num at x0 ⊢; linarith) m0 hm τ1 fin

/-- `-log(1 - x)` above 1/2, where `1 - x` is exact. -/
theorem minus_high {x : W} (h : 0x3f000000 < x.toNat) (h1 : x.toNat < 0x3f800000) {k : ℕ} {m τ : ℝ} (k1 : k ≤ 60)
    (lo : 1.001/2^k ≤ 1 - real x) (m0 : 1/2^6 ≤ m) (hm : m ≤ inner (real x)) (τ1 : τ ≤ 10^4) (fin : 7.5*((k:ℝ) + 1) + 6.16 ≤ τ*m) :
    Rel (minus x) (inner (real x)) τ := by
  obtain ⟨f, r, pos, lt⟩ := less_exact h h1
  have R := rel_word f
  rw [r] at R
  have x2 : 1/2 ≤ real x := (le_of_eq ((real_const (q := 1/2) (by decide +kernel)).trans (by push_cast; norm_num)).symm).trans
    (code_le (x := 0x3f000000#32) (by decide) (by omega) h.le)
  unfold minus rest
  rw [show BitVec.ule x 0x3f000000#32 = false by rw [BitVec.ule, decide_eq_false_iff_not]; exact Nat.not_le.mpr h, cond_f]
  exact minus_ln R le_rfl (by norm_num) k1 lo (by linarith) m0 hm τ1 (by linarith)

/-! ### Below 1/4 -/

/-- `log(-log(1 - x))` next to 0. -/
theorem size_tiny {X : ℝ} (x0 : 0 < X) (h : X ≤ 1/2^26) : |size X - (log X + X/2)| ≤ 1/2^50 := by
  have sq : X^2 ≤ 1/2^52 := by
    calc X^2 ≤ (1/2^26)^2 := by gcongr
      _ = _ := by norm_num
  have x1 : X ≤ 1/4 := h.trans (by norm_num)
  have a := abs_log_sub_add_sum_range_le (x := X) (by rw [abs_of_pos x0]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a
  rw [abs_of_pos x0] at a
  have b : X^(2+1)/(1 - X) ≤ 2*X^2*X := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ X^3 := by positivity
    have : 0 ≤ X^3*(1 - 2*X) := mul_nonneg this (by linarith)
    linarith [show X^(2+1) = X^3 by norm_num, show 2*X^2*X*(1 - X) = X^3 + X^3*(1 - 2*X) by ring]
  have a := abs_le.mp (a.trans b)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = inner X/X := ⟨_, rfl⟩
  have QX : inner X = Q*X := by rw [hQ]; field_simp
  have Q0 : 0 < Q := by rw [hQ]; exact div_pos (inner_pos x0 (by linarith)) x0
  have hl : log (1 - X) = -(Q*X) := by rw [← QX, inner, neg_neg]
  rw [hl] at a
  norm_num at a
  have q1 : Q ≤ 1 + X/2 + 2*X^2 := le_of_mul_le_mul_right (by linarith [a.1]) x0
  have q2 : 1 + X/2 - 2*X^2 ≤ Q := le_of_mul_le_mul_right (by linarith [a.2]) x0
  have s : size X = log X + log Q := by unfold size; rw [QX, log_mul Q0.ne' x0.ne', add_comm]
  have x2 : 2*X^2 ≤ X/2 := by
    have : X*X ≤ 1/2^26*X := by gcongr
    norm_num at this ⊢; linarith
  have Q1 : 1 ≤ Q := by linarith
  have QX2 : Q - 1 ≤ X := by linarith
  have u1 := log_le_sub_one_of_pos Q0
  have u2 := one_sub_inv_le_log_of_pos Q0
  have inv : Q⁻¹ ≤ 1 - (Q - 1) + (Q - 1)^2 := by
    rw [inv_le_iff_one_le_mul₀ Q0]
    have : 0 ≤ (Q - 1)^3 := pow_nonneg (by linarith) 3
    linarith [show (1 - (Q - 1) + (Q - 1)^2)*Q = 1 + (Q - 1)^3 by ring]
  have q3 : (Q - 1)^2 ≤ X^2 := by have : 0 ≤ Q - 1 := by linarith
                                  gcongr
  rw [s, abs_le]
  constructor <;> norm_num at sq ⊢ <;> linarith

/-- The logarithm of a pair near `V`. -/
theorem outer_value {y : DF} {V τ e : ℝ} (R : Rel y V τ) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 10^4) {k j n : ℕ} (k1 : k ≤ 60) (lo : 1.001/2^k ≤ V)
    (hi : V ≤ 0.999*2^j) (j5 : j ≤ 5) (kn : k + 1 ≤ n) (jn : j ≤ n) (h : 7.5*(n:ℝ) + 6.16 + 1.0001*τ ≤ e) :
    finite (asif_lgamma_log_df_pos y).hi ∧ finite (asif_lgamma_log_df_pos y).lo ∧ |dv (asif_lgamma_log_df_pos y) - log V| ≤ e/2^48 := by
  obtain ⟨f1, f2, -, near⟩ := ln_any R τ0 τ1 k1 lo hi j5 kn jn
  exact ⟨f1, f2, near.trans (by gcongr)⟩

theorem pair_outer {x : W} (h : 0x32800000 ≤ x.toNat) : pair x = asif_lgamma_log_df_pos (minus x) := by
  unfold pair
  rw [show BitVec.ult x 0x32800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr h, cond_f]

/-- The unrounded result, next to the exact one. -/
theorem low_value {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x3e800000) :
    finite (pair x).hi ∧ finite (pair x).lo ∧ dv (pair x) < 0 ∧
      ∃ E : ℝ, |dv (pair x) - size (real x)| ≤ E ∧ 1.0001*E ≤ 1.0005*((lossOf (binadeOf x) : ℝ)/2^48) := by
  obtain ⟨i124, b1, -⟩ := binade_bounds x0 h
  have x4 := quarter h
  have V0 := inner_pos x0 (by linarith)
  have V1 := inner_third x4.le
  have V2 := inner_low (x := real x) (by linarith)
  -- The value is below `-2/3`.
  have top : size (real x) ≤ -(2/3) := by
    have := log_le_sub_one_of_pos V0
    unfold size; linarith
  by_cases c : x.toNat < 0x32800000
  · obtain ⟨f1, f2, neg, near⟩ := tiny_value fx x0 c
    have x26 : real x ≤ 1/2^26 := (code_le (c := 0x32800000#32) (by omega) (by decide) c.le).trans
      (le_of_eq ((real_const (q := 1/2^26) (by decide +kernel)).trans (by push_cast; norm_num)))
    unfold pair
    rw [show BitVec.ult x 0x32800000#32 = true by rw [BitVec.ult, decide_eq_true_eq]; exact c, cond_t]
    refine ⟨f1, f2, neg, ((AsIf.Invsoftplus.lossOf (binadeOf x) : ℝ) + 0.375)/2^48, ?_, ?_⟩
    · have a := abs_sub_le (dv (tiny x)) (Invsoftplus.size (real x)) (size (real x))
      have b := abs_sub_le (Invsoftplus.size (real x)) (log (real x) + real x/2) (size (real x))
      have s1 := Invsoftplus.size_tiny x0 x26
      have s2 := size_tiny x0 x26
      rw [abs_sub_comm] at s2
      rw [add_div]
      norm_num [-abs_nonneg] at a b s1 s2 near ⊢; linarith
    · have i99 : binadeOf x ≤ 99 := by unfold binadeOf; omega
      have : 1.0001*((AsIf.Invsoftplus.lossOf (binadeOf x) : ℝ) + 0.375) ≤ 1.0005*(lossOf (binadeOf x) : ℝ) := by
        generalize binadeOf x = i at *
        unfold lossOf AsIf.Invsoftplus.lossOf
        cases Nat.beq i 0
        · rw [cond_f, cond_f, Nat.ble_eq_true_of_le i99, cond_t, cond_t]
          have : (0:ℝ) ≤ ((127 - i : ℕ) : ℝ) := Nat.cast_nonneg _
          push_cast; norm_num; linarith
        · rw [cond_t, cond_t]; norm_num
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right this (by positivity)
  have c := not_lt.mp c
  rw [pair_outer c]
  -- It is enough to bound the error.
  suffices ok : finite (asif_lgamma_log_df_pos (minus x)).hi ∧ finite (asif_lgamma_log_df_pos (minus x)).lo ∧
      ∃ E : ℝ, |dv (asif_lgamma_log_df_pos (minus x)) - size (real x)| ≤ E ∧ 1.0001*E ≤ 1.0005*((lossOf (binadeOf x) : ℝ)/2^48) by
    obtain ⟨f1, f2, E, e1, e2⟩ := ok
    refine ⟨f1, f2, ?_, E, e1, e2⟩
    have l13 : (lossOf (binadeOf x) : ℝ) ≤ 2^13 := by exact_mod_cast (done.loss _ i124).2
    have : (lossOf (binadeOf x) : ℝ)/2^48 ≤ 1/2^30 := by rw [div_le_iff₀ (by positivity)]; norm_num at l13 ⊢; linarith
    have := (abs_le.mp e1).2
    norm_num at *; linarith
  have half : x.toNat ≤ 0x3f000000 := by omega
  have x26 : 1/2^26 ≤ real x := (le_of_eq ((real_const (q := 1/2^26) (by decide +kernel)).trans (by push_cast; norm_num)).symm).trans
    (code_le (x := 0x32800000#32) (by decide) (by omega) c)
  by_cases d : x.toNat < 0x3c800000
  · have x6 : real x < 1/2^6 := by
      have T : (0:ℝ) < 2^149 := by positivity
      rw [real_value (by omega), div_lt_iff₀ T]
      have a : value F.n x.toNat < value F.n 0x3c800000 := by
        refine Nat.lt_of_le_of_ne (value_le.mpr (by omega)) fun z => ?_
        have := value_le |>.mp (le_of_eq z.symm)
        omega
      rw [show value F.n 0x3c800000 = 2^143 by decide +kernel] at a
      have : (value F.n x.toNat : ℝ) < ((2^143 : ℕ) : ℝ) := by exact_mod_cast a
      exact this.trans_le (le_of_eq (by norm_num))
    have R := minus_slope fx half x26 x6
    have i100 : 100 ≤ binadeOf x := by unfold binadeOf; omega
    have i119 : binadeOf x ≤ 119 := by unfold binadeOf; omega
    obtain ⟨i, hi⟩ : ∃ i, i = binadeOf x := ⟨_, rfl⟩
    rw [← hi] at b1 i100 i119 ⊢
    -- The lower end of the binade.
    have low : 2/2^(127 - i) ≤ real x := by
      refine le_trans (le_of_eq ?_) b1
      have f : floorOf i = 2^(i+23) := by
        unfold floorOf
        rw [show Nat.beq i 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f]
      rw [f, div_eq_div_iff (by positivity) (by positivity)]
      push_cast
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    have P : (0:ℝ) < 2^(127 - i) := by positivity
    obtain ⟨f1, f2, near⟩ := outer_value (e := 7.5*((127 - i : ℕ) : ℝ) + 43.67) R (by norm_num) (by norm_num) (k := 127 - i) (j := 0) (n := 128 - i) (by omega)
      (le_trans (by gcongr; norm_num) (low.trans V2)) (by linarith) (by norm_num) (by omega) (by omega)
      (by rw [show 128 - i = 127 - i + 1 by omega]; push_cast; norm_num; linarith)
    refine ⟨f1, f2, _, near, ?_⟩
    have q : (8:ℝ) ≤ ((127 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 127 - i)
    have : 1.0001*(7.5*((127 - i : ℕ) : ℝ) + 43.67) ≤ 1.0005*(lossOf i : ℝ) := by
      unfold lossOf
      rw [show Nat.beq i 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f, show Nat.ble i 99 = false by
        rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega, cond_f, Nat.ble_eq_true_of_le i119, cond_t]
      push_cast; norm_num at q ⊢; linarith
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right this (by positivity)
  have d := not_lt.mp d
  have x6 : 1/2^6 ≤ real x := (le_of_eq ((real_const (q := 1/2^6) (by decide +kernel)).trans (by push_cast; norm_num)).symm).trans
    (code_le (x := 0x3c800000#32) (by decide) (by omega) d)
  have V3 : real x + real x^2/2 ≤ inner (real x) := by
    have := inner_series x0 le_rfl (by linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num at this; linarith
  -- One binade, from `2^-j` on.
  have go (j i : ℕ) (j3 : 3 ≤ j) (j6 : j ≤ 6) (e : ℝ) (low : 1/2^j ≤ real x) (hi : binadeOf x = i)
      (fin : 7.5*((j + 1 : ℕ) : ℝ) + 6.16 + 1.0001*(22.52*2^j) ≤ e) (loss : 1.0001*e ≤ 1.0005*(lossOf i : ℝ)) :
      finite (asif_lgamma_log_df_pos (minus x)).hi ∧ finite (asif_lgamma_log_df_pos (minus x)).lo ∧
      ∃ E : ℝ, |dv (asif_lgamma_log_df_pos (minus x)) - size (real x)| ≤ E ∧ 1.0001*E ≤ 1.0005*((lossOf (binadeOf x) : ℝ)/2^48) := by
    have P : (0:ℝ) < 2^j := by positivity
    have P6 : (2:ℝ)^j ≤ 2^6 := pow_le_pow_right₀ (by norm_num) j6
    have small : 22.52*2^j ≤ (10:ℝ)^4 := by norm_num at P6 ⊢; linarith
    have R := minus_middle (k := 1) (m := 1/2^j) (τ := 22.52*2^j) (σ := 1.35) fx half x6 (by linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
      (by norm_num; linarith) (one_div_le_one_div_of_le P P6) (low.trans V2) small (by
        rw [show 22.52*2^j*(1/2^j) = (22.52:ℝ) by field_simp]; norm_num)
    obtain ⟨f1, f2, near⟩ := outer_value R (by positivity) small (k := j) (j := 0) (n := j + 1) (e := e) (by omega) (by
      refine le_trans ?_ V3
      have a : (1/2^j)^2 ≤ real x^2 := by gcongr
      have b : 0.002*(1/2^j) ≤ (1/2^j:ℝ)^2 := by
        rw [pow_two]; gcongr
        rw [le_div_iff₀ P]; norm_num at P6 ⊢; linarith
      rw [show (1.001:ℝ)/2^j = 1/2^j + 0.002*(1/2^j)/2 by ring]
      linarith) (by linarith) (by norm_num) le_rfl (by omega) fin
    refine ⟨f1, f2, _, near, ?_⟩
    rw [hi, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right loss (by positivity)
  have floor {c : W} {q : ℚ} (hq : Real32.rv c = q) (hc : c.toNat < 2^31) (l : c.toNat ≤ x.toNat) : (q:ℝ) ≤ real x :=
    (le_of_eq (real_const hq).symm).trans (code_le hc (by omega) l)
  by_cases h5 : x.toNat < 0x3d000000
  · refine go 6 120 (by norm_num) le_rfl 1500.2 x6 (by unfold binadeOf; omega) (by norm_num) ?_
    rw [show lossOf 120 = 1508 by decide]; norm_num
  by_cases h4 : x.toNat < 0x3d800000
  · refine go 5 121 (by norm_num) (by norm_num) 772 ?_ (by unfold binadeOf; omega) (by norm_num) ?_
    · have := floor (c := 0x3d000000#32) (q := 1/2^5) (by decide +kernel) (by decide) (not_lt.mp h5)
      push_cast at this; exact this
    · rw [show lossOf 121 = 780 by decide]; norm_num
  by_cases h3 : x.toNat < 0x3e000000
  · refine go 4 122 (by norm_num) (by norm_num) 404.1 ?_ (by unfold binadeOf; omega) (by norm_num) ?_
    · have := floor (c := 0x3d800000#32) (q := 1/2^4) (by decide +kernel) (by decide) (not_lt.mp h4)
      push_cast at this; exact this
    · rw [show lossOf 122 = 412 by decide]; norm_num
  · refine go 3 123 (by norm_num) (by norm_num) 216.4 ?_ (by unfold binadeOf; omega) (by norm_num) ?_
    · have := floor (c := 0x3e000000#32) (q := 1/2^3) (by decide +kernel) (by decide) (not_lt.mp h3)
      push_cast at this; exact this
    · rw [show lossOf 123 = 225 by decide]; norm_num

/-- **`0 < x < 1/4`**, outside the table. -/
theorem low_rounds {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x3e800000) (ordinary : x ∉ hardWords) :
    Rounds (size (real x)) (outcome x) := by
  obtain ⟨f1, f2, neg, E, near, small⟩ := low_value fx x0 h
  obtain ⟨s, N⟩ := negative_sum f1 f2 neg
  exact .inr ⟨size_neg x0 (quarter h).le, s, walk_rounds done inverse inv_makes out (by norm_num) x0 h ordinary N
    (by rwa [show -dv (pair x) - -size (real x) = -(dv (pair x) - size (real x)) by ring, abs_neg]) small⟩

/-! ### From 1/4 on -/

/-- The power of 2 next to a small `u`. -/
theorem power_next {u : ℝ} : ∀ n : ℕ, 1.001/2^(n+3) ≤ u → u < 1.001/2^2 → ∃ k, 3 ≤ k ∧ k ≤ n + 3 ∧ 1.001/2^k ≤ u ∧ u < 1.001/2^(k-1)
  | 0, h, h' => ⟨3, le_rfl, le_rfl, h, h'⟩
  | n+1, h, h' => by
    by_cases c : 1.001/2^(n+3) ≤ u
    · obtain ⟨k, k1, k2, a, b⟩ := power_next n c h'
      exact ⟨k, k1, by omega, a, b⟩
    · exact ⟨n+1+3, by omega, le_rfl, h, not_le.mp c⟩

/-- The errors from 1/4 on: 110 units, and 71 units from 13/32 on. -/
theorem direct_value {x : W} (h : 0x3e800000 ≤ x.toNat) (h1 : x.toNat < 0x3f800000) (x4 : 1/4 ≤ real x) (top : real x ≤ 1 - 1/2^24) :
    finite (pair x).hi ∧ finite (pair x).lo ∧ ∃ e : ℝ, e ≤ 110 ∧ (13/32 ≤ real x → e ≤ 71) ∧ |dv (pair x) - size (real x)| ≤ e/2^48 := by
  have fx : finite x := by unfold finite; change _ % 2^31 < 0x7f800000; omega
  have x1 : real x < 1 := lt_of_le_of_lt top (by norm_num)
  have x6 : 1/2^6 ≤ real x := le_trans (by norm_num) x4
  have l2 : 0.6931 < log 2 := by linarith [log_two_gt_d9]
  have u2 : log 2 < 0.6932 := by linarith [log_two_lt_d9]
  rw [pair_outer (le_trans (by decide) h)]
  by_cases half : x.toNat ≤ 0x3f000000
  · have x2 : real x ≤ 1/2 := (code_le (c := 0x3f000000#32) (by omega) (by decide) half).trans
      (le_of_eq ((real_const (q := 1/2) (by decide +kernel)).trans (by push_cast; norm_num)))
    have V : inner (real x) ≤ 0.6932 := by
      refine (inner_mono x2 (by norm_num)).trans ?_
      unfold inner
      rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num, log_inv, neg_neg]; exact u2.le
    by_cases c : real x < 13/32
    · have m : 0.2876 ≤ inner (real x) := by
        refine le_trans ?_ (inner_series (a := 1/4) (by norm_num) x4 x1 8)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
      have R := minus_middle (k := 1) (m := 0.2876) (τ := 79.57) (σ := 1.71) fx half x6 x2 (by norm_num; linarith) (by norm_num) (by norm_num)
        (by norm_num; linarith) (by norm_num) m (by norm_num) (by norm_num)
      obtain ⟨f1, f2, near⟩ := outer_value R (by norm_num) (by norm_num) (k := 2) (j := 0) (n := 3) (e := 110) (by norm_num)
        (le_trans (by norm_num) m) (by norm_num; linarith) (by norm_num) le_rfl (by norm_num) (by norm_num)
      exact ⟨f1, f2, 110, le_rfl, fun n => absurd c (not_lt.mpr n), near⟩
    · have c := not_lt.mp c
      have m : 0.521 ≤ inner (real x) := by
        refine le_trans ?_ (inner_series (a := 13/32) (by norm_num) c x1 9)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
      suffices R : Rel (minus x) (inner (real x)) 49 by
        obtain ⟨f1, f2, near⟩ := outer_value R (by norm_num) (by norm_num) (k := 1) (j := 0) (n := 2) (e := 71) (by norm_num)
          (le_trans (by norm_num) m) (by norm_num; linarith) (by norm_num) le_rfl (by norm_num) (by norm_num)
        exact ⟨f1, f2, 71, by norm_num, fun _ => le_rfl, near⟩
      by_cases d : real x ≤ 0.4995
      · exact minus_middle (k := 1) (m := 0.521) (τ := 49) (σ := 2.03) fx half x6 x2 (by norm_num at d ⊢; linarith) (by norm_num) (by norm_num)
          (by norm_num at d ⊢; linarith) (by norm_num) m (by norm_num) (by norm_num)
      · have d := not_le.mp d
        have m : 0.69 ≤ inner (real x) := by
          have a := inner_mono d.le x1
          have b : log (1 - 0.4995) ≤ -0.69 := by
            have : log (1 - 0.4995 : ℝ) = log (1.001 : ℝ) - log 2 := by rw [← log_div (by norm_num) (by norm_num)]; norm_num
            have c := log_le_sub_one_of_pos (show (0:ℝ) < 1.001 by norm_num)
            rw [this]; norm_num at c l2 ⊢; linarith
          have e : inner 0.4995 = -log (1 - 0.4995) := rfl
          rw [e] at a; linarith
        exact minus_middle (k := 2) (m := 0.69) (τ := 49) (σ := 2.03) fx half x6 x2 (by norm_num; linarith) (by norm_num) (by norm_num)
          (by norm_num; linarith) (by norm_num) m (by norm_num) (by norm_num)
  have half := Nat.lt_of_not_le half
  have x2 : 1/2 ≤ real x := (le_of_eq ((real_const (q := 1/2) (by decide +kernel)).trans (by push_cast; norm_num)).symm).trans
    (code_le (x := 0x3f000000#32) (by decide) (by omega) half.le)
  -- `log(1.001/2^k)`.
  have power (k : ℕ) : -log (1.001/2^k) = k*log 2 - log 1.001 := by rw [log_div (by norm_num) (by positivity), log_pow]; ring
  have r0 : 0 ≤ log (1.001:ℝ) := log_nonneg (by norm_num)
  have r1 : log (1.001:ℝ) ≤ 0.001 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  by_cases c : 1.001/2^2 ≤ 1 - real x
  · have m : 0.6931 ≤ inner (real x) := by
      refine le_trans ?_ (inner_mono x2 x1)
      unfold inner
      rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num, log_inv, neg_neg]; exact l2.le
    have V : inner (real x) ≤ 1.3864 := by
      have a := log_le_log (by norm_num) c
      have b := power 2
      unfold inner; push_cast at b; linarith
    have R := minus_high (k := 2) (m := 0.6931) (τ := 42) half h1 (by norm_num) c (by norm_num) m (by norm_num) (by norm_num)
    obtain ⟨f1, f2, near⟩ := outer_value R (by norm_num) (by norm_num) (k := 1) (j := 1) (n := 2) (e := 71) (by norm_num)
      (le_trans (by norm_num) m) (V.trans (by norm_num)) (by norm_num) le_rfl (by norm_num) (by norm_num)
    exact ⟨f1, f2, 71, by norm_num, fun _ => le_rfl, near⟩
  · have u24 : 1/2^24 ≤ 1 - real x := by linarith
    obtain ⟨k, k3, k25, lo, hi⟩ := power_next 22 (le_trans (by norm_num) u24) (not_le.mp c)
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hi
    have i2 : (2:ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
    have m : i*0.6931 - 0.001 ≤ inner (real x) := by
      have a := log_le_log (by linarith [show (0:ℝ) < 1/2^24 by norm_num]) hi.le
      have b := power i
      have : (i:ℝ)*0.6931 ≤ i*log 2 := by gcongr
      unfold inner; linarith
    have V : inner (real x) ≤ 16.7 := by
      have a := log_le_log (by norm_num) u24
      rw [one_div, log_inv, log_pow] at a
      unfold inner; push_cast at a; linarith
    have R := minus_high (k := i + 1) (m := i*0.6931 - 0.001) (τ := 26.2) half h1 (by omega) lo (by norm_num; linarith) m (by norm_num) (by
      push_cast; norm_num; linarith)
    obtain ⟨f1, f2, near⟩ := outer_value R (by norm_num) (by norm_num) (k := 0) (j := 5) (n := 5) (e := 71) (by norm_num)
      (le_trans (by norm_num; linarith) m) (V.trans (by norm_num)) le_rfl (by norm_num) le_rfl (by norm_num)
    exact ⟨f1, f2, 71, by norm_num, fun _ => le_rfl, near⟩

/-- The side of the zero, from the bound `low` of a range of inputs. -/
theorem low_side {up : Bool} {g : ℕ} {lo hi s : ℤ} {X : ℝ} (x0 : 0 < X) (x1 : X < 1) (hX : X*2^g = s) (h1 : lo ≤ s) (h2 : s < hi)
    (pos : 0 < low up g lo hi) : (low up g lo hi : ℝ)/(10^10*2^g) ≤ sided up X ∧ cond up (0 < size X) (size X < 0) := by
  have G : (0:ℝ) < 2^g := by positivity
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  have P : (0:ℝ) < low up g lo hi := by exact_mod_cast pos
  have u0 : 0 ≤ (1 - X)*2^g := mul_nonneg (by linarith) G.le
  have q0 : (0:ℝ) < low up g lo hi/(10^10*2^g) := by positivity
  cases up
  · have b : (low false g lo hi : ℝ)/(10^10*2^g) ≤ exp 1*(1 - X) - 1 := by
      rw [div_le_iff₀ (by positivity)]
      have : (s:ℝ) ≤ hi - 1 := by exact_mod_cast (by omega : s ≤ hi - 1)
      rw [← hX] at this
      have a : 2.7182818283*((1 - X)*2^g) ≤ exp 1*((1 - X)*2^g) := by gcongr
      unfold low
      rw [cond_f]
      push_cast
      norm_num at a ⊢; linarith
    have a := (size_far x0 x1).2 (by linarith)
    change _ ≤ -size X ∧ size X < 0
    exact ⟨b.trans a, by linarith⟩
  · have b : (low true g lo hi : ℝ)/(10^10*2^g) ≤ 1 - exp 1*(1 - X) := by
      rw [div_le_iff₀ (by positivity)]
      have : (lo:ℝ) ≤ s := by exact_mod_cast h1
      rw [← hX] at this
      have a : exp 1*((1 - X)*2^g) ≤ 2.7182818286*((1 - X)*2^g) := by gcongr
      unfold low
      rw [cond_t]
      push_cast
      norm_num at a ⊢; linarith
    have a := (size_far x0 x1).1 (by linarith)
    change _ ≤ size X ∧ 0 < size X
    exact ⟨b.trans a, by linarith⟩

/-- What a fitting span says about the errors, for the input `x`. -/
theorem span_value {d : Direct} (fit : d.fits = true) {x : W} (h : 0x3e800000 ≤ x.toNat) (h1 : x.toNat < 0x3f800000) (x4 : 1/4 ≤ real x)
    (top : real x ≤ 1 - 1/2^24) {s : ℤ} (hX : real x*2^d.r.g = s) (lo : d.r.lo ≤ s) (hi : s < d.r.hi) :
    d.r.sound = true ∧ finite (pair x).hi ∧ finite (pair x).lo ∧ cond d.up (0 < size (real x)) (size (real x) < 0) ∧
      |dv (pair x) - size (real x)| ≤ (d.r.rel:ℝ)/2^80*sided d.up (real x) := by
  have G : (0:ℝ) < 2^d.r.g := by positivity
  have x1 : real x < 1 := lt_of_le_of_lt top (by norm_num)
  unfold Direct.fits at fit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨sound, -⟩, -⟩, -⟩, fit⟩ := fit
  obtain ⟨f1, f2, e, e1, e2, near⟩ := direct_value h h1 x4 top
  -- The bound of the span is that of the input.
  obtain ⟨u, hu, eu⟩ : ∃ u : ℕ, 0 < u ∧ e ≤ u ∧ (u:ℤ)*2^32*10^10*2^d.r.g ≤ (d.r.rel : ℤ)*low d.up d.r.g d.r.lo d.r.hi := by
    by_cases c : (13*2^d.r.g : ℤ) ≤ 32*d.r.lo
    · rw [decide_eq_true c, cond_t] at fit
      refine ⟨71, by norm_num, ?_, by exact_mod_cast fit⟩
      have : (13*2^d.r.g : ℝ) ≤ 32*s := by exact_mod_cast c.trans (by omega)
      rw [← hX] at this
      have := e2 (by
        refine le_of_mul_le_mul_right ?_ G
        linarith)
      exact_mod_cast this
    · rw [decide_eq_false c, cond_f] at fit
      exact ⟨110, by norm_num, by exact_mod_cast e1, by exact_mod_cast fit⟩
  obtain ⟨eu, fit⟩ := eu
  have pos : 0 < low d.up d.r.g d.r.lo d.r.hi := by
    by_contra n
    have a : (d.r.rel : ℤ)*low d.up d.r.g d.r.lo d.r.hi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp n)
    have b : (0:ℤ) < (u:ℤ)*2^32*10^10*2^d.r.g := by positivity
    omega
  obtain ⟨far, side⟩ := low_side (by linarith) x1 hX lo hi pos
  refine ⟨sound, f1, f2, side, near.trans ?_⟩
  have fit : (u:ℝ)*2^32*10^10*2^d.r.g ≤ (d.r.rel : ℝ)*low d.up d.r.g d.r.lo d.r.hi := by exact_mod_cast fit
  calc e/2^48 ≤ u/2^48 := by gcongr
    _ ≤ (d.r.rel:ℝ)/2^80*(low d.up d.r.g d.r.lo d.r.hi/(10^10*2^d.r.g)) := by
      rw [← mul_div_mul_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (u:ℝ)*(2^80*(10^10*2^d.r.g)) = u*2^32*10^10*2^d.r.g*2^48 := by ring
        _ ≤ _ := by gcongr
    _ ≤ _ := by gcongr

/-- The sign and the magnitude together. -/
theorem sided_rounds {up : Bool} {X : ℝ} {y : W} (side : cond up (0 < size X) (size X < 0))
    (sgn : cond up (y.toNat < 2^31) (2^31 ≤ y.toNat)) (N : Nearest (sided up X) (y &&& 0x7fffffff#32)) : Rounds (size X) y := by
  cases up
  · exact .inr ⟨side, sgn, N⟩
  · refine .inl ⟨side, ?_⟩
    have e : y &&& 0x7fffffff#32 = y := by
      apply BitVec.eq_of_toNat_eq
      rw [AsIf.MathCore.mag_eq]; exact Nat.mod_eq_of_lt sgn
    rwa [e] at N

/-- One input, computed on its own. -/
theorem point_rounds {up : Bool} {c c' g : ℕ} {s : ℤ} {x : W} (x0 : 0 < real x) (x1 : real x < 1)
    (side : cond up (0 < size (real x)) (size (real x) < 0)) (hX : real x*2^g = s) (w : AsIf.Exp.wordOf g s = x) (ordinary : x ∉ hardWords)
    (ok : pointOk (sizeOne up c c') hardWords (magF up) g s = true) : Rounds (size (real x)) (outcome x) := by
  rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
  have ok := ok.resolve_left (fun c => ordinary (List.contains_iff_mem.mp c))
  rw [magF, outcomeF_eq, Bool.and_eq_true] at ok
  refine sided_rounds side ?_ (point_nearest (size_makes up 1 14 c c') (y := outcome x &&& 0x7fffffff#32)
    (by rw [AsIf.MathCore.mag_eq]; exact ok.2) hX ⟨x0, x1⟩)
  have := ok.1
  cases up
  · rw [cond_f, Nat.ble_eq] at this; exact this
  · rw [cond_t, Nat.blt_eq] at this; exact this

/-- **`1/4 ≤ x < 1`**, outside the table. -/
theorem direct_rounds {x : W} (h : 0x3e800000 ≤ x.toNat) (h1 : x.toNat < 0x3f800000) (ordinary : x ∉ hardWords) :
    Rounds (size (real x)) (outcome x) := by
  have m : x.toNat % 2^31 = x.toNat := by omega
  have x4 : 1/4 ≤ real x := (le_of_eq ((real_const (q := 1/4) (by decide +kernel)).trans (by push_cast; norm_num)).symm).trans
    (code_le (x := 0x3e800000#32) (by decide) (by omega) h)
  have top : real x ≤ 1 - 1/2^24 := (code_le (c := 0x3f7fffff#32) (by omega) (by decide) (by change _ ≤ 0x3f7fffff; omega)).trans
    (le_of_eq ((real_const (q := 1 - 1/2^24) (by decide +kernel)).trans (by push_cast; norm_num)))
  have x0 : 0 < real x := by linarith
  have x1 : real x < 1 := lt_of_le_of_lt top (by norm_num)
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  rw [m] at hg hs
  have sp : s = ((2^23 + x.toNat % 2^23 : ℕ) : ℤ) := by omega
  obtain ⟨r, mem, rg, rlo, rhi⟩ := coverOk_sound (s := s) direct_cover h h1 (by omega : g = 150 - x.toNat/2^23) (by rw [cond_f]; exact sp)
  rcases mem_spans mem with mem | mem
  · obtain ⟨d, md, rfl⟩ := mem
    obtain ⟨⟨l, swept⟩, points⟩ := all_directs d md
    subst rg
    obtain ⟨sound, f1, f2, side, near⟩ := span_value (List.all_eq_true.mp directs_fit d md) h h1 x4 top hX rlo rhi
    by_cases sk : (s - d.r.lo).toNat ∈ d.r.skip
    · exact point_rounds x0 x1 side hX w ordinary (of_pointRange points sk rlo rhi)
    obtain ⟨V0, far⟩ := span_far (size_makes d.up d.r.n l d.c d.c') sound swept rlo rhi sk hX ⟨x0, x1⟩
    have rel : (d.r.rel:ℝ)/2^80 ≤ 1/2 := by
      simp only [AsIf.Sigmoid1.Span.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
      have : (d.r.rel:ℝ) ≤ 2^53 := by exact_mod_cast sound.1.1.2
      rw [div_le_iff₀ (by positivity)]; exact this.trans (by norm_num)
    have small : (d.r.rel:ℝ)/2^80*sided d.up (real x) ≤ 1/2*sided d.up (real x) := by gcongr
    have near' := abs_le.mp near
    cases up : d.up
    · rw [up] at near small V0 far near' side
      have neg : dv (pair x) < 0 := by
        change _ ≤ 1/2*(-size (real x)) at small
        change 0 < -size (real x) at V0
        linarith [near'.2]
      obtain ⟨sgn, N⟩ := negative_sum f1 f2 neg
      refine sided_rounds (up := false) side sgn (nearest_of_far N ?_ far)
      change |-dv (pair x) - -size (real x)| ≤ _
      rwa [show -dv (pair x) - -size (real x) = -(dv (pair x) - size (real x)) by ring, abs_neg]
    · rw [up] at near small V0 far near' side
      have pos : 0 < dv (pair x) := by
        change _ ≤ 1/2*size (real x) at small
        change 0 < size (real x) at V0
        linarith [near'.1]
      have N := (nearest_sum f1 f2 pos.ne').resolve_right (fun n => absurd n.1 (not_lt.mpr pos.le))
      exact .inl ⟨side, nearest_of_far N.2 near far⟩
  · obtain ⟨b, mb, rfl⟩ := mem
    have rg : 24 = g := rg
    have rlo : (b.lo : ℤ) ≤ s := rlo
    have rhi : s < (b.hi : ℤ) := rhi
    subst rg
    have fit := List.all_eq_true.mp closes_fit b mb
    unfold Close.fits at fit
    rw [Bool.and_eq_true, decide_eq_true_eq] at fit
    have p := all_closes b mb
    unfold Close.part at p
    have p : AsIf.Sigmoid1.pointRange (sizeOne b.up b.c b.c') hardWords (magF b.up) 24 b.lo b.hi (List.range (b.hi - b.lo)) 0
        (List.range (b.hi - b.lo)).length = true := by rw [List.length_range]; exact p
    exact point_rounds x0 x1 (low_side x0 x1 hX rlo rhi fit.1).2 hX w ordinary
      (of_pointRange p (List.mem_range.mpr (by omega)) rlo rhi)

/-! ### The table -/

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) (x0 : 0 < real x) (x1 : real x < 1) : Rounds (size (real x)) (as_if_cloglogf_cr x) := by
  have ok := List.all_eq_true.mp entries_ok x h
  have hy : (as_if_cloglogf_cr x &&& 0x7fffffff#32).toNat = (as_if_cloglogf_cr x).toNat % 2^31 := AsIf.MathCore.mag_eq _
  rw [← hy] at ok
  generalize as_if_cloglogf_cr x = y at *
  simp only [Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨p0, p1⟩, ok⟩ := ok
  by_cases c : x.toNat < 0x3e800000
  · rw [Nat.blt_eq.mpr c, cond_t, Bool.and_eq_true, Nat.blt_eq] at ok
    obtain ⟨sgn, ok⟩ := ok
    have x4 := (quarter c).le
    refine .inr ⟨size_neg x0 x4, sgn.le, ?_⟩
    unfold Logit.Job.backIs at ok
    rw [Bool.and_eq_true] at ok
    have a1 := (edge_real inv_makes ok.1).2 rfl
    have a2 := (edge_real inv_makes ok.2).1 rfl
    have vx : (((val x).toNat : ℕ) : ℝ)/2^149 = real x := by
      have : 0 ≤ val x := (val_code x).2.1 (by omega)
      unfold real
      congr 1
      have e : (((val x).toNat : ℕ) : ℤ) = val x := Int.toNat_of_nonneg this
      exact_mod_cast congrArg (Int.cast (R := ℝ)) e
    rw [vx] at a1 a2
    have code : 0 < (y &&& 0x7fffffff#32).toNat ∧ (y &&& 0x7fffffff#32).toNat ≤ 0x7f800000 := by
      have b := ok.1
      unfold Logit.Job.edgeAt at b
      simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at b
      have := b.1.1
      have := b.1.2
      omega
    have S := cloglog_pos (-cut (y &&& 0x7fffffff#32).toNat)
    have S' := cloglog_pos (-cut ((y &&& 0x7fffffff#32).toNat - 1))
    refine between inverse x0 x4 code.1 code.2 rfl ?_ ?_
    · push_cast at a2; norm_num at a2 ⊢; linarith
    · push_cast at a1; norm_num at a1 ⊢; linarith
  · rw [show Nat.blt x.toNat 0x3e800000 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact c, cond_f, Bool.and_eq_true] at ok
    obtain ⟨sgn, ok⟩ := ok
    unfold AsIf.Sigmoid1.hardOk at ok
    extract_lets g m s at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
    have hX := word_real ok.1.2 ok.1.1
    have N := point_nearest (size_makes _ 1 14 _ _) ok.2 hX ⟨x0, x1⟩
    have e1 := exp_one_gt_d9
    have e2 := exp_one_lt_d9
    cases d : Nat.ble (zeroAt - 2^23 + 0x3f000000) x.toNat
    · rw [d] at N sgn
      rw [cond_f, Nat.blt_eq] at sgn
      have d : x.toNat ≤ 0x3f21d2a7 := by
        by_contra n
        rw [Nat.ble_eq_true_of_le (show zeroAt - 2^23 + 0x3f000000 ≤ x.toNat by unfold zeroAt; omega)] at d
        exact absurd d (by decide)
      have a := (code_le (c := 0x3f21d2a7#32) (by omega) (by decide) d).trans
        (le_of_eq (real_const (q := 10605223/2^24) (by decide +kernel)))
      have b : 2.7182818283*(1 - real x) ≤ exp 1*(1 - real x) := mul_le_mul_of_nonneg_right e1.le (by linarith)
      have far := (size_far x0 x1).2 (by push_cast at a; norm_num at a b ⊢; linarith)
      refine sided_rounds (up := false) (show size (real x) < 0 from ?_) (show 2^31 ≤ y.toNat from sgn.le) N
      push_cast at a; norm_num at a b far ⊢; linarith
    · rw [d] at N sgn
      rw [cond_t, Nat.blt_eq] at sgn
      have d : 0x3f21d2a8 ≤ x.toNat := le_trans (by decide) (Nat.le_of_ble_eq_true d)
      have a := (le_of_eq (real_const (q := 10605224/2^24) (by decide +kernel)).symm).trans (code_le (x := 0x3f21d2a8#32) (by decide) (by omega) d)
      have b : exp 1*(1 - real x) ≤ 2.7182818286*(1 - real x) := mul_le_mul_of_nonneg_right e2.le (by linarith)
      have far := (size_far x0 x1).1 (by push_cast at a; norm_num at a b ⊢; linarith)
      refine sided_rounds (up := true) (show 0 < size (real x) from ?_) (show y.toNat < 2^31 from sgn) N
      push_cast at a; norm_num at a b far ⊢; linarith

end AsIfReal.Cloglog

namespace AsIfReal
open AsIf AsIf.Cloglog AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1

set_option maxRecDepth 10000

/-- **`as_if_cloglogf_cr` is correctly rounded.** For every finite `x` with `0 < x < 1`, subnormals included, the result is the binary32 number
nearest to `log(-log(1 - x))`, ties to even, with the sign of the exact value. -/
theorem cloglogf_correct {x : BitVec 32} (fx : finite x) (x0 : 0 < real x) (x1 : real x < 1) :
    Rounds (log (-log (1 - real x))) (as_if_cloglogf_cr x) := by
  change Rounds (AsIfReal.Cloglog.size (real x)) _
  have T : (0:ℝ) < 2^149 := by positivity
  have s := (AsIfReal.Softsign.real_sign x).1 x0
  have rx := AsIfReal.Invsoftplus.real_value s
  have p0 : 0 < x.toNat := by
    by_contra n
    rw [show x.toNat = 0 by omega, show value F.n 0 = 0 by decide +kernel] at rx
    simp at rx; linarith
  have p1 : x.toNat < 0x3f800000 := by
    by_contra n
    have := AsIfReal.Logit.code_le (x := 0x3f800000#32) (c := x) (by decide) s (not_lt.mp n)
    rw [AsIfReal.Sigmoid1.real_const (w := 0x3f800000#32) (q := 1) (by decide +kernel), Rat.cast_one] at this
    linarith
  by_cases hard : x ∈ hardWords
  · exact AsIfReal.Cloglog.hard_rounds hard x0 x1
  rw [unfolded, of_ordinary p0 p1 hard]
  by_cases q : x.toNat < 0x3e800000
  · exact AsIfReal.Cloglog.low_rounds fx x0 q hard
  · exact AsIfReal.Cloglog.direct_rounds (by omega) p1 hard

/-- The other inputs: zeros of both signs give `-inf`, 1 gives `+inf`, all other numbers and the infinities give the NaN `0x7fc00000`, and a
NaN gives a NaN. -/
theorem cloglogf_special : as_if_cloglogf_cr 0#32 = 0xff800000#32 ∧ as_if_cloglogf_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_cloglogf_cr 0x3f800000#32 = 0x7f800000#32 ∧
    (∀ x : BitVec 32, 0x3f800000 < x.toNat → x.toNat ≤ 0x7f800000 → as_if_cloglogf_cr x = 0x7fc00000#32) ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_cloglogf_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_cloglogf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun x h => ?_⟩
  · rw [unfolded]
    exact of_outside (by omega) (by omega) (.inr h1) _
  · rw [unfolded]
    exact of_outside (by omega) (by omega) (.inl h1.le) _
  · rw [unfolded, of_nan h]
    exact Hypot1.nan_add h

end AsIfReal
