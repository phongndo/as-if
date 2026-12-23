import AsIf.MathCore.TgammaPoly
import AsIfReal.BesselITight
import AsIfReal.SoftplusTools
import AsIfReal.GammaRef

/-!
The rounding errors of `asif_tgamma_25_df`. The checks are in `AsIf/MathCore/TgammaPoly.lean`.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT.Lane Softsign AsIfReal.Erf
open AsIfReal.BesselI (size_cast word_cast rat_le fit_ok fit_mono)
open AsIf.BesselI (wordRat size)
open AsIfReal.Softplus (Rel)

set_option maxRecDepth 10000

/-- The argument `t` of the code for the number `τ`. -/
structure Arg (μ δ η : ℚ) (t : DF) (τ : ℝ) : Prop where
  ok : Ok t
  near : |dv t - τ| ≤ (η:ℝ)/2^48
  range : |τ - μ| ≤ δ
  δ0 : 0 ≤ δ
  η0 : 0 ≤ η

/-- The bound of the argument in the checks. -/
noncomputable def top (μ δ η : ℚ) : ℝ := (|(μ:ℝ)| + δ + (η:ℝ)/2^48)*(1+1/2^20)

variable {μ δ η : ℚ} {t : DF} {τ : ℝ}

theorem Arg.size (a : Arg μ δ η t τ) : |dv t| ≤ top μ δ η ∧ |real t.hi| ≤ top μ δ η ∧ |real t.lo| ≤ 1/2^24*top μ δ η ∧ 0 ≤ top μ δ η := by
  have h1 := abs_add_le (dv t - τ) (τ - μ)
  have h2 := abs_add_le (dv t - τ + (τ - μ)) μ
  rw [show dv t - τ + (τ - μ) + μ = dv t by ring] at h2
  have n := a.near
  have r := a.range
  have p := parts_of a.ok
  have s := a.ok.small
  have d0 := abs_nonneg (dv t)
  unfold top
  have b : |dv t| ≤ |(μ:ℝ)| + δ + (η:ℝ)/2^48 := by linarith
  generalize |(μ:ℝ)| + δ + (η:ℝ)/2^48 = Y at *
  have Y0 := d0.trans b
  have hi : |real t.hi| ≤ Y*(1+1/2^20) := by
    refine p.1.trans ?_
    rw [mul_comm]
    exact mul_le_mul b (by norm_num) (by norm_num) Y0
  refine ⟨?_, hi, ?_, by positivity⟩
  · nlinarith
  · norm_num [-abs_nonneg] at *; linarith

/-- What is known about a partial sum `P`. -/
structure Partial (n : Sums) (P : ℝ) : Prop where
  mid : |P - n.m| ≤ (n.r:ℝ)

theorem Partial.size {n : Sums} {P : ℝ} (h : Partial n P) : |P| ≤ |(n.m:ℝ)| + n.r := by
  linarith [abs_sub_abs_le_abs_sub P (n.m:ℝ), h.mid]

/-- The next partial sum. -/
theorem partial_step (a : Arg μ δ η t τ) {n : Sums} {P : ℝ} (h : Partial n P) (c : ℝ) :
    |c + τ*P - (c + μ*n.m)| ≤ |(μ:ℝ)| * n.r + δ*(|(n.m:ℝ)| + n.r) := by
  have e := abs_add_le (μ*(P - n.m)) ((τ - μ)*P)
  rw [show (μ:ℝ)*(P - n.m) + (τ - μ)*P = c + τ*P - (c + μ*n.m) by ring] at e
  exact e.trans (add_le_add (mul_le_abs le_rfl h.mid) (mul_le_abs a.range h.size))

theorem wordStep_near (a : Arg μ δ η t τ) {n : Sums} {P : ℝ} {x c : W} (h : Partial n P) (fx : finite x)
    (hE : |real x - P| ≤ (n.E:ℝ)/2^48) (ok : (wordStep μ δ η n c).1 = true) :
    Partial (wordStep μ δ η n c).2 (real c + τ*P) ∧ finite (fmaf x t.hi c) ∧
      |real (fmaf x t.hi c) - (real c + τ*P)| ≤ ((wordStep μ δ η n c).2.E:ℝ)/2^48 ∧
      |real (fmaf x t.hi c)| ≤ ((wordStep μ δ η n c).2.A:ℝ) := by
  obtain ⟨t1, t2, t3, t4⟩ := a.size
  simp only [wordStep, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
  obtain ⟨fc, small⟩ := ok
  have small := rat_le small
  have mid := partial_step a h (real c)
  push_cast [size_cast, word_cast] at small ⊢
  rw [← show top μ δ η = (|(μ:ℝ)| + δ + (η:ℝ)/2^48)*(1+1/2^20) from rfl] at *
  have Ps := h.size
  generalize top μ δ η = Q at *
  -- the product
  have pr : |real x*real t.hi - τ*P| ≤ (n.E*Q + (|(n.m:ℝ)| + n.r)*(η + (1+1/2^9)*2^24*Q))/2^48 := by
    have e1 := mul_le_abs hE t2
    have d : |real t.hi - τ| ≤ (η + (1+1/2^9)*2^24*Q)/2^48 := by
      have k := abs_add_le (dv t - τ) (-real t.lo)
      rw [abs_neg, show dv t - τ + -real t.lo = real t.hi - τ by unfold dv; ring] at k
      have := a.near
      rw [show (η + (1+1/2^9)*2^24*Q)/2^48 = (η:ℝ)/2^48 + (1+1/2^9)/2^24*Q by ring]
      norm_num [-abs_nonneg] at *; linarith
    have e2 := mul_le_abs Ps d
    have k := abs_add_le ((real x - P)*real t.hi) (P*(real t.hi - τ))
    rw [show (real x - P)*real t.hi + P*(real t.hi - τ) = real x*real t.hi - τ*P by ring] at k
    refine k.trans ((add_le_add e1 e2).trans (le_of_eq (by ring)))
  generalize n.E*Q + (|(n.m:ℝ)| + n.r)*(η + (1+1/2^9)*2^24*Q) = p at *
  have big : |real x*real t.hi + real c| ≤ |real c + μ*n.m| + (|(μ:ℝ)| * n.r + δ*(|(n.m:ℝ)| + n.r)) + p/2^48 := by
    have k1 := abs_add_le (real x*real t.hi - τ*P) (real c + τ*P - (real c + μ*n.m))
    have k2 := abs_add_le (real x*real t.hi - τ*P + (real c + τ*P - (real c + μ*n.m))) (real c + μ*n.m)
    rw [show real x*real t.hi - τ*P + (real c + τ*P - (real c + μ*n.m)) + (real c + μ*n.m) = real x*real t.hi + real c by ring] at k2
    linarith
  generalize |real c + μ*n.m| + (|(μ:ℝ)| * n.r + δ*(|(n.m:ℝ)| + n.r)) + p/2^48 = X at *
  obtain ⟨f, e⟩ := fma_real fx a.ok.hi fc (big.trans (small.trans (by norm_num)))
  have X0 := (abs_nonneg _).trans big
  have e' : |real (fmaf x t.hi c) - (real x*real t.hi + real c)| ≤ (1+1/2^20)/2^24*X + 1/2^140 := by
    refine e.trans (add_le_add ?_ (by norm_num))
    exact mul_le_mul (by norm_num) big (abs_nonneg _) (by positivity)
  refine ⟨⟨?_⟩, f, ?_, ?_⟩
  · push_cast [size_cast, word_cast]; exact mid
  · have k := abs_add_le (real (fmaf x t.hi c) - (real x*real t.hi + real c)) (real x*real t.hi - τ*P)
    rw [show real (fmaf x t.hi c) - (real x*real t.hi + real c) + (real x*real t.hi - τ*P) = real (fmaf x t.hi c) - (real c + τ*P) by ring] at k
    refine k.trans ((add_le_add e' pr).trans ?_)
    rw [show (p + (1+1/2^20)*2^24*X + 1/2^90)/2^48 = p/2^48 + (1+1/2^20)/2^24*X + 1/2^138 by ring]
    norm_num; linarith
  · have k := abs_add_le (real (fmaf x t.hi c) - (real x*real t.hi + real c)) (real x*real t.hi + real c)
    rw [sub_add_cancel] at k
    norm_num [-abs_nonneg] at *; linarith

theorem pairStep_near (a : Arg μ δ η t τ) {n : Sums} {P : ℝ} {x c : DF} (h : Partial n P) (fx : Fit (n.A:ℝ) x)
    (hE : |dv x - P| ≤ (n.E:ℝ)/2^48) (ok : (pairStep μ δ η n c).1 = true) :
    Partial (pairStep μ δ η n c).2 (dv c + τ*P) ∧ Fit ((pairStep μ δ η n c).2.A:ℝ) (asif_df_add (asif_df_mul x t) c) ∧
      |dv (asif_df_add (asif_df_mul x t) c) - (dv c + τ*P)| ≤ ((pairStep μ δ η n c).2.E:ℝ)/2^48 ∧
      ((pairStep μ δ η n c).2.norm = true → Ok (asif_df_add (asif_df_mul x t) c)) := by
  obtain ⟨t1, t2, t3, t4⟩ := a.size
  have ft : Fit (top μ δ η) t := fit_mono (fit_ok a.ok) t2
  have mid := partial_step a h (dv c)
  have Ps := h.size
  simp only [pairStep] at ok ⊢
  -- the three numbers of the step
  obtain ⟨p, hp⟩ : ∃ p, n.E*((size μ + δ + η/2^48)*(1+1/2^20)) + (size n.m + n.r)*η +
    (6+1/2^4)*(n.A*((size μ + δ + η/2^48)*(1+1/2^20))) = p := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, n.A*((size μ + δ + η/2^48)*(1+1/2^20))*(1+1/2^19) = B := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, size (wordRat c.lo) + (1+1/2^9)/2^24*B = L := ⟨_, rfl⟩
  rw [hp, hB, hL] at ok ⊢
  have hp := congrArg (fun q : ℚ => (q:ℝ)) hp
  have hB := congrArg (fun q : ℚ => (q:ℝ)) hB
  have hL := congrArg (fun q : ℚ => (q:ℝ)) hL
  push_cast [size_cast, word_cast] at hp hB hL
  rw [← show top μ δ η = (|(μ:ℝ)| + δ + (η:ℝ)/2^48)*(1+1/2^20) from rfl] at hp hB
  -- the checks that both branches make
  have pre : Erf.wordsOk c = true ∧ 1/2^60 ≤ (n.A:ℝ)*top μ δ η ∧ (n.A:ℝ)*top μ δ η ≤ 2^20 ∧ |real c.hi| ≤ 2 := by
    have q : (Erf.wordsOk c && decide (1/2^60 ≤ n.A*((size μ + δ + η/2^48)*(1+1/2^20))) &&
        decide (n.A*((size μ + δ + η/2^48)*(1+1/2^20)) ≤ 2^20) && decide (size (wordRat c.hi) ≤ 2)) = true := by
      cases d : decide (L ≤ 1/2^12*(size (wordRat c.hi + wordRat c.lo + μ*n.m) -
        (size μ*n.r + δ*(size n.m + n.r) + L + p/2^48))) <;> rw [d] at ok <;> exact ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q
    obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := q
    have q2 := rat_le q2
    have q3 := rat_le q3
    have q4 := rat_le q4
    push_cast [size_cast, word_cast] at q2 q3 q4
    exact ⟨q1, q2, q3, q4⟩
  obtain ⟨wc, x0, x1, ch⟩ := pre
  have cok : Ok c := by
    simp only [Erf.wordsOk, Bool.and_eq_true, decide_eq_true_eq] at wc
    exact ⟨wc.1.1, wc.1.2, natAbs_real wc.2⟩
  obtain ⟨G, g⟩ := mul_fit fx ft x0 (x1.trans (by norm_num))
  rw [hB] at G
  have B0 : 0 ≤ (B:ℝ) := (abs_nonneg _).trans G.big
  have B1 : (B:ℝ) ≤ 2^21 := by rw [← hB]; nlinarith
  have hp : |dv (asif_df_mul x t) - τ*P| ≤ (p:ℝ)/2^48 := by
    have e1 := mul_le_abs hE t1
    have e2 := mul_le_abs Ps a.near
    have k1 := abs_add_le (dv (asif_df_mul x t) - dv x*dv t) ((dv x - P)*dv t)
    have k2 := abs_add_le (dv (asif_df_mul x t) - dv x*dv t + (dv x - P)*dv t) (P*(dv t - τ))
    rw [show dv (asif_df_mul x t) - dv x*dv t + (dv x - P)*dv t + P*(dv t - τ) = dv (asif_df_mul x t) - τ*P by ring] at k2
    rw [← hp, show (n.E*top μ δ η + (|(n.m:ℝ)| + n.r)*η + (6+1/2^4)*(n.A*top μ δ η))/2^48 = (6+1/2^4)/2^48*(n.A*top μ δ η) +
      n.E/2^48*top μ δ η + (|(n.m:ℝ)| + n.r)*((η:ℝ)/2^48) by ring]
    linarith
  generalize asif_df_mul x t = y at *
  have dc : dv c = real c.hi + real c.lo := rfl
  have dy : dv y = real y.hi + real y.lo := rfl
  have rm : (((wordRat c.hi + wordRat c.lo + μ*n.m : ℚ)) : ℝ) = dv c + μ*n.m := by push_cast [word_cast]; rw [dc]
  have rr : ((size μ*n.r + δ*(size n.m + n.r) : ℚ) : ℝ) = |(μ:ℝ)| * n.r + δ*(|(n.m:ℝ)| + n.r) := by push_cast [size_cast]; ring
  generalize wordRat c.hi + wordRat c.lo + μ*n.m = m at *
  generalize size μ*n.r + δ*(size n.m + n.r) = r at *
  rw [← rm, ← rr] at mid
  cases d : decide (L ≤ 1/2^12*(size m - (r + L + p/2^48))) with
  | false =>
    simp only [Bool.cond_false]
    have gc : Fit |real c.hi| c := fit_ok cok
    obtain ⟨F, e⟩ := add_fit G gc (by rw [← hB]; nlinarith [abs_nonneg (real c.hi)]) (by nlinarith)
    refine ⟨⟨mid⟩, ?_, ?_, fun h => absurd h (by simp)⟩
    · push_cast [size_cast, word_cast]; exact F
    · have k := abs_add_le (dv (asif_df_add y c) - (dv y + dv c)) (dv y - τ*P)
      rw [show dv (asif_df_add y c) - (dv y + dv c) + (dv y - τ*P) = dv (asif_df_add y c) - (dv c + τ*P) by ring] at k
      push_cast [size_cast, word_cast]
      rw [show ((p:ℝ) + (3+1/2^6)*(B + |real c.hi|))/2^48 = (3+1/2^6)/2^48*(B + |real c.hi|) + p/2^48 by ring]
      linarith
  | true =>
    simp only [Bool.cond_true]
    have sm := rat_le (of_decide_eq_true d)
    push_cast [size_cast] at sm ⊢
    obtain ⟨w, hw⟩ : ∃ w, (r:ℝ) + L + p/2^48 = w := ⟨_, rfl⟩
    rw [hw] at sm ⊢
    have lows : |real y.lo| + |real c.lo| ≤ L := by linarith [G.small]
    have l1 := abs_le.mp ((abs_add_le (real y.lo) (real c.lo)).trans lows)
    have p1 := abs_le.mp hp
    have m1 := abs_le.mp mid
    obtain ⟨H, hH⟩ : ∃ H, H = real y.hi + real c.hi := ⟨_, rfl⟩
    have dist : |H - m| ≤ w := by
      rw [abs_le, ← hw, hH]; constructor <;> linarith [l1.1, l1.2, p1.1, p1.2, m1.1, m1.2]
    have up : |H| ≤ |(m:ℝ)| + w := by linarith [abs_sub_abs_le_abs_sub H (m:ℝ)]
    have dn : |(m:ℝ)| - w ≤ |H| := by rw [abs_sub_comm] at dist; linarith [abs_sub_abs_le_abs_sub (m:ℝ) H]
    obtain ⟨o, s⟩ := Asin.df_add_real (r := y) (s := c) G.hi G.lo cok.hi cok.lo lows (by
      rw [← hH]; exact sm.trans (mul_le_mul_of_nonneg_left dn (by norm_num))) (by linarith [G.big, show (2:ℝ)^21 + 2 ≤ 2^90 by norm_num])
    rw [← hH] at s
    have s : |dv (asif_df_add y c) - (dv y + dv c)| ≤ (1+1/2^10)*(2*(|(m:ℝ)| + w) + L*2^24)/2^48 := by
      refine s.trans ?_
      rw [show 1/2^24*(1+1/2^10)*(2/2^24 * |H| + L) = (1+1/2^10)*(2 * |H| + L*2^24)/2^48 by ring]
      gcongr
    have v : |dv (asif_df_add y c) - (dv c + τ*P)| ≤ (p + (1+1/2^10)*(2*(|(m:ℝ)| + w) + L*2^24))/2^48 := by
      have k := abs_add_le (dv (asif_df_add y c) - (dv y + dv c)) (dv y - τ*P)
      rw [show dv (asif_df_add y c) - (dv y + dv c) + (dv y - τ*P) = dv (asif_df_add y c) - (dv c + τ*P) by ring] at k
      rw [add_div]; linarith
    refine ⟨⟨mid⟩, fit_mono (fit_ok o) ?_, v, fun _ => o⟩
    have k := (parts_of o).1
    generalize (p:ℝ) + (1+1/2^10)*(2*(|(m:ℝ)| + w) + L*2^24) = E at *
    have p0 : 0 ≤ (p:ℝ)/2^48 := (abs_nonneg _).trans hp
    have L0 : 0 ≤ (L:ℝ) := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans lows
    have b : |dv (asif_df_add y c)| ≤ |(m:ℝ)| + w + E/2^48 := by
      have a1 := abs_add_le (dv (asif_df_add y c) - (dv c + τ*P)) (dv c + τ*P - m)
      have a2 := abs_add_le (dv (asif_df_add y c) - (dv c + τ*P) + (dv c + τ*P - m)) m
      rw [show dv (asif_df_add y c) - (dv c + τ*P) + (dv c + τ*P - m) + m = dv (asif_df_add y c) by ring] at a2
      linarith
    have b0 := (abs_nonneg _).trans b
    calc _ ≤ (1+1/2^23) * |dv (asif_df_add y c)| := k
      _ ≤ (1+1/2^23)*(|(m:ℝ)| + w + E/2^48) := by gcongr
      _ ≤ _ := by rw [mul_comm]; gcongr <;> norm_num

/-! ### The whole polynomial -/

theorem wordRun_near (a : Arg μ δ η t τ) (l : List W) {n : Bool × Sums} {P : ℝ} {x : W} (h : Partial n.2 P) (fx : finite x)
    (hE : |real x - P| ≤ (n.2.E:ℝ)/2^48) (hA : |real x| ≤ (n.2.A:ℝ)) (ok : (wordRun μ δ η l n).1 = true) :
    n.1 = true ∧ Partial (wordRun μ δ η l n).2 (l.foldl (fun P c => real c + τ*P) P) ∧ finite (words t.hi l x) ∧
      |real (words t.hi l x) - l.foldl (fun P c => real c + τ*P) P| ≤ ((wordRun μ δ η l n).2.E:ℝ)/2^48 ∧
      |real (words t.hi l x)| ≤ ((wordRun μ δ η l n).2.A:ℝ) := by
  induction l generalizing n P x with
  | nil => exact ⟨ok, h, fx, hE, hA⟩
  | cons c l ih =>
    simp only [wordRun, words, List.foldl_cons] at ok ih ⊢
    -- the first step passed because the last one did
    have first : (n.1 && (wordStep μ δ η n.2 c).1) = true := by
      have mono (l : List W) (n : Bool × Sums) (ok : (l.foldl (fun n c => (n.1 && (wordStep μ δ η n.2 c).1, (wordStep μ δ η n.2 c).2)) n).1 = true) : n.1 = true := by
        induction l generalizing n with
        | nil => exact ok
        | cons c l ih => have := ih _ ok; exact (Bool.and_eq_true _ _ ▸ this : _ ∧ _).1
      exact mono l _ ok
    rw [Bool.and_eq_true] at first
    obtain ⟨s1, s2, s3, s4⟩ := wordStep_near a h fx hE first.2
    exact ⟨first.1, (ih (n := (n.1 && (wordStep μ δ η n.2 c).1, (wordStep μ δ η n.2 c).2)) s1 s2 s3 s4 ok).2⟩

theorem pairRun_near (a : Arg μ δ η t τ) (l : List DF) {n : Bool × Sums} {P : ℝ} {x : DF} (h : Partial n.2 P) (fx : Fit (n.2.A:ℝ) x)
    (hE : |dv x - P| ≤ (n.2.E:ℝ)/2^48) (hN : n.2.norm = true → Ok x) (ok : (pairRun μ δ η l n).1 = true) :
    n.1 = true ∧ Partial (pairRun μ δ η l n).2 (l.foldl (fun P c => dv c + τ*P) P) ∧ Fit ((pairRun μ δ η l n).2.A:ℝ) (pairs t l x) ∧
      |dv (pairs t l x) - l.foldl (fun P c => dv c + τ*P) P| ≤ ((pairRun μ δ η l n).2.E:ℝ)/2^48 ∧
      ((pairRun μ δ η l n).2.norm = true → Ok (pairs t l x)) := by
  induction l generalizing n P x with
  | nil => exact ⟨ok, h, fx, hE, hN⟩
  | cons c l ih =>
    simp only [pairRun, pairs, List.foldl_cons] at ok ih ⊢
    have first : (n.1 && (pairStep μ δ η n.2 c).1) = true := by
      have mono (l : List DF) (n : Bool × Sums) (ok : (l.foldl (fun n c => (n.1 && (pairStep μ δ η n.2 c).1, (pairStep μ δ η n.2 c).2)) n).1 = true) : n.1 = true := by
        induction l generalizing n with
        | nil => exact ok
        | cons c l ih => have := ih _ ok; exact (Bool.and_eq_true _ _ ▸ this : _ ∧ _).1
      exact mono l _ ok
    rw [Bool.and_eq_true] at first
    obtain ⟨s1, s2, s3, s4⟩ := pairStep_near a h fx hE first.2
    exact ⟨first.1, (ih (n := (n.1 && (pairStep μ δ η n.2 c).1, (pairStep μ δ η n.2 c).2)) s1 s2 s3 s4 ok).2⟩

theorem ev_scale (K : ℤ) (l : List ℤ) (x : ℝ) : GammaPoly.ev (l.map (· * K)) x = K*GammaPoly.ev l x := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, GammaPoly.ev, ih]; push_cast; ring

/-- The exact Horner scheme is the polynomial `P`. -/
theorem fold_eq (τ : ℝ) : lowT.foldl (fun P c => dv c + τ*P) (highT.foldl (fun P c => real c + τ*P) (real 0x345ae57d#32)) =
    GammaPoly.P τ := by
  have e := ev_scale (2^49) AsIf.GammaPoly.polyP τ
  obtain ⟨l, hl⟩ : ∃ l, AsIf.GammaPoly.polyP.map (· * 2^49) = l := ⟨_, rfl⟩
  rw [hl] at e
  have e : GammaPoly.P τ = GammaPoly.ev l τ/2^149 := by
    rw [e]; unfold GammaPoly.P; push_cast; ring
  rw [e, ← hl, AsIf.GammaPoly.polyP_words]
  simp only [highT, lowT, List.foldl_cons, List.foldl_nil, GammaPoly.ev, dv, real]
  push_cast
  ring

/-- **The errors of `asif_tgamma_25_df`.** -/
theorem poly_near {ε : ℚ} (a : Arg μ δ η t τ) (ok : polyOk μ δ η ε = true) (range : τ ∈ Set.Icc (-1/2:ℝ) (1/2)) (big : 2 ≤ ε) (small : ε ≤ 2^10) :
    Rel (asif_tgamma_25_df t) (Gamma (5/2+τ)) (ε + 7/100) := by
  simp only [polyOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ok, norm⟩, _⟩, _⟩, _⟩, _⟩, rel⟩, half⟩, _⟩, _⟩ := ok
  have fz : finite 0#32 := by unfold finite; decide
  have z : real 0#32 = 0 := by unfold real; rw [show val 0#32 = 0 by decide +kernel]; simp
  -- the word for `t^16`
  have p0 : Partial start.2 (real 0x345ae57d#32) := ⟨by simp [start, word_cast]⟩
  have s0 : |real 0x345ae57d#32| ≤ 1/2^20 := by
    rw [← word_cast, ← size_cast]
    have : size (wordRat 0x345ae57d#32) ≤ 1/2^20 := by decide +kernel
    have := rat_le this
    push_cast at this
    exact this
  -- both runs passed
  have mono (l : List DF) (n : Bool × Sums) (ok : (pairRun μ δ η l n).1 = true) : n.1 = true := by
    induction l generalizing n with
    | nil => exact ok
    | cons c l ih => have := ih _ ok; exact (Bool.and_eq_true _ _ ▸ this : _ ∧ _).1
  have f0 : finite 0x345ae57d#32 := by unfold finite; decide
  obtain ⟨-, w1, w2, w3, w4⟩ := wordRun_near a highT p0 f0 (by simp [start]) (by simpa [start] using s0) (mono _ _ ok)
  have wA : (0:ℝ) ≤ (wordRun μ δ η highT start).2.A := (abs_nonneg _).trans w4
  obtain ⟨-, r1, r2, r3, r4⟩ := pairRun_near a lowT (x := ⟨words t.hi highT 0x345ae57d#32, 0#32⟩) w1
    ⟨w2, fz, w4, by dsimp only; rw [z, abs_zero]; positivity⟩ (by unfold dv; dsimp only; rw [z, add_zero]; exact w3)
    (fun h => by simp [wordRun, highT, wordStep] at h) ok
  rw [fold_eq] at r1 r3
  rw [← poly_eq] at r2 r3 r4
  have rel := rat_le rel
  have half := rat_le half
  have big := rat_le big
  have small := rat_le small
  push_cast at rel half big small
  have mid := abs_le.mp r1.mid
  have P0 : 1/2 ≤ GammaPoly.P τ := by linarith
  have G := GammaRef.P_near range
  have G0 : 0 < Gamma (5/2+τ) := Gamma_pos_of_pos (by linarith [range.1])
  refine ⟨r4 norm, ?_⟩
  rw [abs_of_pos G0]
  have k := abs_add_le (dv (asif_tgamma_25_df t) - GammaPoly.P τ) (GammaPoly.P τ - Gamma (5/2+τ))
  rw [sub_add_sub_cancel] at k
  have e1 : (ε:ℝ)*((pairRun μ δ η lowT (wordRun μ δ η highT start)).2.m - (pairRun μ δ η lowT (wordRun μ δ η highT start)).2.r) ≤ ε*GammaPoly.P τ :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e2 : GammaPoly.P τ ≤ (1 + 261/2^60)*Gamma (5/2+τ) := by linarith [abs_le.mp G]
  have e3 : (ε:ℝ)*GammaPoly.P τ ≤ ε*((1 + 261/2^60)*Gamma (5/2+τ)) := mul_le_mul_of_nonneg_left e2 (by linarith)
  have e4 : (ε:ℝ)*(261/2^60*Gamma (5/2+τ)) ≤ 2^10*(261/2^60*Gamma (5/2+τ)) := mul_le_mul_of_nonneg_right small (by positivity)
  have r3 : |dv (asif_tgamma_25_df t) - GammaPoly.P τ| ≤ ε*((1 + 261/2^60)*Gamma (5/2+τ))/2^48 := by
    refine r3.trans ?_
    gcongr
    linarith
  rw [show (ε:ℝ)*((1 + 261/2^60)*Gamma (5/2+τ))/2^48 = (ε*Gamma (5/2+τ) + ε*(261/2^60*Gamma (5/2+τ)))/2^48 by ring] at r3
  rw [show ((ε:ℝ) + 7/100)/2^48*Gamma (5/2+τ) = (ε*Gamma (5/2+τ))/2^48 + 7/100/2^48*Gamma (5/2+τ) by ring]
  rw [add_div] at r3
  norm_num at *
  linarith

end AsIfReal.Tgamma
