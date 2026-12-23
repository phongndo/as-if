import AsIfReal.BesselJNear

/-!
The errors of the C code below 8: Horner's scheme in `x^2` and in the distance to a zero, against the exact functions of
`BesselJNear.lean`.
-/

namespace AsIfReal.BesselJ
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ Softsign AsIfReal.Erf AsIfReal.BesselI
open AsIf.Sweep (forceNat_eq)
open AsIf.Cell (moveI_eq forceInts_eq)
open AsIf.Arc (lineFrom evalI_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Horner's scheme -/

theorem horner_gen {T : List DF} {Q A E : ℚ} (ok : reachAt Q T A E = true) (ne : T ≠ []) {u : DF} (hu : Fit (Q:ℝ) u) :
    Fit (A:ℝ) (evalJ T u) ∧ |dv (evalJ T u) - Erf.poly T (dv u)| ≤ (E:ℝ)/2^48 := by
  simp only [reachAt, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨h1, h2⟩, h3⟩ := ok
  have Q0 : (0:ℝ) ≤ Q := (abs_nonneg _).trans hu.big
  have hx : |dv u| ≤ (Q:ℝ)*(1+1/2^20) := (fit_dv hu).trans (by norm_num; linarith)
  have H : ∀ l : List DF, l ≠ [] → (climb Q l).1 = true → Fit ((climb Q l).2.1 : ℝ) (evalJ l u) ∧
      |dv (evalJ l u) - Erf.poly l (dv u)| ≤ ((climb Q l).2.2 : ℝ) := by
    intro l ne ok
    induction l with
    | nil => exact absurd rfl ne
    | cons c l ih =>
      have word (h : wordsOk c = true) : Fit ((((val c.hi).natAbs : ℚ)/2^149 : ℚ) : ℝ) c := by
        simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq] at h
        have e : ((((val c.hi).natAbs : ℚ)/2^149 : ℚ) : ℝ) = |real c.hi| := by
          unfold real
          rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; push_cast; rfl
        have n : |real c.lo| ≤ 1/2^24 * |real c.hi| := natAbs_real h.2
        rw [e]
        exact ⟨h.1.1, h.1.2, le_rfl, n.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩
      cases l with
      | nil =>
        simp only [climb, evalJ, Erf.poly] at ok ⊢
        exact ⟨fit_mono (word ok) (rat_le (le_max_left _ _)), by simp⟩
      | cons d l =>
        have ih := ih (by simp)
        simp only [climb, Bool.and_eq_true, decide_eq_true_eq] at ok ih ⊢
        generalize hR : climb Q (d::l) = R at *
        obtain ⟨⟨⟨⟨ok, w⟩, x0⟩, x1⟩, c1⟩ := ok
        obtain ⟨F, e⟩ := ih ok
        have w := word w
        obtain ⟨s0, x0, x1, c1⟩ := cast_facts x0 x1 c1
        have hs := cast_size (val c.hi).natAbs
        obtain ⟨G, g⟩ : Fit (R.2.1*Q*(1+1/2^19)) (asif_df_mul (evalJ (d::l) u) u) ∧
            |dv (asif_df_mul (evalJ (d::l) u) u) - dv (evalJ (d::l) u)*dv u| ≤ prodErr/2^48*(R.2.1*Q) := by
          unfold prodErr
          push_cast
          exact mul_fit F hu x0 x1
        obtain ⟨H, h⟩ := add_fit G w (by
          have : (0:ℝ) ≤ R.2.1*Q*(1/2^19) := by have : (0:ℝ) ≤ R.2.1*Q := le_trans (by positivity) x0
                                                positivity
          linarith) (by linarith)
        have hh : evalJ (c::d::l) u = asif_df_add (asif_df_mul (evalJ (d::l) u) u) c := rfl
        have hp : Erf.poly (c::d::l) (dv u) = dv c + dv u*Erf.poly (d::l) (dv u) := rfl
        rw [hh, hp]
        generalize evalJ (d::l) u = p at *
        generalize Erf.poly (d::l) (dv u) = P at *
        generalize dv u = x at *
        generalize asif_df_mul p u = f at *
        generalize ((((val c.hi).natAbs : ℚ)/2^149 : ℚ) : ℝ) = s at *
        rw [add_comm (_*(1+1/2^19)) s] at H h
        constructor
        · refine fit_mono H (le_trans (le_of_eq ?_) (rat_le (le_max_left _ _)))
          push_cast; rw [hs]
        · push_cast; rw [hs]
          have t1 := abs_add_le (dv (asif_df_add f c) - (dv f + dv c)) (dv f - dv p*x)
          have t2 := abs_add_le (dv (asif_df_add f c) - (dv f + dv c) + (dv f - dv p*x)) ((dv p - P)*x)
          rw [show dv (asif_df_add f c) - (dv f + dv c) + (dv f - dv p*x) + (dv p - P)*x = dv (asif_df_add f c) - (dv c + x*P) by ring] at t2
          have k := mul_le_abs e hx
          refine t2.trans ((add_le_add t1 le_rfl).trans ?_)
          refine (add_le_add (add_le_add h g) k).trans (le_of_eq (by ring))
  have H := H T ne h1
  have h2 : ((climb Q T).2.1 : ℝ) ≤ A := by exact_mod_cast h2
  have h3 : ((climb Q T).2.2 : ℝ) ≤ (E:ℝ)/2^48 := (rat_le h3).trans (le_of_eq (by norm_num))
  exact ⟨fit_mono H.1 h2, H.2.trans h3⟩

theorem slopeAt_near {Q : ℚ} {T : List DF} {x y : ℝ} (hx : |x| ≤ (Q:ℝ)) (hy : |y| ≤ (Q:ℝ)) :
    |Erf.poly T x| ≤ ((slopeAt Q T).1:ℝ) ∧ |Erf.poly T x - Erf.poly T y| ≤ ((slopeAt Q T).2:ℝ) * |x-y| := by
  induction T with
  | nil => simp [Erf.poly, slopeAt]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih
    have c0 : |dv c| ≤ (((val c.hi).natAbs + (val c.lo).natAbs : ℕ) : ℝ)/2^149 := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      unfold real
      rw [abs_div, abs_div, abs_int, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]; push_cast; ring
    have Q0 : (0:ℝ) ≤ Q := (abs_nonneg _).trans hx
    simp only [Erf.poly, slopeAt]
    push_cast
    push_cast at c0
    constructor
    · refine (abs_add_le _ _).trans (add_le_add c0 ?_)
      rw [abs_mul]; gcongr
    · rw [show dv c + x*Erf.poly l x - (dv c + y*Erf.poly l y) = (x-y)*Erf.poly l x + y*(Erf.poly l x - Erf.poly l y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 : |x-y| * |Erf.poly l x| ≤ |x-y| * ((slopeAt Q l).1:ℝ) := by gcongr
      have a2 : |y| * |Erf.poly l x - Erf.poly l y| ≤ (Q:ℝ)*(((slopeAt Q l).2:ℝ) * |x-y|) := by gcongr
      linarith

/-! ### The distance to a zero -/

/-- `addf_fit` for sums of any size. -/
theorem addf_any {r : DF} {q : BitVec 32} {A C E : ℝ} (o : Ok r) (hA : |real r.hi| ≤ A) (fq : finite q)
    (hC : |dv r + real q| ≤ C) (C1 : C ≤ 2^40) (AC : A ≤ 8*C) (h1 : C + A ≤ E) (h2 : 2 * |real q| ≤ E) :
    Fit (C*(1+1/2^18)) (asif_df_add_f r q) ∧ |dv (asif_df_add_f r q) - (dv r + real q)| ≤ (1+1/2^7)/2^48*E := by
  have s := o.small
  have r0 := abs_nonneg (real r.hi)
  have C0 : 0 ≤ C := (abs_nonneg _).trans hC
  have qa : |real q| ≤ C + (1+1/2^24)*A := by
    have t := abs_sub (dv r + real q) (dv r)
    rw [add_sub_cancel_left] at t
    have t2 : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨oS, eS⟩ := two_real o.hi fq (by norm_num [-abs_nonneg] at *; linarith)
  have p := parts_of oS
  have qS := oS.small
  have dS : dv (asif_df_2sum r.hi q) = real (asif_df_2sum r.hi q).hi + real (asif_df_2sum r.hi q).lo := rfl
  have aS : |dv (asif_df_2sum r.hi q)| ≤ C + 1/2^24*A := by
    have t := abs_sub (dv r + real q) (real r.lo)
    rw [show dv r + real q - real r.lo = real r.hi + real q by unfold dv; ring, ← eS] at t
    norm_num [-abs_nonneg] at *; linarith
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have tl := abs_add_le (real S.lo) (real r.lo)
  obtain ⟨fl, el⟩ := add_real oS.lo o.lo (by norm_num [-abs_nonneg] at *; linarith)
  have nl := abs_near el
  generalize fadd S.lo r.lo = l at *
  have S0 := abs_nonneg (real S.hi)
  have ll : |real l| ≤ (1+1/2^8)/2^24*(C+A) := by norm_num [-abs_nonneg] at *; linarith
  have A0 : 0 ≤ A := r0.trans hA
  obtain ⟨F, c⟩ := join_wide (X := C) (Y := (1+1/2^8)/2^24*(C+A)) oS.hi fl
    (by norm_num [-abs_nonneg] at *; linarith) ll (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) C0
  refine ⟨F, ?_⟩
  have e0 : dv r + real q = real S.hi + (real S.lo + real r.lo) := by
    have : dv r + real q = dv S + real r.lo := by rw [eS]; unfold dv; ring
    rw [this, dS]; ring
  rw [e0]
  rcases c with c | ⟨c, d⟩
  · rw [c, show real S.hi + real l - (real S.hi + (real S.lo + real r.lo)) = real l - (real S.lo + real r.lo) by ring]
    norm_num [-abs_nonneg] at *; linarith
  · have t := abs_add_le (dv (asif_df_fast2sum S.hi l) - (real S.hi + real l)) (real l - (real S.lo + real r.lo))
    rw [show dv (asif_df_fast2sum S.hi l) - (real S.hi + real l) + (real l - (real S.lo + real r.lo)) =
      dv (asif_df_fast2sum S.hi l) - (real S.hi + (real S.lo + real r.lo)) by ring] at t
    have k : |real r.hi| ≤ |real q| + (1+1/2^20) * |real l| := by
      have t3 := abs_sub (dv S) (real q)
      rw [eS, add_sub_cancel_right] at t3
      have t4 : |real r.hi + real q| ≤ |real S.hi| + |real S.lo| := by rw [← eS]; exact abs_add_le _ _
      norm_num [-abs_nonneg] at *; linarith
    have l0 := abs_nonneg (real l)
    clear ll p aS qa hC hA dS eS e0
    norm_num [-abs_nonneg] at *; linarith

/-- `asif_df_add_f` of a word that is small against the pair. -/
theorem addf_tiny {r : DF} {q : BitVec 32} {A : ℝ} (F : Fit A r) (fq : finite q) (A1 : A ≤ 2^40) (hq : |real q| ≤ 1/2^20*A)
    (lo : A ≤ (1+1/2^10)*|real r.hi|) :
    Fit (A*(1+1/2^17)) (asif_df_add_f r q) ∧ |dv (asif_df_add_f r q) - (dv r + real q)| ≤ 2.02/2^48*A := by
  have hA := F.big
  have s := F.small
  have r0 := abs_nonneg (real r.hi)
  have q0 := abs_nonneg (real q)
  obtain ⟨oS, eS⟩ := two_real F.hi fq (by norm_num [-abs_nonneg] at *; linarith)
  have p := parts_of oS
  have qS := oS.small
  have aS := abs_add_le (real r.hi) (real q)
  have bS := abs_sub_abs_le_abs_sub (real r.hi) (-real q)
  rw [sub_neg_eq_add, abs_neg] at bS
  rw [← eS] at aS bS
  have dS : dv (asif_df_2sum r.hi q) = real (asif_df_2sum r.hi q).hi + real (asif_df_2sum r.hi q).lo := rfl
  have cS := abs_add_le (real (asif_df_2sum r.hi q).hi) (real (asif_df_2sum r.hi q).lo)
  rw [← dS] at cS
  have e0 : dv r + real q = real (asif_df_2sum r.hi q).hi + (real (asif_df_2sum r.hi q).lo + real r.lo) := by
    have : dv r + real q = dv (asif_df_2sum r.hi q) + real r.lo := by rw [eS]; unfold dv; ring
    rw [this, dS]; ring
  rw [e0]
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have tl := abs_add_le (real S.lo) (real r.lo)
  obtain ⟨fl, el⟩ := add_real oS.lo F.lo (by norm_num [-abs_nonneg] at *; linarith)
  have nl := abs_near el
  generalize fadd S.lo r.lo = l at *
  have hS : |real S.hi| ≤ (1+1/2^19)*A := by norm_num [-abs_nonneg] at *; linarith
  have ll : |real l| ≤ 1/2^22*A := by norm_num [-abs_nonneg] at *; linarith
  have ord : |real l| ≤ |real S.hi| := by norm_num [-abs_nonneg] at *; linarith
  have sum := abs_add_le (real S.hi) (real l)
  obtain ⟨o, e⟩ := fast_real oS.hi fl (by norm_num [-abs_nonneg] at *; linarith) ord
  refine ⟨Fit.of_ok (B := (1+1/2^18)*A) o (by rw [e]; norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith), ?_⟩
  rw [e, show real S.hi + real l - (real S.hi + (real S.lo + real r.lo)) = real l - (real S.lo + real r.lo) by ring]
  norm_num [-abs_nonneg] at *; linarith

/-- The computed distance `d = x-z` to a zero `z = c1+c2+c3`. -/
theorem zeroArg_near {c1 c2 c3 x : W} (fx : finite x) (f1 : finite c1) (f2 : finite c2) (f3 : finite c3) {d : ℝ}
    (hd : d = real x - (real c1 + real c2 + real c3)) (b1 : |real c1| ≤ 8) (bx : |real x| ≤ 8) (c0 : 1/2^30 ≤ |real c2|) (c2s : |real c2| ≤ 1)
    (c3s : |real c3| ≤ 1/2^21*|real c2|) (gap : real x - real c1 = 0 ∨ 2 * |real c2| ≤ |real x - real c1|) :
    Fit (|d| *(1+1/2^16)) (zeroArg c1 c2 c3 x) ∧ |dv (zeroArg c1 c2 c3 x) - d| ≤ 5.06/2^48*|d| ∧ 1/2^31 ≤ |d| := by
  obtain ⟨oS, eS⟩ := two_real fx (finite_neg f1) (by
    change |_| + |real (fneg c1)| ≤ _; rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith)
  change Ok (asif_df_2sum x (fneg c1)) at oS
  change dv (asif_df_2sum x (fneg c1)) = real x + real (fneg c1) at eS
  rw [real_neg, ← sub_eq_add_neg] at eS
  obtain ⟨t, ht⟩ : ∃ t, t = real x - real c1 := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = t - real c2 := ⟨_, rfl⟩
  have dd : d = d' - real c3 := by rw [hd, hd', ht]; ring
  rw [← ht] at gap eS
  have t0 := abs_nonneg t
  have two : |t| ≤ 2 * |d'| ∧ |real c2| ≤ |d'| := by
    rcases gap with g | g
    · rw [g] at hd'
      rw [hd', g, _root_.zero_sub, abs_neg, abs_zero]
      exact ⟨by positivity, le_rfl⟩
    · have := abs_sub_abs_le_abs_sub t (real c2)
      rw [← hd'] at this
      constructor <;> linarith
  have tb : |t| ≤ 16 := by rw [ht]; exact (abs_sub _ _).trans (by linarith)
  have db : |d'| ≤ 17 := by rw [hd']; exact (abs_sub _ _).trans (by linarith)
  unfold zeroArg
  obtain ⟨F1, e1⟩ := addf_any (A := 2*(1+1/2^23) * |d'|) (C := |d'|) (E := (3+1/2^20) * |d'|) oS
    (by have := (parts_of oS).1; rw [eS] at this; norm_num [-abs_nonneg] at *; linarith) (finite_neg f2)
    (by change |dv _ + real (fneg c2)| ≤ _; rw [real_neg, eS, ← sub_eq_add_neg, ← hd']) (by norm_num; linarith)
    (by have := abs_nonneg d'; norm_num; linarith) (by have := abs_nonneg d'; norm_num; linarith)
    (by change 2 * |real (fneg c2)| ≤ _; rw [real_neg, abs_neg]; have := abs_nonneg d'; norm_num; linarith)
  change Fit _ (asif_df_add_f (asif_df_2sum x (fneg c1)) (fneg c2)) at F1
  change |dv (asif_df_add_f (asif_df_2sum x (fneg c1)) (fneg c2)) - (dv _ + real (fneg c2))| ≤ _ at e1
  rw [real_neg, eS, ← sub_eq_add_neg, ← hd'] at e1
  generalize asif_df_add_f (asif_df_2sum x (fneg c1)) (fneg c2) = r at *
  have d0 := abs_nonneg d'
  have lo : |d'| * (1+1/2^18) ≤ (1+1/2^10) * |real r.hi| := by
    have t1 := abs_near (x := d') (y := dv r) (le_of_eq_of_le (abs_sub_comm _ _) e1)
    have t2 : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
    have t3 := F1.small
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨F2, e2⟩ := addf_tiny F1 (finite_neg f3) (by norm_num; linarith) (by
    change |real (fneg c3)| ≤ _; rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith) lo
  change Fit _ (asif_df_add_f r (fneg c3)) at F2
  change |dv (asif_df_add_f r (fneg c3)) - (dv r + real (fneg c3))| ≤ _ at e2
  rw [real_neg] at e2
  have near : (1-1/2^21) * |d'| ≤ |d| := by
    have := abs_sub_abs_le_abs_sub d' (real c3)
    rw [← dd] at this
    norm_num [-abs_nonneg] at *; linarith
  refine ⟨fit_mono F2 (by norm_num [-abs_nonneg] at *; linarith), ?_, by norm_num [-abs_nonneg] at *; linarith⟩
  have t1 := abs_add_le (dv (asif_df_add_f r (fneg c3)) - (dv r + -real c3)) (dv r - d')
  rw [show dv (asif_df_add_f r (fneg c3)) - (dv r + -real c3) + (dv r - d') = dv (asif_df_add_f r (fneg c3)) - d by rw [dd]; ring] at t1
  norm_num [-abs_nonneg] at *; linarith

/-- The words of a zero that passed `zeroOk`, for an input that is a multiple of `2^-u` or not close to it. -/
theorem zeroOk_gap {c1 c2 c3 : W} {u : ℕ} (h : zeroOk c1 c2 c3 u = true) :
    finite c1 ∧ finite c2 ∧ finite c3 ∧ |real c1| ≤ 8 ∧ 1/2^30 ≤ |real c2| ∧ |real c2| ≤ 1 ∧ |real c3| ≤ 1/2^21*|real c2| ∧
    ∀ x : ℝ, (1/2^u ≤ |x - real c1| ∨ ∃ k : ℤ, x = k/2^u) → x - real c1 = 0 ∨ 2 * |real c2| ≤ |x - real c1| := by
  simp only [zeroOk, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, dv1⟩, u149⟩, c3s⟩, c2s⟩, c2b⟩, c1s⟩ := h
  have ab (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
  have P : (0:ℝ) < 2^149 := by positivity
  have pu : (2:ℝ)^149 = 2^(149-u)*2^u := by rw [← pow_add]; congr 1; omega
  have half : 2 * |real c2| ≤ 1/2^u := by
    have : (2:ℝ)*(val c2).natAbs ≤ 2^(149-u) := by exact_mod_cast c2s
    rw [ab, ← mul_div_assoc, div_le_div_iff₀ P (by positivity), pu, one_mul]
    gcongr
  refine ⟨f1, f2, f3, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · have : ((val c1).natAbs : ℝ) ≤ 2^152 := by exact_mod_cast c1s
    rw [ab, div_le_iff₀ P]; exact this.trans (by norm_num)
  · have : (2:ℝ)^119 ≤ (val c2).natAbs := by exact_mod_cast c2b
    rw [ab, le_div_iff₀ P]; exact le_trans (by norm_num) this
  · have : (1:ℝ)/2^u ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have := abs_nonneg (real c2)
    linarith
  · have : (2:ℝ)^21*(val c3).natAbs ≤ (val c2).natAbs := by exact_mod_cast c3s
    rw [ab, ab, div_le_iff₀ P]
    have e : 1/2^21*(((val c2).natAbs : ℝ)/2^149)*2^149 = 1/2^21*(val c2).natAbs := by field_simp
    rw [e]; norm_num [-abs_nonneg] at *; linarith
  · rcases hx with hx | ⟨k, rfl⟩
    · exact .inr (half.trans hx)
    · obtain ⟨j, hj⟩ := dv1
      have e : (k:ℝ)/2^u - real c1 = ((k - j : ℤ) : ℝ)/2^u := by
        unfold real; rw [hj, pu]; push_cast; field_simp
      by_cases z : k - j = 0
      · left; rw [e, z]; simp
      · right
        refine half.trans ?_
        rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^u)]
        gcongr
        exact_mod_cast Int.one_le_abs z

/-- **The table of a zero** against the exact function: `f(z+d) = d*T(d)`, for `d = (p+w*t)/2^e` and `|t| ≤ 1`. -/
theorem zeroTab_near {T : List DF} {Z : ℕ} {D : Local} {e : ℕ} {p : ℤ} {w δ : ℕ} {f : ℝ → ℝ} (ok : zeroTab T Z D e p w δ = true) (N : Near D f)
    (len : T.length ≤ 2^10) (he : e ≤ 149) {t : ℝ} (ht : |t| ≤ 1) {d : ℝ} (hd : d = (p + w*t)/2^e) (range : |2^D.s*(d + (Z:ℝ)/2^149) - D.c| ≤ 2^D.b) :
    |f (d + (Z:ℝ)/2^149) - d*Erf.poly T d| ≤ |d| *((δ+2^11 : ℕ):ℝ)/2^149 + 1/2^61 := by
  simp only [zeroTab, slopeF, forceInts_eq, forceNat_eq, moveI_eq, floorI_eq, spanF_eq] at ok
  generalize hN : Sweep.move ((Z:ℤ) - ((D.c*2^(149-D.s) : ℕ) : ℤ)) (lineFrom (149-D.s+D.b) (D.L.length-1) D.L) = N' at ok
  have ln : N'.length = D.L.length := by rw [← hN, Sweep.move_length, line_length]
  cases N' with
  | nil => exact absurd ok (by simp)
  | cons a M =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ok
    obtain ⟨⟨⟨⟨E0, s149⟩, K1⟩, a1⟩, ok⟩ := ok
    have n := N.near _ range
    rw [E0, pow_zero, div_one] at n
    obtain ⟨y, hy⟩ : ∃ y, y = d*2^149 := ⟨_, rfl⟩
    have e1 : ev (a::M) y = 2^((149-D.s+D.b)*(D.L.length-1))*ev D.L ((2^D.s*(d + (Z:ℝ)/2^149) - D.c)/2^D.b) := by
      rw [← hN, ev_move, ev_line _ _ _ _ (by omega)]
      have P : (2:ℝ)^149 = 2^(149-D.s)*2^D.s := by rw [← pow_add]; congr 1; omega
      have P1 : (0:ℝ) < 2^(149-D.s) := by positivity
      have P2 : (0:ℝ) < 2^D.s := by positivity
      congr 2
      push_cast
      rw [hy, pow_add, P]
      generalize (2:ℝ)^(149-D.s) = A1 at *
      generalize (2:ℝ)^D.s = A2 at *
      field_simp; ring
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le K1
    rw [hK] at a1 ok
    rw [show 298+K-298 = K by omega] at ok
    have PK : (0:ℝ) < 2^K := by positivity
    have PG : (2:ℝ)^((149-D.s+D.b)*(D.L.length-1))*2^D.U = 2^298*2^K := by rw [← pow_add, hK, pow_add]
    -- The quotient.
    have q := ev_floor (M := 2^K) (by positivity) (wide w 1 (Sweep.move p (wide (2^(149-e)) 1 M))) ht
    have e2 : ev (wide w 1 (Sweep.move p (wide (2^(149-e)) 1 M))) t = ev M y := by
      rw [ev_wide, ev_move, ev_wide, hy, hd]
      have : (2:ℝ)^149 = 2^(149-e)*2^e := by rw [← pow_add]; congr 1; omega
      rw [this]; push_cast; rw [one_mul, one_mul]; congr 1; field_simp; ring
    rw [e2, wide_length, Sweep.move_length, wide_length] at q
    have b := below_sound ok ht
    have s := span_near e p w (ints T) ht
    rw [ev_ints, ← hd, ints_length] at s
    rw [ev_sub] at b
    simp only [ev, mul_zero, add_zero] at b
    push_cast at b q
    generalize ev (floorAll (2^K) (wide w 1 (Sweep.move p (wide (2^(149-e)) 1 M)))) t = A at *
    generalize ev (span e p w (ints T)) t = B at *
    have lM : (M.length : ℝ) ≤ 2^10 := by
      have l := N.len
      rw [← ln, List.length_cons] at l
      exact_mod_cast (Nat.le_succ _).trans l
    have lT : (T.length : ℝ) ≤ 2^10 := by exact_mod_cast len
    -- The function.
    have fe : ev D.L ((2^D.s*(d + (Z:ℝ)/2^149) - D.c)/2^D.b)/2^D.U = a/(2^298*2^K) + d*(ev M y/2^K)/2^149 := by
      have : ev D.L ((2^D.s*(d + (Z:ℝ)/2^149) - D.c)/2^D.b)/2^D.U = ev (a::M) y/(2^298*2^K) := by
        rw [e1, ← PG]; field_simp
      rw [this, ev, hy]; field_simp
    rw [fe] at n
    have az : |(a:ℝ)/(2^298*2^K)| ≤ 1/2^62 := by
      have a1 : |(a:ℝ)| ≤ 2^(298+K-62) := by rw [abs_int]; exact_mod_cast a1
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^298*2^K), div_le_iff₀ (by positivity)]
      refine a1.trans (le_of_eq ?_)
      rw [show 298+K-62 = 236+K by omega, pow_add]; norm_num; ring
    generalize ev M y/2^K = R at *
    generalize (a:ℝ)/(2^298*2^K) = a0 at *
    generalize Erf.poly T d = P at *
    have near : |R - P*2^149| ≤ (δ:ℝ) + 2^11 := by
      have t1 := abs_sub_le R A (P*2^149)
      have t2 := abs_sub_le A B (P*2^149)
      rw [abs_sub_comm R A] at t1; rw [abs_sub_comm A B] at t2
      linarith
    have k : |d*(R - P*2^149)/2^149| ≤ |d| *((δ:ℝ)+2^11)/2^149 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; gcongr
    have g : f (d + (Z:ℝ)/2^149) - d*P = -(a0 + d*R/2^149 - f (d + (Z:ℝ)/2^149)) + a0 + d*(R - P*2^149)/2^149 := by
      field_simp; ring
    have t1 := abs_add_le (-(a0 + d*R/2^149 - f (d + (Z:ℝ)/2^149)) + a0) (d*(R - P*2^149)/2^149)
    have t2 := abs_add_le (-(a0 + d*R/2^149 - f (d + (Z:ℝ)/2^149))) a0
    rw [abs_neg] at t2
    rw [g]; push_cast
    norm_num [-abs_nonneg] at *; linarith

/-- **The code near a zero.** -/
theorem zeroOf_near {T : List DF} {c1 c2 c3 x : W} {u : ℕ} {Q A E : ℚ} {δ b : ℕ} (zo : zeroOk c1 c2 c3 u = true)
    (fit : zeroFit T Q A E δ b = true) (ne : T ≠ []) (fx : finite x) (bx : |real x| ≤ 8)
    (gap : 1/2^u ≤ |real x - real c1| ∨ ∃ k : ℤ, real x = k/2^u) {d y : ℝ} (hd : d = real x - (real c1 + real c2 + real c3))
    (dQ : |d| *(1+1/2^10) ≤ (Q:ℝ)) (tab : |y - d*Erf.poly T d| ≤ |d| *((δ+2^11 : ℕ):ℝ)/2^149 + 1/2^61) :
    finite (zeroOf T c1 c2 c3 x).hi ∧ finite (zeroOf T c1 c2 c3 x).lo ∧ |dv (zeroOf T c1 c2 c3 x) - y| ≤ b * |d|/2^48 + 1/2^60 := by
  obtain ⟨f1, f2, f3, b1, c0, c2s, c3s, g⟩ := zeroOk_gap zo
  obtain ⟨F, near, low⟩ := zeroArg_near fx f1 f2 f3 hd b1 bx c0 c2s c3s (g _ gap)
  rw [zeroFit, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨ok, Q0, A0, A1, E0, budget⟩ := fit
  have budget := rat_le budget
  have A0 : (1:ℝ)/2^20 ≤ A := by have := rat_le A0; push_cast at this; exact this
  have A1 : (A:ℝ) ≤ 2^20 := by have := rat_le A1; push_cast at this; exact this
  have E0 : (0:ℝ) ≤ E := by have := rat_le E0; push_cast at this; exact this
  have d0 := abs_nonneg d
  have FQ : Fit (Q:ℝ) (zeroArg c1 c2 c3 x) := fit_mono F (le_trans (by gcongr <;> norm_num) dQ)
  obtain ⟨G, e⟩ := horner_gen ok ne FQ
  have hx : |dv (zeroArg c1 c2 c3 x)| ≤ |d| *(1+1/2^15) := (fit_dv F).trans (by norm_num [-abs_nonneg]; linarith)
  have dQ' : |d| ≤ (Q:ℝ) := le_trans (by linarith) dQ
  obtain ⟨m1, -⟩ := slopeAt_near (T := T) dQ' dQ'
  obtain ⟨-, m2⟩ := slopeAt_near (T := T) (x := dv (zeroArg c1 c2 c3 x)) (y := d) (hx.trans (le_trans (by gcongr <;> norm_num) dQ)) dQ'
  have dA : |d| *(1+1/2^16)*A ≤ 2^40 := by
    have : |d| ≤ 2^10 := by
      rw [hd]
      have t1 := abs_sub (real x) (real c1 + real c2 + real c3)
      have t2 := abs_add_le (real c1 + real c2) (real c3)
      have t3 := abs_add_le (real c1) (real c2)
      norm_num [-abs_nonneg] at *; linarith
    calc |d| *(1+1/2^16)*A ≤ 2^10*(1+1/2^16)*2^20 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨H, h⟩ := mul_fit F G (by
    calc (1:ℝ)/2^60 ≤ 1/2^31*(1+1/2^16)*(1/2^20) := by norm_num
      _ ≤ _ := by gcongr) (dA.trans (by norm_num))
  change |dv (zeroOf T c1 c2 c3 x) - _| ≤ _ at h
  refine ⟨H.hi, H.lo, ?_⟩
  have S0 : (0:ℝ) ≤ ((slopeAt Q T).2 : ℝ) := by
    have : ∀ l : List DF, 0 ≤ (slopeAt Q l).1 ∧ 0 ≤ (slopeAt Q l).2 := by
      intro l
      induction l with
      | nil => simp [slopeAt]
      | cons c l ih => obtain ⟨i1, i2⟩ := ih; simp only [slopeAt]; constructor <;> positivity
    exact_mod_cast (this T).2
  have near' : |dv (zeroArg c1 c2 c3 x) - d| ≤ 5.06/2^48*(Q:ℝ) := near.trans (by gcongr)
  have m3 : |Erf.poly T (dv (zeroArg c1 c2 c3 x)) - Erf.poly T d| ≤ ((slopeAt Q T).2:ℝ)*(5.06/2^48*Q) := m2.trans (by gcongr)
  generalize dv (zeroOf T c1 c2 c3 x) = R at *
  generalize dv (evalJ T (zeroArg c1 c2 c3 x)) = V at *
  generalize Erf.poly T (dv (zeroArg c1 c2 c3 x)) = P1 at *
  generalize Erf.poly T d = P at *
  generalize dv (zeroArg c1 c2 c3 x) = v at *
  have s1 := mul_le_abs hx e
  have s2 := mul_le_abs hx m3
  have s3 := mul_le_abs near m1
  have t1 := abs_add_le (R - v*V + v*(V-P1) + v*(P1-P) + (v-d)*P) (d*P - y)
  have t2 := abs_add_le (R - v*V + v*(V-P1) + v*(P1-P)) ((v-d)*P)
  have t3 := abs_add_le (R - v*V + v*(V-P1)) (v*(P1-P))
  have t4 := abs_add_le (R - v*V) (v*(V-P1))
  rw [show R - v*V + v*(V-P1) + v*(P1-P) + (v-d)*P + (d*P - y) = R - y by ring] at t1
  rw [abs_sub_comm] at tab
  have key : |d| *((607/100*A + 1001/1000*E + 507/100*((slopeAt Q T).1 + (slopeAt Q T).2*Q))/2^48 + ((δ+2^11 : ℕ):ℝ)/2^149) ≤ b * |d|/2^48 := by
    push_cast at budget ⊢
    have := mul_le_mul_of_nonneg_left budget d0
    have e : ((δ:ℝ)+2048)/2^149 = ((δ:ℝ)+2048)/2^101/2^48 := by rw [div_div]; norm_num
    rw [e, ← add_div, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    exact this.trans (le_of_eq (mul_comm _ _))
  have M0 : (0:ℝ) ≤ ((slopeAt Q T).1 : ℝ) := (abs_nonneg _).trans m1
  have Q0 : (0:ℝ) ≤ Q := d0.trans dQ'
  have z1 : 0 ≤ |d| * A := by positivity
  have z2 : 0 ≤ |d| * E := by positivity
  have z3 : 0 ≤ |d| * ((slopeAt Q T).1 : ℝ) := by positivity
  have z4 : 0 ≤ |d| * (((slopeAt Q T).2 : ℝ)*Q) := by positivity
  have r1 : |R - v*V| ≤ (6.07/2^48)*(|d| * A) := h.trans (by norm_num [-abs_nonneg]; linarith)
  have r2 : |v*(V-P1)| ≤ (1.001/2^48)*(|d| * E) := s1.trans (by norm_num [-abs_nonneg]; linarith)
  have r3 : |v*(P1-P)| ≤ (5.07/2^48)*(|d| * (((slopeAt Q T).2 : ℝ)*Q)) := s2.trans (by norm_num [-abs_nonneg]; linarith)
  have r4 : |(v-d)*P| ≤ (5.07/2^48)*(|d| * ((slopeAt Q T).1 : ℝ)) := s3.trans (by norm_num [-abs_nonneg]; linarith)
  have key' : (6.07/2^48)*(|d| * A) + (1.001/2^48)*(|d| * E) + (5.07/2^48)*(|d| * (((slopeAt Q T).2 : ℝ)*Q)) + (5.07/2^48)*(|d| * ((slopeAt Q T).1 : ℝ)) +
      |d| *((δ+2^11 : ℕ):ℝ)/2^149 ≤ b * |d|/2^48 := le_trans (le_of_eq (by ring)) key
  have : (1:ℝ)/2^61 ≤ 1/2^60 := by norm_num
  linarith

/-! ### Even and odd functions near zero -/

/-- `x^2` as a pair. -/
theorem square_near {x : W} (fx : finite x) (lo : 0 ≤ real x) (hi : real x ≤ 2) :
    Fit ((squareMax : ℚ) : ℝ) (asif_df_2prod x x) ∧ |dv (asif_df_2prod x x) - real x^2| ≤ 1/2^150 ∧ |dv (asif_df_2prod x x)| ≤ ((squareMax : ℚ) : ℝ) := by
  have b : |real x*real x| ≤ 4 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  obtain ⟨f1, f2, s, p1, p2⟩ := prod_real fx fx (b.trans (by norm_num))
  have n1 := abs_near p1
  have n2 := abs_near s
  unfold squareMax
  push_cast
  rw [show real x^2 = real x*real x by ring]
  refine ⟨⟨f1, f2, ?_, ?_⟩, s, ?_⟩ <;> norm_num [-abs_nonneg, -abs_mul] at * <;> linarith

/-- The table in `x^2` against the exact function. -/
theorem evenTab_near {T : List DF} {s δ : ℕ} {p : List ℤ} (ok : evenTab T s δ p = true) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 4) :
    |Erf.poly T y*2^149 - 2^s*ev p (y/64)| ≤ (δ:ℝ) + T.length + 2^s*p.length := by
  have ht : |y/2-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  simp only [evenTab, forceInts_eq, spanF_eq] at ok
  have b := below_sound ok ht
  have s1 := span_near 1 4 4 (ints T) ht
  have s2 := span_near 7 4 4 p ht
  rw [show (((4:ℤ):ℝ) + ((4:ℕ):ℝ)*(y/2-1))/2^1 = y by push_cast; ring, ev_ints, ints_length] at s1
  rw [show (((4:ℤ):ℝ) + ((4:ℕ):ℝ)*(y/2-1))/2^7 = y/64 by push_cast; ring] at s2
  rw [ev_sub, ev_scale] at b
  simp only [ev, mul_zero, add_zero] at b
  push_cast at b
  generalize ev (span 1 4 4 (ints T)) (y/2-1) = A at *
  generalize ev (span 7 4 4 p) (y/2-1) = B at *
  have k : |(2:ℝ)^s*B - 2^s*ev p (y/64)| ≤ 2^s*p.length := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^s)]; gcongr
  have t1 := abs_sub_le (Erf.poly T y*2^149) A (2^s*ev p (y/64))
  have t2 := abs_sub_le A (2^s*B) (2^s*ev p (y/64))
  rw [abs_sub_comm (Erf.poly T y*2^149) A] at t1
  exact (t1.trans (add_le_add s1 (t2.trans (add_le_add b k)))).trans (le_of_eq (by ring))

/-- The table in `x^2` against `J_n x/x^n`, for `y = x^2`. -/
theorem evenPoly_near {T : List DF} {n δ : ℕ} (tab : evenTab T (19-n) δ (alt 1 (besList n)) = true) (hn : n ≤ 1) (len : T.length ≤ 2^10)
    {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 4) : |Erf.poly T y - BesselI.F n (-(y/4))/2^n| ≤ ((δ+2^29 : ℕ):ℝ)/2^149 := by
  have t := evenTab_near tab y0 y1
  have w1 : |(-(y/64))| ≤ 1 := by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  have f := besList_near hn w1
  rw [show 16*(-(y/64)) = -(y/4) by ring] at f
  rw [ev_alt, Int.cast_one, one_mul] at t
  have lp : ((alt 1 (besList n)).length : ℝ) ≤ 36 := by
    exact_mod_cast (by interval_cases n <;> decide +kernel : (alt 1 (besList n)).length ≤ 36)
  have lT : (T.length : ℝ) ≤ 2^10 := by exact_mod_cast len
  generalize Erf.poly T y = P at *
  generalize BesselI.F n (-(y/4)) = J at *
  generalize ev (besList n) (-(y/64)) = B at *
  have sn : (2:ℝ)^(19-n)*2^n = 2^19 := by rw [← pow_add]; congr 1; omega
  have k : |(2:ℝ)^(19-n)*B - 2^149*(J/2^n)| ≤ 2^25 := by
    have : (2:ℝ)^(19-n)*B - 2^149*(J/2^n) = 2^(19-n)*2^130*(B/2^130 - J) := by
      rw [show (2:ℝ)^149 = 2^19*2^130 by norm_num, ← sn]; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    have : (2:ℝ)^(19-n) ≤ 2^19 := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2:ℝ)^19*2^130*(1/2^124) := by gcongr
      _ = _ := by norm_num
  have s19 : (2:ℝ)^(19-n)*(alt 1 (besList n)).length ≤ 2^19*36 := by
    have : (2:ℝ)^(19-n) ≤ 2^19 := pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
  have t1 := abs_sub_le (P*2^149) (2^(19-n)*B) (2^149*(J/2^n))
  rw [show P - J/2^n = (P*2^149 - 2^149*(J/2^n))/2^149 by field_simp, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast; exact (t1.trans (add_le_add t k)).trans (by linarith)

/-- **The code near zero**: `T(x^2)` is nearly `J_n x/x^n`. -/
theorem evenOf_near {T : List DF} {n : ℕ} {A E : ℚ} {δ : ℕ} (ok : squareFit T n A E δ = true) (hn : n ≤ 1) (ne : T ≠ []) (len : T.length ≤ 2^10)
    {x : W} (fx : finite x) (lo : 0 ≤ real x) (hi : real x ≤ 2) :
    Fit (A:ℝ) (evenOf T x) ∧ |dv (evenOf T x) - BesselI.F n (-(real x^2/4))/2^n| ≤ (E:ℝ)/2^48 + ((δ+2^30 : ℕ):ℝ)/2^149 := by
  simp only [squareFit, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨ok, sl, -⟩, tab⟩ := ok
  obtain ⟨Fq, eq, bq⟩ := square_near fx lo hi
  obtain ⟨G, e⟩ := horner_gen ok ne Fq
  have y1 : real x^2 ≤ 4 := by nlinarith
  have y0 := sq_nonneg (real x)
  have sl : ((slopeAt squareMax T).2:ℝ) ≤ 2^10 := by have := rat_le sl; push_cast at this; exact this
  have m := (slopeAt_near (T := T) bq (y := real x^2) (by rw [abs_of_nonneg y0]; unfold squareMax; push_cast; linarith)).2
  have h := evenPoly_near tab hn len y0 y1
  refine ⟨G, ?_⟩
  change |dv (evalJ T (asif_df_2prod x x)) - _| ≤ _
  have m' : |Erf.poly T (dv (asif_df_2prod x x)) - Erf.poly T (real x^2)| ≤ 1/2^140 := by
    refine m.trans ?_
    calc _ ≤ (2:ℝ)^10*(1/2^150) := by gcongr
      _ = _ := by norm_num
  generalize dv (evalJ T (asif_df_2prod x x)) = R at *
  generalize Erf.poly T (dv (asif_df_2prod x x)) = P1 at *
  generalize Erf.poly T (real x^2) = P at *
  generalize BesselI.F n (-(real x^2/4)) = J at *
  have t1 := abs_sub_le R P1 (J/2^n)
  have t2 := abs_sub_le P1 P (J/2^n)
  have : ((δ+2^30 : ℕ):ℝ)/2^149 = ((δ+2^29 : ℕ):ℝ)/2^149 + 1/2^120 := by push_cast; ring
  norm_num [-abs_nonneg] at *; linarith

/-- **The odd functions near zero.** -/
theorem oddOf_near {T : List DF} {A E : ℚ} {δ b : ℕ} (ok : squareFit T 1 A E δ = true) (fit : 203/100*A + E + ((δ+2^30 : ℕ):ℚ)/2^101 ≤ b)
    (ne : T ≠ []) (len : T.length ≤ 2^10) {x : W} (fx : finite x) (lo : 1/2^30 ≤ real x) (hi : real x ≤ 2) :
    finite (oddOf T x).hi ∧ finite (oddOf T x).lo ∧ |dv (oddOf T x) - besselJ 1 (real x)| ≤ b*real x/2^48 := by
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) lo
  obtain ⟨F, e⟩ := evenOf_near ok le_rfl ne len fx x0.le hi
  simp only [squareFit, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨-, -, A0, A1, -⟩, -⟩ := ok
  have A0 : (1:ℝ)/2^20 ≤ A := by have := rat_le A0; push_cast at this; exact this
  have A1 : (A:ℝ) ≤ 2^20 := by have := rat_le A1; push_cast at this; exact this
  have A2 : (0:ℝ) ≤ A := le_trans (by positivity) A0
  obtain ⟨G, g⟩ := mulf_fit F fx (Q := real x) (by rw [abs_of_pos x0]) (by
    calc (1:ℝ)/2^60 ≤ 1/2^20*(1/2^30) := by norm_num
      _ ≤ _ := by gcongr) (by
    calc (A:ℝ)*real x ≤ 2^20*2 := by gcongr
      _ ≤ _ := by norm_num)
  change |dv (oddOf T x) - _| ≤ _ at g
  refine ⟨G.hi, G.lo, ?_⟩
  have J : besselJ 1 (real x) = real x*(BesselI.F 1 (-(real x^2/4))/2^1) := by rw [besselJ_eq]; ring
  rw [J]
  generalize BesselI.F 1 (-(real x^2/4))/2^1 = j at *
  generalize dv (oddOf T x) = R at *
  generalize dv (evenOf T x) = V at *
  have fit := rat_le fit
  push_cast at fit e
  have t := abs_add_le (R - V*real x) (real x*(V - j))
  rw [show R - V*real x + real x*(V - j) = R - real x*j by ring, abs_mul, abs_of_pos x0] at t
  have k := mul_le_mul_of_nonneg_left e x0.le
  have f := mul_le_mul_of_nonneg_left fit x0.le
  have ax : 0 ≤ (A:ℝ)*real x := by positivity
  have d : ((δ:ℝ)+1073741824)/2^149 = ((δ:ℝ)+1073741824)/2^101/2^48 := by rw [div_div]; norm_num
  rw [d] at k
  have g' : |R - V*real x| ≤ 203/100*(A*real x)/2^48 := g.trans (by norm_num [-abs_nonneg]; linarith)
  have : b*real x/2^48 = real x*b/2^48 := by ring
  rw [this]
  refine t.trans ((add_le_add g' k).trans ?_)
  have e1 : 203/100*((A:ℝ)*real x)/2^48 + real x*((E:ℝ)/2^48 + ((δ:ℝ)+1073741824)/2^101/2^48) = real x*(203/100*A + E + ((δ:ℝ)+1073741824)/2^101)/2^48 := by ring
  rw [e1]
  exact div_le_div_of_nonneg_right f (by positivity)

/-! ### The code around a zero -/

theorem word_le {a b : W} (h : a.toNat ≤ b.toNat) (hb : b.toNat < 2^31) : real a ≤ real b := by
  rw [Atan.real_of_code (by omega), Atan.real_of_code hb]
  have : (Grid.value F.n a.toNat : ℝ) ≤ Grid.value F.n b.toNat := by exact_mod_cast AsIf.EFT.Lane.value_le.mpr h
  gcongr

theorem zero_real {c1 c2 c3 : W} {Z : ℕ} (h : val c1 + val c2 + val c3 = Z) : real c1 + real c2 + real c3 = (Z:ℝ)/2^149 := by
  unfold real
  rw [← add_div, ← add_div]
  congr 1
  exact_mod_cast h

/-- The part around a zero of `f`. -/
theorem around {D : Local} {f : ℝ → ℝ} (N : Near D f) {T : List DF} {c1 c2 c3 x : W} {u δ b Z e w : ℕ} {p : ℤ} {Q A E : ℚ} (zo : zeroOk c1 c2 c3 u = true ∧ val c1 + val c2 + val c3 = Z)
    (fit : zeroFit T Q A E δ b = true) (tab : zeroTab T Z D e p w δ = true) (ne : T ≠ []) (len : T.length ≤ 2^10) (he : e ≤ 149)
    (fx : finite x) (x0 : 0 ≤ real x) (x8 : real x ≤ 8) (range : |2^D.s*real x - D.c| ≤ 2^D.b) {k : ℤ} (gap : real x = k/2^u) (w0 : 0 < w)
    (dl : (p:ℝ) - w ≤ (real x - (Z:ℝ)/2^149)*2^e) (dh : (real x - (Z:ℝ)/2^149)*2^e ≤ (p:ℝ) + w)
    (dQ : |real x - (Z:ℝ)/2^149| *(1+1/2^10) ≤ (Q:ℝ)) :
    finite (zeroOf T c1 c2 c3 x).hi ∧ finite (zeroOf T c1 c2 c3 x).lo ∧
      |dv (zeroOf T c1 c2 c3 x) - f (real x)| ≤ (((2:ℕ):ℝ) - 1)/2^60 + b*|real x - (Z:ℝ)/2^149|/2^48 := by
  obtain ⟨d, hd⟩ : ∃ d, d = real x - (Z:ℝ)/2^149 := ⟨_, rfl⟩
  rw [← hd] at dl dh dQ ⊢
  have W0 : (0:ℝ) < w := by exact_mod_cast w0
  have E0 : (0:ℝ) < 2^e := by positivity
  have t1 : |(d*2^e - p)/w| ≤ 1 := by
    rw [abs_div, abs_of_pos W0, div_le_one W0, abs_le]; constructor <;> linarith
  have xd : d + (Z:ℝ)/2^149 = real x := by rw [hd]; ring
  have T := zeroTab_near tab N len he t1 (d := d) (by field_simp; ring) (by rw [xd]; exact range)
  rw [xd] at T
  obtain ⟨r1, r2, r3⟩ := zeroOf_near zo.1 fit ne fx (by rw [abs_of_nonneg x0]; exact x8) (.inr ⟨k, gap⟩) (d := d)
    (by rw [hd, zero_real zo.2]) dQ T
  refine ⟨r1, r2, r3.trans (le_of_eq ?_)⟩
  push_cast; ring

end AsIfReal.BesselJ
