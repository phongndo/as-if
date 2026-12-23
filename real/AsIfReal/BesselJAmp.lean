import AsIfReal.BesselJInv

/-!
The amplitudes `P` and `Q` of the C code for `x ≥ 8`, against the exact values of its tables.
-/

namespace AsIfReal.BesselJ
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ Softsign AsIfReal.Erf AsIfReal.BesselI

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

theorem evalJ_near {T : List DF} {A E : ℚ} (ok : reachOk T A E = true) (ne : T ≠ []) {u : DF} (hu : Fit (1+1/2^17) u) :
    Fit (A:ℝ) (evalJ T u) ∧ |dv (evalJ T u) - Erf.poly T (dv u)| ≤ (E:ℝ)/2^48 := by
  simp only [reachOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨h1, h2⟩, h3⟩ := ok
  have b := fit_dv hu
  have hu := fit_mono hu (show (1:ℝ)+1/2^17 ≤ 1+1/2^10 by norm_num)
  have hx : |dv u| ≤ (argMax:ℝ)*(1+1/2^20) := by unfold argMax; push_cast; exact b.trans (by norm_num)
  have H : ∀ l : List DF, l ≠ [] → (reach argMax prodErr l).1 = true → Fit ((reach argMax prodErr l).2.1 : ℝ) (evalJ l u) ∧
      |dv (evalJ l u) - Erf.poly l (dv u)| ≤ ((reach argMax prodErr l).2.2 : ℝ) := by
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
        simp only [reach, evalJ, Erf.poly] at ok ⊢
        exact ⟨word ok, by simp⟩
      | cons d l =>
        have ih := ih (by simp)
        simp only [reach, Bool.and_eq_true, decide_eq_true_eq] at ok ih ⊢
        generalize hR : reach argMax prodErr (d::l) = R at *
        obtain ⟨⟨⟨⟨ok, w⟩, x0⟩, x1⟩, c1⟩ := ok
        obtain ⟨F, e⟩ := ih ok
        have w := word w
        obtain ⟨s0, x0, x1, c1⟩ := cast_facts x0 x1 c1
        have hs := cast_size (val c.hi).natAbs
        obtain ⟨G, g⟩ : Fit (R.2.1*argMax*(1+1/2^19)) (asif_df_mul (evalJ (d::l) u) u) ∧
            |dv (asif_df_mul (evalJ (d::l) u) u) - dv (evalJ (d::l) u)*dv u| ≤ prodErr/2^48*(R.2.1*argMax) := by
          unfold argMax prodErr at *
          push_cast at x0 x1 ⊢
          exact mul_fit F hu x0 x1
        obtain ⟨H, h⟩ := add_fit G w (by
          have : (0:ℝ) ≤ R.2.1*argMax*(1/2^19) := by have : (0:ℝ) ≤ R.2.1*argMax := le_trans (by positivity) x0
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
        · push_cast; rw [hs]; exact H
        · push_cast; rw [hs]
          have t1 := abs_add_le (dv (asif_df_add f c) - (dv f + dv c)) (dv f - dv p*x)
          have t2 := abs_add_le (dv (asif_df_add f c) - (dv f + dv c) + (dv f - dv p*x)) ((dv p - P)*x)
          rw [show dv (asif_df_add f c) - (dv f + dv c) + (dv f - dv p*x) + (dv p - P)*x = dv (asif_df_add f c) - (dv c + x*P) by ring] at t2
          have k := mul_le_abs e hx
          refine t2.trans ((add_le_add t1 le_rfl).trans ?_)
          refine (add_le_add (add_le_add h g) k).trans (le_of_eq (by ring))
  have H := H T ne h1
  have h2 : ((reach argMax prodErr T).2.1 : ℝ) ≤ A := by exact_mod_cast h2
  have h3 : ((reach argMax prodErr T).2.2 : ℝ) ≤ (E:ℝ)/2^48 := (rat_le h3).trans (le_of_eq (by norm_num))
  exact ⟨fit_mono H.1 h2, H.2.trans h3⟩

/-- The exact values that the code computes `P` and `Q` for. -/
noncomputable def ampP (P : List DF) (x : BitVec 32) : ℝ := if x.toNat < 0x5c000000 then Erf.poly P (64/real x^2) else 1
noncomputable def ampQ (Q : List DF) (c x : BitVec 32) : ℝ :=
  if x.toNat < 0x5c000000 then Erf.poly Q (64/real x^2)/real x else real c/real x

theorem argMax_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1+1/2^10) : |t| ≤ (argMax : ℝ) := by
  rw [abs_of_nonneg h0]; unfold argMax; push_cast; exact h1

theorem poly_head {l : List DF} : Erf.poly l 0 = dv l.head! ∨ l = [] := by
  cases l with
  | nil => exact Or.inr rfl
  | cons c l => left; simp [Erf.poly]

theorem dv_val (c : DF) : dv c = ((val c.hi + val c.lo : ℤ) : ℝ)/2^149 := by unfold dv real; push_cast; ring

/-- The argument `u = 64/x^2`. -/
theorem arg_near {i : DF} {X : ℝ} (o : Ok i) (x8 : 8 ≤ X) (h : |dv i - 1/X| ≤ 3.02/2^48*(1/X) + 1/2^59) :
    Fit (1+1/2^17) (argOf i) ∧ |dv (argOf i) - 64/X^2| ≤ 15/2^48 := by
  obtain ⟨y, hy⟩ : ∃ y, y = 1/X := ⟨_, rfl⟩
  have y1 : y ≤ 1/8 := by rw [hy]; exact one_div_le_one_div_of_le (by norm_num) x8
  have y0 : 0 < y := by rw [hy]; have : 0 < X := by linarith
                        positivity
  have e : 64/X^2 = 64*(y*y) := by rw [hy]; field_simp
  rw [e]
  rw [← hy] at h
  have h' : |dv i - y| ≤ 3.1/2^48*(1/8) := by norm_num at *; linarith
  have ib : |dv i| ≤ (1+1/2^40)*(1/8) := by
    have := abs_near h'; rw [abs_of_pos y0] at this; norm_num at *; linarith
  have F : Fit ((1+1/2^21)*(1/8)) i := Fit.of_ok o ib (by norm_num) (by norm_num)
  obtain ⟨F2, e2⟩ := mul_fit F F (by norm_num) (by norm_num)
  have f64 : finite 0x42800000#32 := by unfold finite; decide
  have r64 : real 0x42800000#32 = 64 := by
    have := real_of_val (w := 0x42800000#32) (z := 64) (by decide +kernel); exact_mod_cast this
  obtain ⟨F3, e3⟩ := mulf_fit F2 f64 (Q := 64) (by rw [r64, abs_of_pos (by norm_num)]) (by norm_num) (by norm_num)
  unfold argOf
  refine ⟨fit_mono F3 (by norm_num), ?_⟩
  rw [r64] at e3
  generalize dv (asif_df_mul_f (asif_df_mul i i) 0x42800000#32) = A at *
  generalize dv (asif_df_mul i i) = B at *
  have e4 : |dv i*dv i - y*y| ≤ 3.1/2^48*(1/8)*((2+1/2^30)*(1/8)) := by
    rw [show dv i*dv i - y*y = (dv i - y)*(dv i + y) by ring, abs_mul]
    have : |dv i + y| ≤ (2+1/2^30)*(1/8) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos y0]; norm_num at *; linarith
    gcongr
  have t : A - 64*(y*y) = (A - B*64) + 64*(B - dv i*dv i) + 64*(dv i*dv i - y*y) := by ring
  have s1 := abs_add_le ((A - B*64) + 64*(B - dv i*dv i)) (64*(dv i*dv i - y*y))
  have s2 := abs_add_le (A - B*64) (64*(B - dv i*dv i))
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 64 by norm_num)] at s1 s2
  rw [t]; norm_num at *; linarith

theorem one_dv : dv ⟨0x3f800000#32, 0x00000000#32⟩ = 1 := by rw [(ok_word one_word.1).2, one_word.2]

/-- **The amplitudes.** -/
theorem amp_near {P Q : List DF} {c : BitVec 32} (T : Tables P Q c) {x : BitVec 32} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Fit (1003/1000) (ampOf (evalJ P) (evalJ Q) c x).1 ∧ |dv (ampOf (evalJ P) (evalJ Q) c x).1 - ampP P x| ≤ 3.3/2^48 ∧
    998/1000 ≤ ampP P x ∧ ampP P x ≤ 1002/1000 ∧ Fit (475/10000) (ampOf (evalJ P) (evalJ Q) c x).2 ∧
    |dv (ampOf (evalJ P) (evalJ Q) c x).2 - ampQ Q c x| ≤ 1/2^48 ∧ |ampQ Q c x| ≤ 472/10000 := by
  obtain ⟨fx, x8, near, far⟩ := invOf_near lo hi
  have x0 : 0 < real x := by linarith
  have cb : |real c| ≤ 3/8 := by
    have := T.tail.2
    unfold real
    rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity)]
    have : ((val c).natAbs : ℝ) ≤ ((3*2^146 : ℕ) : ℝ) := by exact_mod_cast this
    refine this.trans ?_; norm_num
  have ult : BitVec.ult x 0x5c000000#32 = decide (x.toNat < 0x5c000000) := by
    rw [show (0x5c000000#32) = BitVec.ofNat 32 0x5c000000 from rfl]
    simp only [BitVec.ult, BitVec.toNat_ofNat]
  unfold ampOf ampP ampQ
  rw [ult]
  by_cases h : x.toNat < 0x5c000000
  · obtain ⟨top, oi, ei⟩ := near h
    rw [decide_eq_true h, Bool.cond_true, ite_eq_left h, ite_eq_left h]
    dsimp only
    obtain ⟨Fu, eu⟩ := arg_near oi x8 ei
    have nP : P ≠ [] := by rintro rfl; exact absurd T.ne.1 (by decide)
    have nQ : Q ≠ [] := by rintro rfl; exact absurd T.ne.2 (by decide)
    obtain ⟨FP, eP⟩ := evalJ_near T.reachP nP Fu
    obtain ⟨FQ, eQ⟩ := evalJ_near T.reachQ nQ Fu
    obtain ⟨v, hv⟩ : ∃ v, v = 64/real x^2 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; positivity
    have v1 : v ≤ 1 := by rw [hv, div_le_one₀ (by positivity)]; nlinarith
    rw [← hv] at eu ⊢
    have ub : |dv (argOf (invOf x))| ≤ (argMax : ℝ) := by
      refine (fit_dv Fu).trans ?_
      unfold argMax; push_cast; norm_num
    have vb := argMax_ge v0 (v1.trans (by norm_num))
    have zb := argMax_ge (t := 0) le_rfl (by norm_num)
    have sP : ((slope P).2 : ℝ) ≤ 195/100000 := by have := rat_le T.slopeP; push_cast at this; exact this
    have sQ' : ((slope Q).2 : ℝ) ≤ 19/10000 := by have := rat_le T.slopeQ; push_cast at this; exact this
    have sQ : ((slope Q).2 : ℝ) ≤ 2/1000 := sQ'.trans (by norm_num)
    have moveP := (slope_near (T := P) ub vb).2
    have moveQ := (slope_near (T := Q) ub vb).2
    have headP := (slope_near (T := P) vb zb).2
    have headQ := (slope_near (T := Q) vb zb).2
    rw [_root_.sub_zero, abs_of_nonneg v0] at headP headQ
    have a0 := abs_nonneg (dv (argOf (invOf x)) - v)
    have mP : |Erf.poly P (dv (argOf (invOf x))) - Erf.poly P v| ≤ 195/100000*(15/2^48) := moveP.trans (by gcongr)
    have mQ : |Erf.poly Q (dv (argOf (invOf x))) - Erf.poly Q v| ≤ 2/1000*(15/2^48) := moveQ.trans (by gcongr)
    have hP : |Erf.poly P v - Erf.poly P 0| ≤ 195/100000 := headP.trans (by nlinarith)
    have hQ : |Erf.poly Q v - Erf.poly Q 0| ≤ 19/10000 := headQ.trans (by nlinarith)
    have zP : |Erf.poly P 0 - 1| ≤ 1/2^50 := by
      have h := T.same.1
      rw [(poly_head (l := P)).resolve_right nP, dv_val]
      generalize val P.head!.hi + val P.head!.lo = z at h ⊢
      have h' : |((z - 2^149 : ℤ) : ℝ)| ≤ 2^99 := by rw [abs_int]; exact_mod_cast h
      rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at h'
      rw [show (z:ℝ)/2^149 - 1 = ((z:ℝ) - 2^149)/2^149 by field_simp, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity)]
      exact h'.trans (by norm_num)
    have zP := abs_le.mp zP
    have zQ : |Erf.poly Q 0| ≤ 3/8 + 1/2^50 := by
      have h := T.same.2
      rw [(poly_head (l := Q)).resolve_right nQ, dv_val]
      generalize val Q.head!.hi + val Q.head!.lo = z at h ⊢
      have h' : |((z - val c : ℤ) : ℝ)| ≤ 2^99 := by rw [abs_int]; exact_mod_cast h
      push_cast at h'
      have t := abs_add_le (((z:ℝ) - val c)/2^149) (real c)
      rw [show ((z:ℝ) - val c)/2^149 + real c = z/2^149 by unfold real; ring, abs_div ((z:ℝ) - val c), abs_of_pos (by positivity : (0:ℝ) < 2^149)] at t
      have : |(z:ℝ) - val c|/2^149 ≤ 1/2^50 := by rw [div_le_iff₀ (by positivity)]; exact h'.trans (by norm_num)
      linarith
    have qv : |Erf.poly Q v| ≤ 377/1000 := by have := abs_near hQ; norm_num at *; linarith
    have hP := abs_le.mp hP
    have y1 : 1/real x ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) x8
    have y0 : 0 < 1/real x := by positivity
    have ib : |dv (invOf x)| ≤ (1+1/2^40)*(1/8) := by
      have := abs_near ei; rw [abs_of_pos y0] at this; norm_num at *; linarith
    have Fi : Fit ((1+1/2^21)*(1/8)) (invOf x) := Fit.of_ok oi ib (by norm_num) (by norm_num)
    push_cast at FP FQ eP eQ
    obtain ⟨FQ', eQ'⟩ := mul_fit FQ Fi (by norm_num) (by norm_num)
    refine ⟨fit_mono FP (by norm_num), ?_, by norm_num at *; linarith, by norm_num at *; linarith, fit_mono FQ' (by norm_num), ?_, ?_⟩
    · have t := abs_sub_le (dv (evalJ P (argOf (invOf x)))) (Erf.poly P (dv (argOf (invOf x)))) (Erf.poly P v)
      norm_num at *; linarith
    · generalize dv (asif_df_mul (evalJ Q (argOf (invOf x))) (invOf x)) = R at *
      generalize dv (evalJ Q (argOf (invOf x))) = B at *
      generalize dv (invOf x) = I at *
      have t1 := abs_sub_le B (Erf.poly Q (dv (argOf (invOf x)))) (Erf.poly Q v)
      have t2 : |B - Erf.poly Q v| ≤ 1.3/2^48 := by norm_num at *; linarith
      generalize Erf.poly Q v = q at *
      have e : R - q/real x = (R - B*I) + (B - q)*I + q*(I - 1/real x) := by ring
      have s1 := abs_add_le ((R - B*I) + (B - q)*I) (q*(I - 1/real x))
      have s2 := abs_add_le (R - B*I) ((B - q)*I)
      have m1 := mul_le_abs t2 ib
      have m2 := mul_le_abs qv (show |I - 1/real x| ≤ 3.1/2^48*(1/8) by norm_num at *; linarith)
      rw [e]; norm_num at *; linarith
    · rw [abs_div, abs_of_pos x0, div_eq_mul_one_div]
      calc |Erf.poly Q v| * (1/real x) ≤ 377/1000*(1/8) := by gcongr
        _ ≤ _ := by norm_num
  · obtain ⟨bot, F⟩ := far (by omega)
    rw [decide_eq_false h, Bool.cond_false, ite_eq_right h, ite_eq_right h]
    dsimp only
    obtain ⟨F', -⟩ := mulf_fit F T.tail.1 cb (by norm_num) (by norm_num)
    have y1 : 1/real x ≤ 1/2^57 := one_div_le_one_div_of_le (by positivity) bot
    have q1 : |real c/real x| ≤ 3/8*(1/2^57) := by
      rw [abs_div, abs_of_pos x0, div_eq_mul_one_div]; gcongr
    refine ⟨fit_mono (fit_ok (ok_word one_word.1).1) ?_, ?_, by norm_num, by norm_num, fit_mono F' (by norm_num), ?_, q1.trans (by norm_num)⟩
    · change |real 0x3f800000#32| ≤ _; rw [one_word.2]; norm_num
    · rw [one_dv, _root_.sub_self, abs_zero]; positivity
    · have t := fit_dv F'
      have s := abs_sub (dv (asif_df_mul_f (invOf x) c)) (real c/real x)
      norm_num at *; linarith

end AsIfReal.BesselJ
