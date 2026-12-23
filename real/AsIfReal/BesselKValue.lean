import AsIfReal.BesselKSums
import AsIfReal.Logcosh
import AsIfReal.BesselIScaledNear

/-!
The error of the C code for `K_0` below 2.
-/

namespace AsIfReal.BesselK
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK Softsign AsIfReal.Erf
open AsIf.BesselI (evalT nearArg T04)
open AsIfReal.BesselI (fit_ok fit_mono fit_dv real_of_val ok_word near_arg near_table)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem fit_neg {A : ℝ} {r : DF} (h : Fit A r) : Fit A (AsIf.BesselK.neg r) :=
  ⟨finite_neg h.hi, finite_neg h.lo, by unfold AsIf.BesselK.neg; dsimp only; rw [real_neg, abs_neg]; exact h.big,
    by unfold AsIf.BesselK.neg; dsimp only; rw [real_neg, abs_neg]; exact h.small⟩

theorem dv_neg (r : DF) : dv (AsIf.BesselK.neg r) = -dv r := by
  unfold dv AsIf.BesselK.neg; dsimp only; rw [real_neg, real_neg]; ring

/-! ### The logarithm -/

/-- The pair for `log 2`. -/
def ln2P : DF := DF.mk 0x3f317218#32 0xb102e308#32

theorem ln2P_near : Fit 0.693148 ln2P ∧ |dv ln2P - log 2| ≤ 0.3/2^48 := by
  have w : wordsOk ln2P = true := by decide +kernel
  have s : size ln2P ≤ 693148/1000000 := by decide +kernel
  have s : ((size ln2P : ℚ) : ℝ) ≤ ((693148/1000000 : ℚ) : ℝ) := Rat.cast_le.mpr s
  rw [size_real] at s
  refine ⟨fit_mono (BesselI.fit_words w) (s.trans (by norm_num)), ?_⟩
  have e : |coef ln2P - 878668439483319573618263538048/2^100| ≤ 29/100/2^48 := by decide +kernel
  have e : ((|coef ln2P - 878668439483319573618263538048/2^100| : ℚ) : ℝ) ≤ ((29/100/2^48 : ℚ) : ℝ) := Rat.cast_le.mpr e
  rw [Rat.cast_abs, Rat.cast_sub, coef_real] at e
  have l := AsIfReal.Log.ln2_near
  rw [show ((AsIfReal.Log.ln2 : ℤ) : ℝ) = 878668439483319573618263538048 by unfold AsIfReal.Log.ln2; norm_num] at l
  push_cast at e
  generalize dv ln2P = d at *
  generalize log 2 = g at *
  obtain ⟨e1, e2⟩ := abs_le.mp e
  obtain ⟨l1, l2⟩ := abs_le.mp l
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- The range of the argument: up to 1, up to 5/4 and up to 2. -/
def Range (r : ℕ) (x : ℝ) : Prop := (r = 0 ∧ x ≤ 1) ∨ (r = 1 ∧ 1 ≤ x ∧ x ≤ 5/4) ∨ (r = 2 ∧ 5/4 ≤ x)

theorem code_quarter {a : BitVec 32} (small : a.toNat < 2^31) : a.toNat ≤ 0x3fa00000 ↔ real a ≤ 5/4 := by
  have hv : value AsIf.EFT.Lane.F.n 0x3fa00000 = 5*2^147 := by decide +kernel
  rw [Atan.real_of_code small, div_le_iff₀ (by positivity), ← value_le, hv]
  constructor <;> intro h
  · have h : ((value AsIf.EFT.Lane.F.n a.toNat : ℕ) : ℝ) ≤ ((5*2^147 : ℕ) : ℝ) := by exact_mod_cast h
    exact h.trans (by norm_num)
  · have h : ((value AsIf.EFT.Lane.F.n a.toNat : ℕ) : ℝ) ≤ ((5*2^147 : ℕ) : ℝ) := h.trans (by norm_num)
    exact_mod_cast h

theorem code_fin {a : BitVec 32} (h : a.toNat < 0x7f800000) : finite a := by unfold finite; rw [F_sign, F_inf]; omega

theorem word_low {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 2^31) : 1/2^149 ≤ real a := by
  have hv : value AsIf.EFT.Lane.F.n 1 = 1 := by decide +kernel
  have h : value AsIf.EFT.Lane.F.n 1 ≤ value AsIf.EFT.Lane.F.n a.toNat := value_le.mpr a0
  rw [hv] at h
  have h : (1:ℝ) ≤ value AsIf.EFT.Lane.F.n a.toNat := by exact_mod_cast h
  rw [Atan.real_of_code a1]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The sum of the logarithm and `-log 2`. -/
theorem ln_sum {lg : DF} {L E M : ℝ} (hM : |L| = M) (F : Fit (M*(1+1/2^20)+1/8) lg) (small : M ≤ 200) (e : |dv lg - L| ≤ E/2^48) (E1 : E ≤ 2^12) :
    Fit (|L - log 2| *(1+1/2^20) + (M*(1+1/2^20)+1/8+0.693148)/2^10 + 1/2^31) (asif_df_add lg (AsIf.BesselK.neg ln2P)) ∧
    |dv (asif_df_add lg (AsIf.BesselK.neg ln2P)) - (L - log 2)| ≤ (E + 193/64*(M*(1+1/2^20)+1/8+0.693148) + 0.3)/2^48 := by
  obtain ⟨G, g⟩ := ln2P_near
  have G := fit_neg G
  have M0 : 0 ≤ M := by rw [← hM]; exact abs_nonneg _
  have A := (add_fit F G (by norm_num; linarith) (by norm_num; linarith)).2
  have B := add_size F G (by norm_num; linarith) (by norm_num; linarith)
  rw [dv_neg] at A B
  generalize asif_df_add lg (AsIf.BesselK.neg ln2P) = r at *
  clear hM
  have t : |dv lg + -dv ln2P - (L - log 2)| ≤ E/2^48 + 0.3/2^48 := by
    have := abs_sub (dv lg - L) (dv ln2P - log 2)
    rw [show dv lg - L - (dv ln2P - log 2) = dv lg + -dv ln2P - (L - log 2) by ring] at this
    exact this.trans (add_le_add e g)
  constructor
  · refine fit_mono B ?_
    have n := abs_near t
    generalize |dv lg + -dv ln2P| = u at *
    generalize |L - log 2| = w at *
    norm_num at *; linarith
  · have := abs_add_le (dv r - (dv lg + -dv ln2P)) (dv lg + -dv ln2P - (L - log 2))
    rw [show dv r - (dv lg + -dv ln2P) + (dv lg + -dv ln2P - (L - log 2)) = dv r - (L - log 2) by ring] at this
    norm_num [-abs_nonneg] at *; linarith

theorem ln_values : lnA 0 = (1+1/2^20+(1+1/2^20)/2^10, 12502/100000/2^10+1/2^30) ∧ lnE 0 = (73/10+193/64*(1+1/2^20), 22401/10000+193/64*(12502/100000)+3/10) ∧
    lnA 1 = (1+1/2^20-1/2^10, 151131/100000/2^10+1/2^30) ∧ lnE 1 = (-73/10-193/64, 12361/1000+193/64*(151131/100000)+3/10) ∧
    lnA 2 = (1+1/2^20-1/2^10, 151131/100000/2^10+1/2^30) ∧ lnE 2 = (-193/64, 129/10+193/64*(151131/100000)+3/10) := by decide +kernel

/-- The logarithm of a word is small. -/
theorem log_small {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 2^31) : -103.3 ≤ log (real a) := by
  have h := word_low a0 a1
  have p : (0:ℝ) < 1/2^149 := by positivity
  have := log_le_log p h
  rw [one_div, log_inv, log_pow] at this
  have := Real.log_two_lt_d9
  push_cast at *; linarith

/-- **`log (x/2)`**, in terms of `Λ = -log (x/2)`. -/
theorem ln_near {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x40000000) {r : ℕ} (h : Range r (real a)) {Λ : ℝ}
    (hΛ : Λ = -log (real a/2)) :
    Fit ((lnA r).1*Λ + (lnA r).2) (lnHalf a) ∧ |dv (lnHalf a) + Λ| ≤ ((lnE r).1*Λ + (lnE r).2)/2^48 := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) (word_low a0 (by omega))
  have x2 : real a < 2 := by
    have := (BesselI.real_ge (a := a) (by omega) (c := 0x40000000) (v := 2) (by decide +kernel)).not.mp (by omega)
    push_cast at this; exact not_le.mp this
  have low := log_small a0 (by omega)
  have hl : Λ = log 2 - log (real a) := by rw [hΛ, log_div x0.ne' two_ne_zero]; ring
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have eq (r : DF) : dv r + Λ = dv r - (log (real a) - log 2) := by rw [hl]; ring
  have Λ0 : 0 ≤ Λ := by
    have := log_le_log x0 x2.le
    linarith
  have ab : |log (real a) - log 2| = Λ := by rw [abs_sub_comm, ← hl, abs_of_nonneg Λ0]
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := ln_values
  rw [eq]
  change Fit _ (asif_df_add (asif_lgamma_log_df_pos (DF.mk a 0x00000000#32)) (AsIf.BesselK.neg ln2P)) ∧ |dv (asif_df_add _ (AsIf.BesselK.neg ln2P)) - _| ≤ _
  -- the range of `asif_lgamma_log_df_pos` up to 5/4
  have low {M : ℝ} (q : real a ≤ 5/4) (hM : |log (real a)| = M) (M200 : M ≤ 200) :=
    have g := E1.log_near a0 ((code_quarter (by omega)).mpr q)
    have M0 : 0 ≤ M := by rw [← hM]; exact abs_nonneg _
    have F : Fit (M*(1+1/2^20)+1/8) (asif_lgamma_log_df_pos (DF.mk a 0x00000000#32)) := by
      obtain ⟨g1, g2, g3, g4⟩ := g
      refine ⟨g1, g2, ?_, ?_⟩
      · have n := abs_near g3
        have t := abs_add_le (dv (asif_lgamma_log_df_pos (DF.mk a 0x00000000#32))) (-real (asif_lgamma_log_df_pos (DF.mk a 0x00000000#32)).lo)
        rw [abs_neg, show dv (asif_lgamma_log_df_pos (DF.mk a 0x00000000#32)) + -real (asif_lgamma_log_df_pos (DF.mk a 0x00000000#32)).lo =
          real (asif_lgamma_log_df_pos (DF.mk a 0x00000000#32)).hi by unfold dv; ring] at t
        rw [hM] at n g4
        norm_num [-abs_nonneg] at *; linarith
      · rw [hM] at g4
        refine g4.trans ?_
        norm_num; linarith
    ln_sum (E := 7.3*M+7.3) hM F M200 (by rw [← hM]; exact g.2.2.1) (by norm_num; linarith)
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h⟩
  · have L0 : log (real a) ≤ 0 := log_nonpos x0.le h
    obtain ⟨F, e⟩ := low (M := Λ - log 2) (by linarith) (by rw [abs_of_nonpos L0]; linarith) (by linarith)
    rw [ab] at F
    rw [v1, v2]
    push_cast
    generalize log 2 = g at *
    exact ⟨fit_mono F (by norm_num at *; linarith), e.trans (by norm_num at *; linarith)⟩
  · have L0 : 0 ≤ log (real a) := log_nonneg h
    obtain ⟨F, e⟩ := low (M := log 2 - Λ) h' (by rw [abs_of_nonneg L0]; linarith) (by linarith)
    rw [ab] at F
    rw [v3, v4]
    push_cast
    generalize log 2 = g at *
    exact ⟨fit_mono F (by norm_num at *; linarith), e.trans (by norm_num at *; linarith)⟩
  · obtain ⟨o, d⟩ := ok_word (code_fin (a := a) (by omega))
    have big : 1/2^7 ≤ log (real a) := by
      have := Real.le_log_one_add_of_nonneg (x := 1/4) (by norm_num)
      have := this.trans (log_le_log (by norm_num) (show (1:ℝ)+1/4 ≤ real a by linarith))
      norm_num at *; linarith
    obtain ⟨o', e⟩ := Logcosh.table_value o (show 1 ≤ real a by linarith) x2 (by rw [d]; exact big)
    rw [d] at e
    have L0 : 0 ≤ log (real a) := by linarith [show (0:ℝ) < 1/2^7 by positivity]
    have F : Fit ((log 2 - Λ)*(1+1/2^20)+1/8) (asif_lgamma_log_df_pos (DF.mk a 0x00000000#32)) := by
      refine fit_mono (fit_ok o') ?_
      have p := (parts_of o').1
      have n := abs_near e
      rw [abs_of_nonneg L0] at n
      norm_num [-abs_nonneg] at *; linarith
    obtain ⟨F, e⟩ := ln_sum (E := 12.9) (M := log 2 - Λ) (by rw [abs_of_nonneg L0]; linarith) F (by linarith) e (by norm_num)
    rw [ab] at F
    rw [v5, v6]
    push_cast
    generalize log 2 = g at *
    exact ⟨fit_mono F (by norm_num at *; linarith), e.trans (by norm_num at *; linarith)⟩

/-! ### The polynomials -/

/-- The value of a polynomial of the code. -/
theorem trail_value {T : List DF} (ne : T ≠ []) {P Q : ℚ} {w : DF} {u : ℝ} (F : Fit (1+1/2^17) w) (p : (P:ℝ) + 1/2^20 ≤ u)
    (q : u + 1/2^20 ≤ Q) (e : |dv w - u| ≤ 5.06/2^48) (ok : (trail P Q T).ok = true) :
    Fit ((trail P Q T).fit : ℝ) (evalT T w) ∧
    |dv (evalT T w) - Erf.poly T u| ≤ ((trail P Q T).err : ℝ) + ((trail P Q T).dev : ℝ)*(5.06/2^48) ∧ ((trail P Q T).lo : ℝ) ≤ Erf.poly T u := by
  obtain ⟨e1, e2⟩ := abs_le.mp e
  have w1 : (P:ℝ) ≤ dv w := by norm_num at *; linarith
  have w2 : dv w ≤ Q := by norm_num at *; linarith
  have u1 : (P:ℝ) ≤ u := by norm_num at *; linarith
  have u2 : u ≤ Q := by norm_num at *; linarith
  obtain ⟨G, -, g⟩ := trail_near F w1 w2 ne ok
  have d := trail_dev w1 w2 u1 u2 ne
  have d0 : (0:ℝ) ≤ (trail P Q T).dev := by
    have := (abs_nonneg _).trans (trail_dev (u := P) (v := Q) le_rfl (by linarith) (by linarith) le_rfl ne)
    have n : 0 < |(P:ℝ) - Q| := abs_pos.mpr (by norm_num at *; intro h; linarith)
    exact nonneg_of_mul_nonneg_left this n
  refine ⟨G, ?_, (trail_range u1 u2 ne).1⟩
  have t := abs_add_le (dv (evalT T w) - Erf.poly T (dv w)) (Erf.poly T (dv w) - Erf.poly T u)
  rw [show dv (evalT T w) - Erf.poly T (dv w) + (Erf.poly T (dv w) - Erf.poly T u) = dv (evalT T w) - Erf.poly T u by ring] at t
  have := mul_le_mul_of_nonneg_left e d0
  linarith

/-- The two polynomials on a zone. -/
theorem zone_polys {z : Zone} {a : BitVec 32} (fa : finite a) (a0 : 1/2^40 ≤ real a) (a2 : real a ≤ 2) (z0 : (0:ℝ) ≤ z.x0)
    (lo : (z.x0:ℝ) ≤ real a) (hi : real a ≤ z.x1) (o1 : (trailI z).ok = true) (o2 : (trailR z).ok = true) :
    (Fit ((trailI z).fit : ℝ) (evalT T04 (nearArg a)) ∧ |dv (evalT T04 (nearArg a)) - besselI 0 (real a)| ≤ (errI (trailI z) : ℝ)/2^48 ∧
      ((trailI z).lo : ℝ) - 1/2^30 ≤ besselI 0 (real a)) ∧
    (Fit ((trailR z).fit : ℝ) (evalT R0 (restArg a)) ∧ |dv (evalT R0 (restArg a)) - ser cr0 (real a^2/4)| ≤ (errR (trailR z) : ℝ)/2^48 ∧
      ((trailR z).lo : ℝ) - 1/2^30 ≤ ser cr0 (real a^2/4)) := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have s1 : (z.x0:ℝ)^2 ≤ real a^2 := by gcongr
  have s2 : real a^2 ≤ (z.x1:ℝ)^2 := by gcongr
  have s3 : real a^2 ≤ 4 := by nlinarith
  have s4 : 0 < real a^2 := by positivity
  constructor
  · obtain ⟨F, e⟩ := near_arg fa a0 (by linarith)
    obtain ⟨G, g, l⟩ := trail_value (T := T04) (P := z.x0^2/8-1-1/2^20) (Q := z.x1^2/8-1+1/2^20) (by decide) F
      (by push_cast; linarith) (by push_cast; linarith) e o1
    have t := (near_table (u := real a^2/8-1) (by rw [abs_le]; constructor <;> linarith)).1
    rw [show 2*(real a^2/8-1+1) = real a^2/4 by ring, show AsIfReal.BesselI.F 0 (real a^2/4) = besselI 0 (real a) by
      rw [BesselI.besselI_eq, pow_zero, one_mul]] at t
    refine ⟨G, ?_, ?_⟩
    · have k := abs_add_le (dv (evalT T04 (nearArg a)) - Erf.poly T04 (real a^2/8-1)) (Erf.poly T04 (real a^2/8-1) - besselI 0 (real a))
      rw [show dv (evalT T04 (nearArg a)) - Erf.poly T04 (real a^2/8-1) + (Erf.poly T04 (real a^2/8-1) - besselI 0 (real a)) =
        dv (evalT T04 (nearArg a)) - besselI 0 (real a) by ring] at k
      refine k.trans ((add_le_add g t).trans (le_of_eq ?_))
      unfold errI trailI; push_cast; ring
    · have := (abs_le.mp t).2
      unfold trailI
      norm_num at *; linarith
  · obtain ⟨F, e⟩ := rest_arg fa a0 a2
    obtain ⟨G, g, l⟩ := trail_value (T := R0) (P := z.x0^2/2-1-1/2^20) (Q := z.x1^2/2-1+1/2^20) (by decide) F
      (by push_cast; linarith) (by push_cast; linarith) e o2
    have t := rest_table (u := real a^2/2-1) (by rw [abs_le]; constructor <;> linarith)
    rw [show (real a^2/2-1+1)/2 = real a^2/4 by ring] at t
    refine ⟨G, ?_, ?_⟩
    · have k := abs_add_le (dv (evalT R0 (restArg a)) - Erf.poly R0 (real a^2/2-1)) (Erf.poly R0 (real a^2/2-1) - ser cr0 (real a^2/4))
      rw [show dv (evalT R0 (restArg a)) - Erf.poly R0 (real a^2/2-1) + (Erf.poly R0 (real a^2/2-1) - ser cr0 (real a^2/4)) =
        dv (evalT R0 (restArg a)) - ser cr0 (real a^2/4) by ring] at k
      refine k.trans ((add_le_add g t).trans (le_of_eq ?_))
      unfold errR trailR; push_cast; ring
    · have := (abs_le.mp t).2
      unfold trailR
      norm_num at *; linarith

/-! ### The sum -/

/-- `ρ + Λ*I` from pairs for `-Λ`, `I` and `ρ`. -/
theorem join_near {l i r : DF} {Λ I ρ A F G el ei er : ℝ} (hl : Fit A l) (hi : Fit F i) (hr : Fit G r) (Λ0 : 0 ≤ Λ)
    (e1 : |dv l + Λ| ≤ el/2^48) (e2 : |dv i - I| ≤ ei/2^48) (e3 : |dv r - ρ| ≤ er/2^48) (A0 : 1/2^40 ≤ A) (A1 : A ≤ 2^10)
    (F0 : 1/2 ≤ F) (F1 : F ≤ 3) (G0 : 0 ≤ G) (G1 : G ≤ 1) :
    |dv (asif_df_add r (AsIf.BesselK.neg (asif_df_mul l i))) - (ρ + Λ*I)| ≤
      (er + F*(1+1/2^19)*el + Λ*ei + 97/16*(A*F) + 193/64*(G + A*F*(1+1/2^19)))/2^48 ∧
    Fit ((|ρ + Λ*I| + (er + F*(1+1/2^19)*el + Λ*ei + 97/16*(A*F))/2^48)*(1+1/2^20) + (G + A*F*(1+1/2^19))/2^10)
      (asif_df_add r (AsIf.BesselK.neg (asif_df_mul l i))) := by
  have a0 : 1/2^41 ≤ A*F := by
    calc (1:ℝ)/2^41 = 1/2^40*(1/2) := by norm_num
      _ ≤ _ := by gcongr
  have a1 : A*F ≤ 2^12 := by
    calc A*F ≤ 2^10*3 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨P, p⟩ := mul_fit hl hi ((by norm_num : (1:ℝ)/2^60 ≤ 1/2^41).trans a0) (a1.trans (by norm_num))
  have P := fit_neg P
  have T0 : 1/2^60 ≤ G + A*F*(1+1/2^19) := by norm_num at *; linarith
  have T1 : G + A*F*(1+1/2^19) ≤ 2^60 := by norm_num at *; linarith
  have s := (add_fit hr P T0 T1).2
  have z := add_size hr P T0 T1
  rw [dv_neg] at s z
  have q : |dv l*dv i + Λ*I| ≤ (F*(1+1/2^19)*el + Λ*ei)/2^48 := by
    have b := fit_dv hi
    have k := mul_le_abs e1 b
    have m := mul_le_abs (le_of_eq (abs_of_nonneg Λ0)) e2
    have t := abs_sub ((dv l + Λ)*dv i) (Λ*(dv i - I))
    rw [show (dv l + Λ)*dv i - Λ*(dv i - I) = dv l*dv i + Λ*I by ring] at t
    have el0 : 0 ≤ el/2^48 := (abs_nonneg _).trans e1
    have : el/2^48*((1+1/2^23)*F) ≤ el/2^48*((1+1/2^19)*F) := by gcongr <;> norm_num
    refine t.trans ((add_le_add k m).trans ?_)
    calc _ ≤ el/2^48*((1+1/2^19)*F) + Λ*(ei/2^48) := by linarith
      _ = _ := by ring
  have v : |dv r + -dv (asif_df_mul l i) - (ρ + Λ*I)| ≤ (er + F*(1+1/2^19)*el + Λ*ei + 97/16*(A*F))/2^48 := by
    have t1 := abs_sub (dv r - ρ) (dv (asif_df_mul l i) - dv l*dv i)
    have t2 := abs_sub (dv r - ρ - (dv (asif_df_mul l i) - dv l*dv i)) (dv l*dv i + Λ*I)
    rw [show dv r - ρ - (dv (asif_df_mul l i) - dv l*dv i) - (dv l*dv i + Λ*I) = dv r + -dv (asif_df_mul l i) - (ρ + Λ*I) by ring] at t2
    calc _ ≤ er/2^48 + (6+1/2^4)/2^48*(A*F) + (F*(1+1/2^19)*el + Λ*ei)/2^48 := by linarith
      _ = _ := by ring
  generalize asif_df_add r (AsIf.BesselK.neg (asif_df_mul l i)) = w at *
  constructor
  · have t := abs_add_le (dv w - (dv r + -dv (asif_df_mul l i))) (dv r + -dv (asif_df_mul l i) - (ρ + Λ*I))
    rw [show dv w - (dv r + -dv (asif_df_mul l i)) + (dv r + -dv (asif_df_mul l i) - (ρ + Λ*I)) = dv w - (ρ + Λ*I) by ring] at t
    refine t.trans ((add_le_add s v).trans (le_of_eq (by ring)))
  · refine fit_mono z ?_
    have := mul_le_mul_of_nonneg_right (abs_near v) (show (0:ℝ) ≤ 1+1/2^20 by norm_num)
    linarith

/-- The bound of an error by the value. -/
theorem under_sound {i q : Trail} {k : ℕ} {a b κ : ℚ} (h : under i q k a b κ = true) {Λ I ρ K : ℝ} (Λ0 : 0 ≤ Λ)
    (hI : (i.lo:ℝ) - 1/2^30 ≤ I) (hρ : (q.lo:ℝ) - 1/2^30 ≤ ρ) (i0 : (1:ℝ)/2 ≤ i.lo) (e : K = ρ + Λ*I) (hK : (k:ℝ)/2^20 ≤ K) :
    a*Λ + b ≤ κ*K := by
  simp only [AsIf.BesselK.under, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 : (0:ℝ) ≤ a := by exact_mod_cast h1
  have p : (0:ℝ) < i.lo - 1/2^30 := by norm_num at *; linarith
  have h2 : (((a/(i.lo-1/2^30) : ℚ)) : ℝ) ≤ κ := Rat.cast_le.mpr h2
  have h3 : ((b - a/(i.lo-1/2^30)*(q.lo-1/2^30) : ℚ) : ℝ) ≤ (((κ-a/(i.lo-1/2^30))*(k/2^20) : ℚ) : ℝ) := Rat.cast_le.mpr h3
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = a/(i.lo-1/2^30) := ⟨_, rfl⟩
  have c : ((a/(i.lo-1/2^30) : ℚ) : ℝ) = α := by rw [hα]; push_cast; ring
  have h3 : b - α*(q.lo-1/2^30) ≤ (κ-α)*(k/2^20) := by
    rw [← c]; push_cast at h3 ⊢; exact h3
  rw [c] at h2
  have α0 : 0 ≤ α := by rw [hα]; positivity
  have ea : (a:ℝ) = α*(i.lo-1/2^30) := by rw [hα, div_mul_cancel₀ _ p.ne']
  have s1 : α*(i.lo-1/2^30)*Λ ≤ α*(Λ*I) := by
    calc _ = α*(Λ*(i.lo-1/2^30)) := by ring
      _ ≤ _ := by gcongr
  have s2 : α*(q.lo-1/2^30) ≤ α*ρ := by gcongr
  have s3 : (κ-α)*(k/2^20) ≤ (κ-α)*K := mul_le_mul_of_nonneg_left hK (by linarith)
  have s4 : α*K = α*ρ + α*(Λ*I) := by rw [e]; ring
  rw [ea]
  linarith

end AsIfReal.BesselK
