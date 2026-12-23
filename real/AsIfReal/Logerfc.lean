import AsIfReal.LogerfcNear
import AsIf.MathCore.LogerfcAll
import AsIf.MathCore.LogerfcCover

/-! `as_if_logerfcf_cr` is correctly rounded. -/

set_option autoImplicit false

namespace AsIfReal.Logerfc
open AsIf AsIf.Sigmoid1 AsIf.Logerfc AsIf.Mills AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Poly Real Softsign AsIfReal.Erf AsIfReal.Sigmoid1
open AsIf.Sweep (forceNat_eq)
open AsIf.Erfcx (oddFact)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Bounds of the error function -/

section Bounds
open AsIf.Erf (exactT erfList)
open AsIf.Arc (lineFrom)

theorem erf_upper {a : ℝ} (a0 : 0 ≤ a) : erf a ≤ 1.12838*a :=
  (erf_below a0).trans (mul_le_mul_of_nonneg_right factor_sharp.2 a0)

theorem erf_lower {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : 1.128379*(a - a^3/3) ≤ erf a := by
  have l := (abs_le.mp (erf_linear a0)).1
  have c : 0 ≤ a - a^3/3 := by
    have : a^3 ≤ a := by
      calc a^3 = a*a^2 := by ring
        _ ≤ a*1 := by gcongr; exact pow_le_one₀ a0 a1
        _ = a := mul_one a
    linarith
  have k := mul_le_mul_of_nonneg_right factor_sharp.1 c
  have e : 2/√π*(a - a^3/3) = 2/√π*a - 2/√π*(a^3/3) := by ring
  linarith

/-- The sum of the exact series at `m/2^g`, and its error. -/
def erfS (g m : ℕ) : ℤ := (m:ℤ)*eval (lineFrom (2*(g+2)) 89 erfList) ((m*m : ℕ) : ℤ)
def erfR (g m : ℕ) : ℤ := ((m*2^(exactT g-g-96) : ℕ) : ℤ)

/-- `p/10^6 ≤ erf (m/2^g) ≤ q/10^6`. -/
def erfIn (g m : ℕ) (p q : ℤ) : Bool := Nat.ble m (2^(g+2)) &&
  (decide (p*((2^(exactT g) : ℕ) : ℤ) ≤ 10^6*(erfS g m - erfR g m)) &&
    decide (10^6*(erfS g m + erfR g m) ≤ q*((2^(exactT g) : ℕ) : ℤ)))

theorem erf_in {g m : ℕ} {p q : ℤ} (h : erfIn g m p q = true) :
    (p:ℝ)/10^6 ≤ erf ((m:ℝ)/2^g) ∧ erf ((m:ℝ)/2^g) ≤ (q:ℝ)/10^6 := by
  unfold erfIn at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨le, h1, h2⟩ := h
  have e := AsIfReal.Erff.exact_near le
  change |_ - ((erfS g m : ℤ) : ℝ)/_| ≤ ((erfR g m : ℤ) : ℝ)/_ at e
  generalize erfS g m = S at *
  generalize erfR g m = R at *
  have h1 := (Int.cast_le (R := ℝ)).mpr h1
  have h2 := (Int.cast_le (R := ℝ)).mpr h2
  push_cast at h1 h2
  have P : (0:ℝ) < 2^(exactT g) := by positivity
  generalize (2:ℝ)^(exactT g) = T at *
  have e := abs_le.mp e
  have a : (p:ℝ)/10^6 ≤ S/T - R/T := by rw [← sub_div, div_le_div_iff₀ (by positivity) P]; linarith
  have b : (S:ℝ)/T + R/T ≤ q/10^6 := by rw [← add_div, div_le_div_iff₀ P (by positivity)]; linarith
  constructor <;> linarith [e.1, e.2]

/-- A bound of a logarithm by a rational power. -/
theorem log_floor {u q : ℝ} (u0 : 0 < u) (q1 : q ≤ 64) (h : u ≤ (1 - q/64)^64) : q ≤ -log u := by
  have a : (1 - q/64)^64 ≤ exp (-q) := by
    have b := add_one_le_exp (-(q/64))
    calc (1 - q/64)^64 ≤ (exp (-(q/64)))^64 := pow_le_pow_left₀ (by linarith) (by linarith) 64
      _ = exp (-q) := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have := log_le_log u0 (h.trans a)
  rw [log_exp] at this
  linarith

end Bounds

/-! ### The pairs of the code -/

section Pairs
open Softplus (Rel)
open AsIf.Erf (headT segT segSum segNo headSum horner reach pairErr head_reach head_ok headGap segGap segErr seg_ok seg_length)
open AsIf.Erfc (tailRatio headProd)
open AsIf.Erfcx (fracPair negPair)
open AsIfReal.Erff (seg_room segGap')
open AsIfReal.Erfcf (sg seg_pair)

variable {a : W}

/-- The last word before a bound. -/
theorem word_below (x0 : 0 ≤ real a) {C : ℕ} (C0 : 0 < C) (h : real a < (value F.n C : ℝ)/2^149) :
    real a ≤ (value F.n (C-1) : ℝ)/2^149 := by
  have P : (0:ℝ) < 2^149 := by positivity
  have r : real a = (value F.n (a.toNat % 2^31) : ℝ)/2^149 := by
    rw [← abs_of_nonneg x0]
    unfold real
    rw [abs_div, abs_int, abs_of_pos P, (val_code a).1]
  rw [r] at h ⊢
  rw [div_lt_div_iff_of_pos_right P, Nat.cast_lt] at h
  have c : a.toNat % 2^31 < C := by
    by_contra n
    have := value_le.mpr (not_lt.mp n)
    omega
  have : value F.n (a.toNat % 2^31) ≤ value F.n (C-1) := value_le.mpr (by omega)
  have : (value F.n (a.toNat % 2^31) : ℝ) ≤ value F.n (C-1) := by exact_mod_cast this
  gcongr

theorem below_half (x0 : 0 ≤ real a) (x1 : real a < 1/2) : real a ≤ 1/2*(1-1/2^24) := by
  have h := word_below x0 (C := 0x3f000000) (by decide) (x1.trans_eq (by
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel]; push_cast; norm_num))
  rw [show value F.n (0x3f000000-1) = (2^24-1)*2^124 by decide +kernel] at h
  refine h.trans (le_of_eq ?_)
  push_cast; norm_num

theorem rel_of {r : DF} {V δ : ℝ} (o : Ok r) (V0 : 0 ≤ V) (h : |dv r - V| ≤ δ/2^48*V) : Rel r V δ := ⟨o, by rwa [abs_of_nonneg V0]⟩

/-- `erf a` below 1/2. -/
theorem head_rel (fa : finite a) (x0 : 1/2^26 ≤ real a) (x1 : real a ≤ 1/2*(1-1/2^24)) :
    Rel (headSum a) (erf (real a)) 7.4 := by
  obtain ⟨-, near, l1, l2⟩ := AsIfReal.Erfcx.head_near' (neg := false) fa fa (by rfl) x0 x1
  obtain ⟨X, hX⟩ : ∃ X, X = real a := ⟨_, rfl⟩
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have H := head_near head_ok (x := real a) xp.le (x1.trans (by norm_num))
  have near : |dv (headSum a) - erf (real a)| ≤ real a*(30635/2^60) := by
    have e : dv (headSum a) - erf (real a) = dv (headProd a a) + sg false*erf (real a) := by
      simp only [sg, Bool.cond_false]; rw [show headProd a a = headSum a from rfl]; ring
    rw [e]; exact near
  refine rel_of ?_ (by linarith) (near.trans ?_)
  swap
  · have : real a ≤ erf (real a)/1.02 := by rw [le_div_iff₀ (by norm_num)]; linarith
    calc real a*(30635/2^60) ≤ erf (real a)/1.02*(30635/2^60) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ erf (real a) := by linarith
        norm_num; linarith
  clear near
  have P1 : 1 ≤ Erf.poly headT (real a^2) := by
    by_contra c
    have c := not_le.mp c
    have h1 := (abs_le.mp H).1
    have h2 : real a*Erf.poly headT (real a^2) ≤ real a*1 := by gcongr
    have h3 : real a*((headGap + 2^38)/2^130) ≤ real a*(1/100) := mul_le_mul_of_nonneg_left (by unfold headGap; norm_num) xp.le
    linarith
  have P2 : Erf.poly headT (real a^2) ≤ 12/10 := by
    by_contra c
    have c := not_le.mp c
    have h1 := (abs_le.mp H).2
    have h2 : real a*(12/10) ≤ real a*Erf.poly headT (real a^2) := by gcongr
    have h3 : real a*((headGap + 2^38)/2^130) ≤ real a*(1/100) := mul_le_mul_of_nonneg_left (by unfold headGap; norm_num) xp.le
    linarith
  clear H l1 l2
  rw [← hX] at x0 x1 xp P1 P2
  have sq : X*X ≤ (1/2*(1-1/2^24))^2 := by rw [← pow_two]; gcongr
  have sq0 : 0 ≤ X*X := by positivity
  obtain ⟨f1, f2, s, p1, p2⟩ := prod_real fa fa (by rw [← hX, abs_of_nonneg sq0]; linarith [show ((1:ℝ)/2*(1-1/2^24))^2 ≤ 2^99 by norm_num])
  rw [← hX, abs_of_nonneg sq0] at p1 p2
  rw [← hX] at s
  have q : Fit (1/4) (asif_df_2prod a a) := by
    have n := abs_near p1
    rw [abs_of_nonneg sq0] at n
    refine ⟨f1, f2, by norm_num at *; linarith, by norm_num at *; linarith⟩
  unfold headSum
  generalize asif_df_2prod a a = w at *
  have hx : |X^2| ≤ ((1/4 : ℚ) : ℝ)*(1+1/2^20) := by
    rw [abs_of_nonneg (by positivity), pow_two]; push_cast; linarith [show ((1:ℝ)/2*(1-1/2^24))^2 ≤ 1/4*(1+1/2^20) by norm_num]
  have step : ∀ {r : DF} {A : ℝ}, Fit A r → 1/2^60 ≤ A*((1/4 : ℚ) : ℝ) → A*((1/4 : ℚ) : ℝ) ≤ 2^60 →
      Fit (A*((1/4 : ℚ) : ℝ)*(1+1/2^19)) (asif_df_mul r w) ∧
        |dv (asif_df_mul r w) - dv r*X^2| ≤ (pairErr : ℝ)/2^48*(A*((1/4 : ℚ) : ℝ)) := by
    intro r A F l u
    push_cast at l u ⊢
    obtain ⟨G, e⟩ := mul_fit F q l u
    refine ⟨G, ?_⟩
    have A0 : 0 ≤ A := by linarith [show (0:ℝ) < 1/2^60 by positivity]
    have t := abs_add_le (dv (asif_df_mul r w) - dv r*dv w) (dv r*(dv w - X*X))
    rw [show dv (asif_df_mul r w) - dv r*dv w + dv r*(dv w - X*X) = dv (asif_df_mul r w) - dv r*X^2 by ring] at t
    have k := mul_le_abs F.size.1 s
    unfold pairErr
    push_cast
    norm_num [-abs_mul] at *; linarith
  obtain ⟨r0, r1, r2, r3⟩ := head_reach
  obtain ⟨-, e⟩ := horner_near (f := fun p => asif_df_mul p w) (l := headT) hx step (by unfold headT; decide) r0
  have r1 : ((reach (1/4) pairErr headT).2.1 : ℝ) ≤ 123/100 := ((Rat.cast_le (K := ℝ)).mpr r1).trans_eq (by norm_num)
  have r3 : ((reach (1/4) pairErr headT).2.2 : ℝ) ≤ 19291/2^60 := ((Rat.cast_le (K := ℝ)).mpr r3).trans_eq (by norm_num)
  have e := abs_le.mp (e.trans r3)
  have norm : ∃ z, Alg.Pair z (horner (fun p => asif_df_mul p w) headT) := by
    obtain ⟨c, d, l, hl⟩ : ∃ c d l, headT = c::d::l := ⟨_, _, _, rfl⟩
    rw [hl] at r0 r1 r3 P1 ⊢
    exact horner_norm hx step (by unfold pairErr; norm_num) r0 (r1.trans (by norm_num)) (r3.trans (by norm_num))
      (le_trans (by norm_num; linarith) (le_abs_self _))
  obtain ⟨z, pz⟩ := norm
  have o := (ok_of_pair pz).1
  generalize horner (fun p => asif_df_mul p w) headT = h at *
  generalize Erf.poly headT (X^2) = P at *
  have R0 : Rel h (dv h) 0 := ⟨o, by simp⟩
  have h1 : 99/100 ≤ dv h := by norm_num at e ⊢; linarith [e.1]
  have h2 : dv h ≤ 13/10 := by norm_num at e ⊢; linarith [e.2]
  have m1 : 99/100*(1/2^26) ≤ dv h*real a := by rw [← hX]; gcongr
  have m2 : dv h*real a ≤ 13/10*1 := by rw [← hX]; gcongr; norm_num at x1 ⊢; linarith
  have m0 : 0 ≤ dv h*real a := le_trans (by positivity) m1
  exact (R0.mulf (q := a) (Q := real a) (ε := 0) (τ := 2.002) fa (by simp) (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg m0]; exact le_trans (by norm_num) m1) (by rw [abs_of_nonneg m0]; exact m2.trans (by norm_num)) (by norm_num)).ok

theorem erf_one_low : 842/1000 ≤ erf 1 := by
  have h := (erf_in (g := 0) (m := 1) (p := 842000) (q := 843000) (by decide +kernel)).1
  norm_num at h ⊢; linarith

/-- `erf a` between 1/2 and 2. -/
theorem seg_rel {s : ℕ} (hs : s ≤ 2) (fa : finite a) (a1 : ((s:ℝ)+1)/2 ≤ real a) (a2 : real a < ((s:ℝ)+2)/2) :
    Rel (segSum (segNo a) a) (erf (real a)) (cond (Nat.beq s 0) 9.8 5) := by
  have P : (0:ℝ) < 2^149 := by positivity
  have lo : ((s:ℤ)+1)*2^148 ≤ val a := by
    unfold real at a1
    rw [le_div_iff₀ P] at a1
    have : ((((s:ℤ)+1)*2^148 : ℤ) : ℝ) ≤ val a := by push_cast; calc _ = ((s:ℝ)+1)/2*2^149 := by ring
                                                                    _ ≤ _ := a1
    exact_mod_cast this
  have hi : val a < ((s:ℤ)+2)*2^148 := by
    unfold real at a2
    rw [div_lt_iff₀ P] at a2
    have : (val a : ℝ) < ((((s:ℤ)+2)*2^148 : ℤ) : ℝ) := by push_cast; calc _ < ((s:ℝ)+2)/2*2^149 := a2
                                                                      _ = _ := by ring
    exact_mod_cast this
  have s6 : s ≤ 6 := by omega
  obtain ⟨-, -, sum⟩ := AsIfReal.Erff.seg_sum s6 fa lo hi
  have fit := seg_ok s s6
  have len := seg_length s s6
  obtain ⟨w1, -, -⟩ := seg_room s s6
  have w1 : ((segGap.getD s 0 : ℕ) : ℝ) + 2^36 ≤ (segGap'.getD s 0 : ℕ)*2^68 := by exact_mod_cast w1
  have near := seg_near fit s6 len (u := real a - (2*s+3)/4) (by rw [abs_le]; constructor <;> linarith)
  rw [show ((2*s+3)/4 + (real a - (2*s+3)/4) : ℝ) = real a by ring] at near
  have near : |Erf.poly (segT s) (real a - (2*s+3)/4) - erf (real a)| ≤ (segGap'.getD s 0 : ℕ)/2^60 := by
    refine near.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (((segGap.getD s 0 : ℕ) : ℝ) + 2^36)*2^60 ≤ ((segGap'.getD s 0 : ℕ)*2^68)*2^60 := by gcongr
      _ = _ := by ring
  have errs : segGap'.getD s 0 + segErr.getD s 0 ≤ cond (Nat.beq s 0) 20849 17017 := by interval_cases s <;> decide
  have errs : ((segGap'.getD s 0 : ℕ) : ℝ) + (segErr.getD s 0 : ℕ) ≤ (cond (Nat.beq s 0) 20849 17017 : ℕ) := by exact_mod_cast errs
  have E0 : (0:ℝ) ≤ (segErr.getD s 0 : ℕ) := Nat.cast_nonneg _
  have low : cond (Nat.beq s 0) 0.52 0.842 ≤ erf (real a) := by
    interval_cases s
    · refine le_trans ?_ (AsIfReal.Erfcf.erf_half.trans (erf_strictMono.monotone (by norm_num at a1 ⊢; linarith)))
      norm_num
    all_goals
      refine le_trans ?_ (erf_one_low.trans (erf_strictMono.monotone (by norm_num at a1 ⊢; linarith)))
      norm_num
  have t1 := abs_add_le (dv (segSum (segNo a) a) - Erf.poly (segT s) (real a - (2*s+3)/4))
    (Erf.poly (segT s) (real a - (2*s+3)/4) - erf (real a))
  rw [sub_add_sub_cancel] at t1
  have t1 : |dv (segSum (segNo a) a) - erf (real a)| ≤ (cond (Nat.beq s 0) 20849 17017 : ℕ)/2^60 := by
    refine t1.trans ((add_le_add sum near).trans ?_)
    rw [← add_div]; gcongr; linarith
  have low' : 0.52 ≤ erf (real a) := le_trans (by interval_cases s <;> norm_num) low
  have n1 : ((cond (Nat.beq s 0) 20849 17017 : ℕ) : ℝ) ≤ 20849 := by interval_cases s <;> norm_num
  have k1 : ((segGap'.getD s 0 : ℕ) : ℝ)/2^60 ≤ 20849/2^60 := by gcongr; linarith
  have near' := abs_le.mp near
  obtain ⟨z, pz⟩ := seg_pair s6 fa lo hi (by refine le_trans ?_ (le_abs_self _); norm_num at *; linarith)
  refine rel_of (ok_of_pair pz).1 (by norm_num at low' ⊢; linarith) (t1.trans ?_)
  clear t1 near near' sum k1 errs w1 fit len pz lo hi
  interval_cases s <;> simp only [Nat.beq, Bool.cond_true, Bool.cond_false] at * <;> norm_num at * <;> linarith

theorem erf_pair (fa : finite a) (x0 : 1/2^26 ≤ real a) (x1 : real a < 2) :
    Rel (erfPair a) (erf (real a)) (cond (decide (1/2 ≤ real a ∧ real a < 1)) 9.8 7.4) := by
  have half : real 0x3f000000#32 = 1/2 := by unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; push_cast; norm_num
  have t : flt a 0x3f000000#32 = decide (real a < 1/2) := by
    rw [← half]; exact AsIfReal.Exprel.flt_real fa (by unfold finite; decide +kernel)
  unfold erfPair
  by_cases c : real a < 1/2
  · rw [t, decide_eq_true c, Bool.cond_true, decide_eq_false (fun h => absurd c (not_lt.mpr h.1)), Bool.cond_false]
    exact head_rel fa x0 (below_half (le_trans (by positivity) x0) c)
  · have c := not_lt.mp c
    rw [t, decide_eq_false (not_lt.mpr c), Bool.cond_false]
    by_cases d : real a < 1
    · rw [decide_eq_true ⟨c, d⟩, Bool.cond_true]
      exact seg_rel (s := 0) (by omega) fa (by norm_num at c ⊢; linarith) (by norm_num at d ⊢; linarith)
    · rw [decide_eq_false (fun h => d h.2), Bool.cond_false]
      have d := not_lt.mp d
      by_cases e : real a < 3/2
      · exact (seg_rel (s := 1) (by omega) fa (by norm_num at d ⊢; linarith) (by norm_num at e ⊢; linarith)).mono (by
          change (5:ℝ) ≤ _; norm_num)
      · exact (seg_rel (s := 2) (by omega) fa (by norm_num at e ⊢; linarith) (by norm_num at x1 ⊢; linarith)).mono (by
          change (5:ℝ) ≤ _; norm_num)

end Pairs

/-! ### The logarithm of a pair with a relative error -/

section Logs
open Softplus (Rel)
variable {y : DF} {S τ : ℝ}

theorem low_code {h : W} {N : ℕ} (N26 : N ≤ 26) (lo : 1/2^N ≤ real h) (hi : real h < 1) :
    ∃ n m, 1 ≤ n ∧ n ≤ N ∧ m < 2^23 ∧ h.toNat = (127-n)*2^23 + m := by
  have P : (0:ℝ) < 2^149 := by positivity
  have pos : 0 < real h := lt_of_lt_of_le (by positivity) lo
  have s : h.toNat < 2^31 := by
    by_contra n
    have c := (val_code h).2.2 (not_lt.mp n)
    have : real h ≤ 0 := by unfold real; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast c) P.le
    linarith
  have r : real h = (value F.n h.toNat : ℝ)/2^149 := by
    rw [← abs_of_pos pos]
    unfold real
    rw [abs_div, abs_int, abs_of_pos P, (val_code h).1, Nat.mod_eq_of_lt s]
  have c1 : (127-N)*2^23 ≤ h.toNat := by
    rw [← value_le, value_fields (by omega), show (127-N)*2^23 % 2^23 = 0 by omega, show (127-N)*2^23/2^23 - 1 = 126-N by omega]
    rw [r, div_le_div_iff₀ (by positivity) P, one_mul] at lo
    have e : (2:ℝ)^149 = ((2^23+0)*2^(126-N))*2^N := by rw [add_zero, ← pow_add, ← pow_add]; congr 1; omega
    rw [e] at lo
    exact_mod_cast le_of_mul_le_mul_right lo (by positivity)
  have c2 : h.toNat < 127*2^23 := by
    by_contra n
    have n := value_le.mpr (not_lt.mp n)
    rw [show value F.n (127*2^23) = 2^149 by decide +kernel] at n
    have n : ((2:ℝ)^149) ≤ value F.n h.toNat := by exact_mod_cast n
    rw [r, div_lt_one P] at hi
    linarith
  exact ⟨127 - h.toNat/2^23, h.toNat%2^23, by omega, by omega, by omega, by omega⟩

/-- **`asif_log_df` of a value below 1.** -/
theorem log_rel {N : ℕ} (R : Rel y S τ) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 2^10) (N26 : N ≤ 26) (S0 : 1.001/2^N ≤ S) (S1 : S ≤ 0.98) :
    Ok (asif_log_df y 0#32) ∧ |dv (asif_log_df y 0#32) - log S| ≤ ((15*(N+1)+11.4)/2 + 1.0002*τ)/2^48 := by
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) S0
  obtain ⟨H1, H2⟩ := R.hi (τ1.trans (by norm_num))
  have err := R.err
  have small := R.ok.small
  rw [abs_of_pos Sp] at H1 H2 err
  have rough : |dv y - S| ≤ 1/2^38*S := err.trans (mul_le_mul_of_nonneg_right (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at τ1 ⊢; linarith) Sp.le)
  have rough := abs_le.mp rough
  have pos : 0 < real y.hi := by
    by_contra n
    have n := not_lt.mp n
    have c := (abs_le.mp small).2
    rw [abs_of_nonpos n] at c
    have b := rough.1
    unfold dv at b
    norm_num at b c; linarith
  rw [abs_of_pos pos] at H1 H2
  have lo : 1/2^N ≤ real y.hi := by
    refine le_trans ?_ H1
    calc (1:ℝ)/2^N ≤ (1 - 1/2^22)*(1.001/2^N) := by
          rw [← mul_div_assoc]; gcongr; norm_num
      _ ≤ _ := by gcongr
  obtain ⟨n, m, n1, n2, m23, code⟩ := low_code N26 lo (by norm_num at H2 ⊢; linarith)
  obtain ⟨near, good⟩ := log_low_real R.ok n1 (by omega) code m23 (fun e => by
    by_contra c
    have h := high_low (h := y.hi) (n := n) (by omega) code m23
    have : (8192000:ℝ) ≤ m := by exact_mod_cast not_lt.mp c
    rw [h, e] at H2
    norm_num at H2; linarith)
  have D0 : 0 < dv y := by norm_num at rough ⊢; linarith [rough.1]
  refine ⟨good ?_, ?_⟩
  · refine le_trans ?_ (neg_le_abs _)
    have b := log_le_sub_one_of_pos D0
    norm_num at rough b ⊢; linarith [rough.2]
  have cl := Log.log_close (a := dv y) (b := S) (B := 0.9999*S) (by linarith) (by norm_num at rough ⊢; linarith [rough.1])
    (by linarith) err
  rw [show τ/2^48*S/(0.9999*S) = τ/0.9999/2^48 by field_simp] at cl
  have a := abs_add_le (dv (asif_log_df y 0#32) - log (dv y)) (log (dv y) - log S)
  rw [sub_add_sub_cancel] at a
  have ratio : τ/0.9999/2^48 ≤ 1.0002*τ/2^48 := by gcongr; rw [div_le_iff₀ (by norm_num)]; linarith
  have nN : (15*((n:ℝ)+1)+11.4)/2^49 ≤ (15*(N+1)+11.4)/2/2^48 := by
    have : (n:ℝ) ≤ N := by exact_mod_cast n2
    rw [div_div, show (2:ℝ)*2^48 = 2^49 by norm_num]; gcongr
  rw [add_div]
  linarith

/-- `asif_log_df` between 1 and 2. -/
theorem log_rel_one (R : Rel y S τ) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 2^10) (S0 : 1.02 ≤ S) (S1 : S ≤ 1.99) :
    Ok (asif_log_df y 0#32) ∧ |dv (asif_log_df y 0#32) - log S| ≤ (23 + 1.0002*τ)/2^48 := by
  have Sp : 0 < S := by linarith
  obtain ⟨H1, H2⟩ := R.hi (τ1.trans (by norm_num))
  have err := R.err
  have small := R.ok.small
  rw [abs_of_pos Sp] at H1 H2 err
  have rough : |dv y - S| ≤ 1/2^38*S := err.trans (mul_le_mul_of_nonneg_right (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at τ1 ⊢; linarith) Sp.le)
  have rough := abs_le.mp rough
  have pos : 0 < real y.hi := by
    by_contra n
    have n := not_lt.mp n
    have c := (abs_le.mp small).2
    rw [abs_of_nonpos n] at c
    have b := rough.1
    unfold dv at b
    norm_num at b c; linarith
  rw [abs_of_pos pos] at H1 H2
  obtain ⟨m, m23, code, rm⟩ := Softplus.fields_of R.ok.hi (by norm_num at H1 ⊢; linarith) (by norm_num at H2 ⊢; linarith)
  have D0 : 0 < dv y := by norm_num at rough ⊢; linarith [rough.1]
  obtain ⟨good, near⟩ := Asinh.log_real R.ok (e := 0) (m := m) (k := 0) (by rw [code]) m23 (.inl (by omega)) (by omega) (fun _ => by
    by_contra c
    have : (m:ℝ) ≤ 2^16 := by exact_mod_cast (not_le.mp c).le
    rw [rm] at H1
    norm_num at H1; linarith) (by
    rw [Nat.cast_zero, zero_mul, add_zero]
    have b := one_sub_inv_le_log_of_pos D0
    have d : (dv y)⁻¹ ≤ (1.01:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by norm_num at rough ⊢; linarith [rough.1])
    norm_num at b d ⊢; linarith)
  rw [Nat.cast_zero, zero_mul, add_zero] at near
  refine ⟨good, ?_⟩
  change |dv (asif_log_df y 0#32) - _| ≤ _ at near
  have cl := Log.log_close (a := dv y) (b := S) (B := 0.9999*S) (by linarith) (by norm_num at rough ⊢; linarith [rough.1])
    (by linarith) err
  rw [show τ/2^48*S/(0.9999*S) = τ/0.9999/2^48 by field_simp] at cl
  have a := abs_add_le (dv (asif_log_df y 0#32) - log (dv y)) (log (dv y) - log S)
  rw [sub_add_sub_cancel] at a
  have ratio : τ/0.9999/2^48 ≤ 1.0002*τ/2^48 := by gcongr; rw [div_le_iff₀ (by norm_num)]; linarith
  have near : |dv (asif_log_df y 0#32) - log (dv y)| ≤ 23/2^48 := near.trans (by norm_num)
  rw [add_div]
  linarith

end Logs

/-! ### The tail -/

section Tail
open Softplus (Rel)
open AsIf.Erfcx (fracPair negPair)
variable {a : W}

/-- `erfcx a` between 3/2 and 10. -/
theorem ratio_rel (fa : finite a) (x0 : 3/2 ≤ real a) (x1 : real a < 10) : Rel (ratioPair a) (erfcx (real a)) 26.5 := by
  have t : flt a 0x41200000#32 = decide (real a < 10) := by
    rw [AsIfReal.Exprel.flt_real fa (by unfold finite; decide +kernel), show real 0x41200000#32 = 10 by
      unfold real; rw [show val 0x41200000#32 = 5*2^150 by decide +kernel]; push_cast; norm_num]
  unfold ratioPair
  rw [t, decide_eq_true x1, Bool.cond_true]
  obtain ⟨o, h, -, -⟩ := AsIfReal.Erfcx.ratio_value fa x0 (by linarith)
  exact rel_of o (erfcx_pos _).le (h.trans (le_of_eq (by ring)))

/-- From 10 on. -/
theorem ratio_far (fa : finite a) (x0 : 10 ≤ real a) (x1 : real a < 2^25) : Rel (ratioPair a) (erfcx (real a)) 11 := by
  have t : flt a 0x41200000#32 = decide (real a < 10) := by
    rw [AsIfReal.Exprel.flt_real fa (by unfold finite; decide +kernel), show real 0x41200000#32 = 10 by
      unfold real; rw [show val 0x41200000#32 = 5*2^150 by decide +kernel]; push_cast; norm_num]
  unfold ratioPair
  rw [t, decide_eq_false (not_lt.mpr x0), Bool.cond_false]
  obtain ⟨o, h, -, -⟩ := AsIfReal.Erfcx.frac_value fa x0 x1
  exact rel_of o (erfcx_pos _).le (h.trans (le_of_eq (by push_cast; ring)))

/-- `-a^2` is exact. -/
theorem minus_square (fa : finite a) (a0 : 1/2^40 ≤ real a) (a1 : real a ≤ 2^40) :
    Ok (minusProd a) ∧ dv (minusProd a) = -real a^2 := by
  have ap : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have fn : finite (fneg a) := finite_neg fa
  obtain ⟨hp, -⟩ := mul_real fn fa (by
    rw [real_neg, neg_mul, abs_neg, abs_mul, abs_of_pos ap]
    calc real a*real a ≤ 2^40*2^40 := by gcongr
      _ ≤ _ := by norm_num)
  have r := product_result fn fa hp
  obtain ⟨x, hx⟩ := Asin.dvd_big a0
  have hn : val (fneg a) = 2^86*(-x) := by rw [show val (fneg a) = -val a from neg_val a, hx]; ring
  have eq := r.exact.mpr ⟨2^23*(-x)*x, by rw [hn, hx]; change _ = (2^149 : Int)*_; grind⟩
  unfold minusProd
  generalize fneg a = b at *
  change val b * val a = (2^149 : ℤ) * (val (fmul b a) + val (prodError b a)) at eq
  have bd := r.product.bound
  have mg := r.product.mag
  generalize Grid.round F (EFT.Product.scale F) (val b * val a).natAbs = i at bd mg
  change 2 * (val b * val a - ((2^149 : ℕ) : ℤ) * val (fmul b a)).natAbs ≤ 2^149 * spacing F.n i
    at bd
  have k : (val b * val a - ((2^149 : ℕ) : ℤ) * val (fmul b a)).natAbs =
      2^149 * (val (prodError b a)).natAbs := by
    rw [eq, show (2^149 : ℤ) * (val (fmul b a) + val (prodError b a)) -
      ((2^149 : ℕ) : ℤ) * val (fmul b a) = (2^149 : ℤ) * val (prodError b a) by push_cast; ring,
      Int.natAbs_mul]
    rfl
  rw [k] at bd
  have two : 2 * (val (prodError b a)).natAbs ≤ spacing F.n i := by
    generalize (val (prodError b a)).natAbs = E at bd
    generalize spacing F.n i = S at bd ⊢
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^149), Nat.mul_assoc] at bd
    exact Nat.le_of_mul_le_mul_left bd (Nat.two_pow_pos 149)
  have small : 2^24 * (val (prodError b a)).natAbs ≤ (val (fmul b a)).natAbs := by
    change _ ≤ (val (mul b a)).natAbs
    rw [← mg]
    rcases Real32.spacing_le i with h | h <;> omega
  refine ⟨⟨hp, r.low, ?_⟩, ?_⟩
  · unfold real; exact natAbs_real small
  · have eqR : (val b : ℝ) * val a = 2^149 * (val (fmul b a) + val (prodError b a)) := by
      exact_mod_cast eq
    have rb : (val b : ℝ) = -val a := by rw [hn, hx]; push_cast; ring
    unfold dv real
    change (val (fmul b a) : ℝ)/2^149 + (val (prodError b a) : ℝ)/2^149 = -((val a : ℝ)/2^149)^2
    rw [← add_div, div_eq_iff (by positivity), show -((val a : ℝ)/2^149)^2*2^149 = -(val a : ℝ)*val a/2^149 by field_simp, ← rb, eqR]
    field_simp

/-- The bounds of `erfcx` that the logarithm needs. -/
theorem erfcx_between {x : ℝ} (x0 : 3/2 ≤ x) : 0.458/x ≤ erfcx x ∧ erfcx x ≤ 0.56419/x ∧ erfcx x ≤ 0.4 := by
  have xp : 0 < x := by linarith
  have l := AsIfReal.Erf.ratio_low x0
  have h := AsIfReal.Erf.erfcx_le_inv xp
  have e : 1/(√π*x) = 2/√π/2/x := by have : 0 < √π := sqrt_pos.mpr pi_pos
                                     field_simp
  have b : erfcx x ≤ 0.56419/x := by
    rw [e] at h
    refine h.trans ?_
    gcongr
    have := factor_sharp.2
    norm_num at this ⊢; linarith
  refine ⟨by rw [div_le_iff₀ xp, mul_comm]; norm_num at l ⊢; exact l, b, b.trans ?_⟩
  rw [div_le_iff₀ xp]; norm_num at x0 ⊢; linarith

/-- The logarithm of `erfc`, as in the code. -/
theorem log_erfc (x : ℝ) : log (erfc x) = -x^2 + log (erfcx x) := by
  rw [erfc_eq_erfcx, log_mul (exp_pos _).ne' (erfcx_pos x).ne', log_exp]

/-- **The branch from 3/2 on**, for positive inputs. `δ` belongs to `erfcx` and `ℓ` is a bound of its logarithm. -/
theorem fall_rel {δ ℓ τ x0 x1 : ℝ} {N : ℕ} (R : Rel (ratioPair a) (erfcx (real a)) δ) (fa : finite a) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 2^10)
    (N26 : N ≤ 26) (h0 : 3/2 ≤ x0) (a0 : x0 ≤ real a) (a1 : real a ≤ x1) (h1 : x1 ≤ 2^25) (hN : 1.001*x1 ≤ 0.458*2^N) (ℓ0 : 0 ≤ ℓ) (ℓ1 : ℓ ≤ 64)
    (hℓ : 0.56419/x0 ≤ (1-ℓ/64)^64) (hτ : (15*(N+1)+11.4)/2 + 1.0002*δ + 3.03*(x0^2+ℓ) ≤ τ*(x0^2+ℓ)) (_ : 0 ≤ τ) :
    Rel (fallLog a) (log (erfc (real a))) τ := by
  have x0p : 0 < x0 := by linarith
  have ap : 0 < real a := by linarith
  obtain ⟨b0, b1, b2⟩ := erfcx_between (h0.trans a0)
  have E := erfcx_pos (real a)
  obtain ⟨oq, dq⟩ := minus_square fa (le_trans (by norm_num) (h0.trans a0)) ((a1.trans h1).trans (by norm_num))
  obtain ⟨ol, near⟩ := log_rel (N := N) R δ0 δ1 N26 (le_trans (by
    rw [div_le_div_iff₀ (by positivity) ap]
    calc 1.001*real a ≤ 1.001*x1 := by gcongr
      _ ≤ _ := hN) b0) (b2.trans (by norm_num))
  have U : ℓ ≤ -log (erfcx (real a)) := by
    refine log_floor E ℓ1 (b1.trans (le_trans ?_ hℓ)); gcongr
  rw [log_erfc]
  obtain ⟨u, hu⟩ : ∃ u, u = -log (erfcx (real a)) := ⟨_, rfl⟩
  have e : log (erfcx (real a)) = -u := by rw [hu, neg_neg]
  rw [e] at near ⊢
  rw [← hu] at U
  have u0 : 0.9 ≤ u := by
    have h := log_floor (q := 0.9) E (by norm_num) (b2.trans (by norm_num))
    rw [hu]; exact h
  obtain ⟨D, hD⟩ : ∃ D, D = (15*((N:ℝ)+1)+11.4)/2 + 1.0002*δ := ⟨_, rfl⟩
  rw [← hD] at near hτ
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have D1 : D ≤ 2^12 := by
    have : (N:ℝ) ≤ 26 := by exact_mod_cast N26
    rw [hD]; norm_num at δ1 ⊢; linarith
  have RV : Rel (minusProd a) (-real a^2) 0 := ⟨oq, by rw [dq]; simp⟩
  have RU : Rel (asif_log_df (ratioPair a) 0#32) (-u) (D/u) := by
    refine ⟨ol, near.trans (le_of_eq ?_)⟩
    rw [abs_neg, abs_of_pos (by linarith)]; field_simp
  have Z : x0^2 ≤ real a^2 := by gcongr
  have ZU : |(-real a^2) + -u| = real a^2 + u := by
    rw [← neg_add, abs_neg, abs_of_pos (by positivity)]
  have A1 : |-real a^2| = real a^2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have A2 : |-u| = u := by rw [abs_neg, abs_of_pos (by linarith)]
  unfold fallLog
  have top : u ≤ 2^10 := by
    -- `erfcx` is at least a small power of two
    have l1 := log_le_log (by positivity) b0
    have l2 : -(26:ℝ) ≤ log (0.458/real a) := by
      have : exp (-26) ≤ 0.458/real a := by
        rw [le_div_iff₀ ap]
        have e1 : exp (-26:ℝ) = (exp (-1))^26 := by rw [← exp_natCast_mul]; norm_num
        have e2 : exp (-1:ℝ) ≤ 0.3679 := exp_neg_one_lt_d9.le.trans (by norm_num)
        have e3 : (exp (-1:ℝ))^26 ≤ 0.3679^26 := pow_le_pow_left₀ (exp_pos _).le e2 26
        rw [e1]
        exact (mul_le_mul e3 (a1.trans h1) ap.le (by norm_num)).trans (by norm_num)
      have := log_le_log (exp_pos _) this
      rwa [log_exp] at this
    rw [hu]; norm_num at l1 l2 ⊢; linarith
  refine RV.add RU (by norm_num) ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ (by linarith)]; norm_num at D1 ⊢; linarith
  · rw [ZU, A1, A2]; linarith [show 0 ≤ real a^2 + u by positivity]
  · rw [A1, A2]
    have : real a^2 ≤ (2^25)^2 := by gcongr; exact a1.trans h1
    norm_num at this top ⊢; linarith
  · rw [ZU, A1, A2, div_mul_cancel₀ _ (by linarith)]
    have k : 3.03 ≤ τ := by
      by_contra c
      have c := not_le.mp c
      have : τ*(x0^2+ℓ) ≤ 3.03*(x0^2+ℓ) := by gcongr
      have : 0 < (15*((N:ℝ)+1)+11.4)/2 := by positivity
      have : 0 ≤ 1.0002*δ := by positivity
      linarith
    have : (τ-3.03)*(x0^2+ℓ) ≤ (τ-3.03)*(real a^2+u) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

end Tail


/-! ### The branches below 3/2 -/

section Low
open Softplus (Rel)
variable {a : W}

theorem xor_and {y : W} (h : 2^31 ≤ y.toNat) : y ^^^ 0x80000000#32 = y &&& 0x7fffffff#32 := by
  change fneg y = _
  have m : (fneg y).toNat % 2^31 = y.toNat % 2^31 := by
    have e : value F.n ((fneg y).toNat % 2^31) = value F.n (y.toNat % 2^31) := by
      rw [← (val_code (fneg y)).1, ← (val_code y).1, show val (fneg y) = -val y from neg_val y, Int.natAbs_neg]
    exact Nat.le_antisymm (value_le.mp (Nat.le_of_eq e)) (value_le.mp (Nat.le_of_eq e.symm))
  have b : (fneg y).toNat < 2^31 := by
    by_contra c
    have k := (neg_zero_iff y).mp (by rw [F_sign]; exact not_lt.mp c)
    rw [F_sign] at k
    exact k h
  exact BitVec.eq_of_toNat_eq (by rw [mag_eq, ← m, Nat.mod_eq_of_lt b])

/-- A value with a sign. -/
noncomputable def signedBy (neg : Bool) (M : ℝ) : ℝ := cond neg M (-M)

/-- The word of a pair, without the sign. -/
theorem word_near {r : DF} {M δ : ℝ} {neg : Bool} (R : Rel r (signedBy neg M) δ) (M0 : 0 < M) (δ1 : δ ≤ 2^20) :
    ∃ V, Nearest V (word r ^^^ cond neg 0#32 0x80000000#32) ∧ |V - M| ≤ δ/2^48*M := by
  have e := R.err
  have m : |signedBy neg M| = M := by cases neg <;> simp [signedBy, abs_of_pos M0]
  rw [m] at e
  have small : δ/2^48*M ≤ 1/2*M := by
    refine mul_le_mul_of_nonneg_right ?_ M0.le
    rw [div_le_iff₀ (by positivity)]; norm_num at δ1 ⊢; linarith
  have b := abs_le.mp (e.trans small)
  cases neg
  · simp only [signedBy, Bool.cond_false] at *
    have n : dv r < 0 := by linarith [b.2]
    rcases Softsign.nearest_sum R.ok.hi R.ok.lo (show real r.hi + real r.lo ≠ 0 from n.ne) with N | N
    · exact absurd N.1 (not_lt.mpr n.le)
    · refine ⟨-dv r, ?_, ?_⟩
      · unfold word; rw [xor_and N.2.1]; exact N.2.2
      · rw [show -dv r - M = -(dv r - -M) by ring, abs_neg]; exact e
  · simp only [signedBy, Bool.cond_true] at *
    refine ⟨dv r, ?_, e⟩
    rw [BitVec.xor_zero]
    exact AsIfReal.Erff.sum_nearest R.ok.hi R.ok.lo (by linarith [b.1])

theorem size_pos (neg : Bool) {x : ℝ} (x0 : 0 < x) : 0 < tinyF neg x := by
  have p := erf_pos x0
  have q := erf_lt_one x
  cases neg
  · simp only [tinyF, Bool.cond_false]; linarith [log_neg (show 0 < 1 - erf x by linarith) (by linarith)]
  · simp only [tinyF, Bool.cond_true]; exact log_pos (by linarith)

theorem signed_size (neg : Bool) (x : ℝ) : log (1 + signedBy neg (erf x)) = signedBy neg (tinyF neg x) := by
  cases neg
  · simp only [tinyF, signedBy, Bool.cond_false]; rw [neg_neg, sub_eq_add_neg]
  · simp only [tinyF, signedBy, Bool.cond_true]

/-- An absolute error as a relative one. -/
theorem rel_abs {r : DF} {L M err rate : ℝ} (o : Ok r) (h : |dv r - L| ≤ err/2^48) (e : |L| = M) (k : err ≤ rate*M) :
    Rel r L rate := by
  refine ⟨o, h.trans ?_⟩
  rw [e, div_mul_eq_mul_div]
  gcongr

/-- Lower bounds of the two logarithms. -/
theorem size_low {neg : Bool} {x p : ℝ} (x0 : 0 < x) (p0 : 0 ≤ p) (h : p ≤ erf x) :
    2*p/(cond neg (2+p) (2-p)) ≤ tinyF neg x := by
  have E0 := erf_pos x0
  have E1 := erf_lt_one x
  obtain ⟨E, hE⟩ : ∃ E, E = erf x := ⟨_, rfl⟩
  rw [← hE] at h E0 E1
  cases neg
  · simp only [tinyF, Bool.cond_false]
    rw [← hE]
    have l := Real.le_log_one_add_of_nonneg (x := E/(1-E)) (div_nonneg E0.le (by linarith))
    have q : 1 + E/(1-E) = (1-E)⁻¹ := by have : 1 - E ≠ 0 := by linarith
                                         field_simp; ring
    rw [q, log_inv] at l
    refine le_trans ?_ l
    have e : 2*(E/(1-E))/(E/(1-E)+2) = 2*E/(2-E) := by
      have : 1 - E ≠ 0 := by linarith
      have : 2 - E ≠ 0 := by linarith
      have : E/(1-E)+2 = (2-E)/(1-E) := by field_simp; ring
      rw [this]; field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · simp only [tinyF, Bool.cond_true]
    rw [← hE]
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg E0.le)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- The argument of `log1p` below 1/4. -/
theorem near_parts (neg : Bool) (fa : finite a) (x0 : 1/2^26 ≤ real a) (x1 : real a ≤ 1/4) :
    ∃ t, nearLog neg (erfPair a) = asif_lgamma_log1p_df t ∧ Rel t (signedBy neg (erf (real a))) 7.4 ∧
      |signedBy neg (erf (real a))| = erf (real a) ∧ real a ≤ erf (real a) := by
  have R := erf_pair fa x0 (by linarith)
  rw [decide_eq_false (fun h => by linarith [h.1]), Bool.cond_false] at R
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have E0 := erf_pos xp
  have low : real a ≤ erf (real a) := by
    refine le_trans ?_ (erf_lower xp.le (by linarith))
    have : real a^3 ≤ (1/4)^2*real a := by
      calc real a^3 = real a^2*real a := by ring
        _ ≤ _ := by gcongr
    norm_num at this ⊢; linarith
  cases neg
  · exact ⟨AsIf.Erfcx.negPair (erfPair a), rfl, R.neg, by simp only [signedBy, Bool.cond_false]; rw [abs_neg, abs_of_pos E0], low⟩
  · exact ⟨erfPair a, rfl, R, by simp only [signedBy, Bool.cond_true]; rw [abs_of_pos E0], low⟩

/-- Below the switch of `asif_lgamma_log1p_df`. -/
theorem near_small (neg : Bool) (fa : finite a) (x0 : 1/2^26 ≤ real a) (x1 : real a ≤ 14513/2^20) :
    Rel (nearLog neg (erfPair a)) (signedBy neg (tinyF neg (real a))) 25 := by
  obtain ⟨t, e, R, m, low⟩ := near_parts neg fa x0 (x1.trans (by norm_num))
  have up := erf_upper (a := real a) (le_trans (by positivity) x0)
  have H := (R.hi (by norm_num)).2
  rw [m] at H
  rw [e, ← signed_size]
  exact (log1p_small R (by rw [m]; exact le_trans (le_trans (by norm_num) x0) low) (by norm_num) (by norm_num)
    (by norm_num at up x1 H ⊢; linarith)).mono (by unfold slopeGap; norm_num)

def lowOf (a : ℚ) : ℚ := 1128379/10^6*(a - a^3/3)
def topOf (a : ℚ) : ℚ := 112838/10^5*a

/-- `rate/2^48` bounds the relative error between `a1` and `a2`. -/
def nearOk (neg : Bool) (a1 a2 rate : ℚ) : Bool :=
  decide (25 ≤ rate) && (decide (0 < a1) && (decide (a2 ≤ 1/4) && (decide (0 < lowOf a1) && (decide (a1 ≤ 1) &&
    cond neg (decide ((601/100 + 10002/10000*(101/100 + 841/100*topOf a2))*(2 + lowOf a1) ≤ rate*(2*lowOf a1)))
      (decide ((601/100 + 10002/10000*((74/10*topOf a2 + 101/100)/(1 - topOf a2)))*(2 - lowOf a1) ≤ rate*(2*lowOf a1)))))))

theorem lower_grows {x y : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) (y1 : y ≤ 1) : x - x^3/3 ≤ y - y^3/3 := by
  have : y^3 - x^3 ≤ 3*(y - x) := by
    have : y^3 - x^3 = (y-x)*(y^2+y*x+x^2) := by ring
    rw [this, mul_comm]
    have : y^2+y*x+x^2 ≤ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  linarith

theorem near_rel {neg : Bool} {a1 a2 rate : ℚ} (ok : nearOk neg a1 a2 rate = true) (fa : finite a) (h1 : (a1:ℝ) ≤ real a)
    (h2 : real a ≤ a2) (x0 : 1/2^26 ≤ real a) :
    Rel (nearLog neg (erfPair a)) (signedBy neg (tinyF neg (real a))) rate := by
  unfold nearOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨r22, a0, a4, l0, a11, ok⟩ := ok
  have r22 : (25:ℝ) ≤ rate := by exact_mod_cast r22
  have a0 : (0:ℝ) < a1 := by exact_mod_cast a0
  have a4 : (a2:ℝ) ≤ 1/4 := ((Rat.cast_le (K := ℝ)).mpr a4).trans_eq (by norm_num)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ((lowOf a1 : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((topOf a2 : ℚ) : ℝ) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact_mod_cast l0
  have ep : p = 1.128379*((a1:ℝ) - (a1:ℝ)^3/3) := by rw [hp]; unfold lowOf; push_cast; norm_num
  have eq : q = 1.12838*(a2:ℝ) := by rw [hq]; unfold topOf; push_cast; norm_num
  obtain ⟨t, e, R, m, low⟩ := near_parts neg fa x0 (h2.trans a4)
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have x1 : real a ≤ 1/4 := h2.trans a4
  have E1 : p ≤ erf (real a) := by
    refine le_trans ?_ (erf_lower xp.le (by linarith))
    rw [ep]; have := lower_grows a0.le h1 (by linarith); linarith
  have E2 : erf (real a) ≤ q := by
    refine (erf_upper xp.le).trans ?_
    rw [eq]; linarith
  have E0 := erf_pos xp
  have q1 : q ≤ 0.2821 := by rw [eq]; norm_num at a4 ⊢; linarith
  have L := size_low (neg := neg) xp p0.le E1
  have P := size_pos neg xp
  have sz : |signedBy neg (tinyF neg (real a))| = tinyF neg (real a) := by
    cases neg <;> simp only [signedBy, Bool.cond_false, Bool.cond_true, abs_neg] <;> exact abs_of_pos P
  by_cases c : |real t.hi| < 1/2^6
  · rw [e, ← signed_size]
    exact (log1p_small R (by rw [m]; exact le_trans (le_trans (by norm_num) x0) low) (by norm_num) (by norm_num) c).mono (by
      refine le_trans ?_ r22; unfold slopeGap; norm_num)
  obtain ⟨o, near⟩ := log1p_large R (by norm_num) (by norm_num) (not_lt.mp c)
    (by cases neg <;> simp only [signedBy, Bool.cond_false, Bool.cond_true] <;> norm_num at q1 ⊢ <;> linarith)
    (by cases neg <;> simp only [signedBy, Bool.cond_false, Bool.cond_true] <;> norm_num at q1 ⊢ <;> linarith)
  rw [m, signed_size] at near
  rw [e]
  refine rel_abs o near sz (le_trans ?_ (mul_le_mul_of_nonneg_left L (by linarith)))
  clear near o L P sz c R m
  generalize erf (real a) = E at *
  cases neg
  · simp only [signedBy, Bool.cond_false] at *
    have ok := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true ok)
    push_cast at ok
    rw [← hp, ← hq] at ok
    rw [← mul_div_assoc (rate:ℝ) (2*p) (2 - p), le_div_iff₀ (by linarith)]
    refine le_trans ?_ ok
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have k : 1.0002*(7.4*E + 1.01*(1 + -E + E))/(1 + -E) ≤ 10002/10000*((74/10*q + 101/100)/(1 - q)) := by
      rw [← mul_div_assoc]
      refine div_le_div₀ (by linarith) ?_ (by linarith) (by linarith)
      norm_num; linarith
    exact add_le_add (by norm_num) k
  · simp only [signedBy, Bool.cond_true] at *
    have ok := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true ok)
    push_cast at ok
    rw [← hp, ← hq] at ok
    rw [← mul_div_assoc (rate:ℝ) (2*p) (2 + p), le_div_iff₀ (by linarith)]
    refine le_trans ?_ ok
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have k : 1.0002*(7.4*E + 1.01*(1 + E + E))/(1 + E) ≤ 10002/10000*(101/100 + 841/100*q) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ q*E := mul_nonneg (by linarith) E0.le
      linarith
    exact add_le_add (by norm_num) k

/-- The same between 1/4 and 3/2, from bounds `p` and `q` of `erf`. `l` is a bound of `-log (1 - p)`. -/
def midOk (neg : Bool) (p q l δ rate : ℚ) (N : ℕ) : Bool :=
  decide (1/50 ≤ p) && (decide (q ≤ 97/100) && (decide (0 ≤ δ) && (decide (δ ≤ 10) && (decide (0 ≤ rate) &&
    cond neg (decide ((23 + 10002/10000*(101/100 + (δ + 101/100)*q/(1 + q)))*(2 + p) ≤ rate*(2*p)))
      (Nat.ble N 26 && (decide (1001/1000 ≤ (1 - q)*2^N) && (decide (l ≤ 64) && (decide (1 - p ≤ (1 - l/64)^64) &&
        decide ((15*(N+1) + 114/10)/2 + 10002/10000*(((δ - 101/100)*q + 303/100)/(1 - q)) ≤ rate*l)))))))))

theorem one_pair : Rel onePair 1 0 := by
  have o : real 0x3f800000#32 = 1 := real_one
  have z : real 0x00000000#32 = 0 := by unfold real; rw [show val 0x00000000#32 = 0 by decide +kernel]; simp
  have d : dv onePair = 1 := by unfold dv onePair; dsimp only; rw [o, z, add_zero]
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, by rw [d]; simp⟩
  unfold onePair; dsimp only; rw [z, o]; norm_num

theorem mid_rel {neg : Bool} {p q l δ rate : ℚ} {N : ℕ} (ok : midOk neg p q l δ rate N = true) (x0 : 0 < real a)
    (R : Rel (erfPair a) (erf (real a)) δ) (h1 : (p:ℝ) ≤ erf (real a)) (h2 : erf (real a) ≤ q) :
    Rel (midLog neg (erfPair a)) (signedBy neg (tinyF neg (real a))) rate := by
  unfold midOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨p0, q1, δ0, δ1, r0, ok⟩ := ok
  have p0 : 1/50 ≤ (p:ℝ) := le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).mpr p0)
  have q1 : (q:ℝ) ≤ 97/100 := ((Rat.cast_le (K := ℝ)).mpr q1).trans_eq (by norm_num)
  have δ0 : (0:ℝ) ≤ δ := by exact_mod_cast δ0
  have δ1 : (δ:ℝ) ≤ 10 := by exact_mod_cast δ1
  have r0 : (0:ℝ) ≤ rate := by exact_mod_cast r0
  have P := size_pos neg x0
  have sz : |signedBy neg (tinyF neg (real a))| = tinyF neg (real a) := by
    cases neg <;> simp only [signedBy, Bool.cond_false, Bool.cond_true, abs_neg] <;> exact abs_of_pos P
  have L := size_low (neg := neg) x0 (by linarith) h1
  have S := signed_size neg (real a)
  obtain ⟨E, hE⟩ : ∃ E, E = erf (real a) := ⟨_, rfl⟩
  have F : tinyF false (real a) = -log (1 - E) := by rw [hE]; rfl
  rw [← hE] at R h1 h2 S
  have E0 : 0 < E := by linarith
  have aE : |E| = E := abs_of_pos E0
  have q0 : 0 < (q:ℝ) := by linarith
  cases neg
  · simp only [Bool.and_eq_true, Bool.cond_false, decide_eq_true_eq, Nat.ble_eq] at ok
    obtain ⟨N26, big, l64, floor, ok⟩ := ok
    have big := (Rat.cast_le (K := ℝ)).mpr big
    have floor := (Rat.cast_le (K := ℝ)).mpr floor
    have l64 := (Rat.cast_le (K := ℝ)).mpr l64
    have ok := (Rat.cast_le (K := ℝ)).mpr ok
    push_cast at big floor l64 ok
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((δ - 101/100)*q + 303/100)/(1 - q) := ⟨_, rfl⟩
    rw [← hτ] at ok
    have hτ' : τ*(1 - q) = (δ - 101/100)*q + 303/100 := by rw [hτ, div_mul_cancel₀ _ (by linarith)]
    have dq := mul_nonneg δ0 q0.le
    have dq' := mul_nonneg (show 0 ≤ 10 - (δ:ℝ) by linarith) q0.le
    have num : 0 ≤ ((δ:ℝ) - 101/100)*q + 303/100 := by linarith
    have τ0 : 0 ≤ τ := by rw [hτ]; exact div_nonneg num (by linarith)
    have τ1 : τ ≤ 2^10 := by rw [hτ, div_le_iff₀ (by linarith)]; norm_num; linarith
    have s1 : |1 + -E| = 1 - E := by rw [← sub_eq_add_neg]; exact abs_of_pos (by linarith)
    have y := one_pair.add R.neg (τ := τ) (by norm_num) (δ1.trans (by norm_num)) (by rw [s1, abs_neg, aE, abs_one]; linarith)
      (by rw [abs_neg, aE, abs_one]; norm_num; linarith) (by
        rw [s1, abs_neg, aE, abs_one, zero_mul, zero_add]
        have u1 : ((δ:ℝ) - 101/100)*E + 303/100 ≤ τ*(1 - E) := by
          have g : 0 ≤ τ + (δ - 101/100) := by
            by_contra c
            have := mul_nonneg (show 0 ≤ -(τ + ((δ:ℝ) - 101/100)) by linarith) (show 0 ≤ 1 - (q:ℝ) by linarith)
            linarith
          linarith [mul_nonneg g (show 0 ≤ (q:ℝ) - E by linarith)]
        norm_num at u1 ⊢; linarith)
    rw [← sub_eq_add_neg] at y s1
    obtain ⟨o, near⟩ := log_rel (N := N) y τ0 τ1 N26 (by
      rw [div_le_iff₀ (by positivity)]
      have : (1 - (q:ℝ))*2^N ≤ (1 - E)*2^N := by gcongr
      have big := big.trans this
      norm_num at big ⊢; linarith) (by norm_num at p0 ⊢; linarith)
    have floor := log_floor (u := 1 - E) (q := l) (by linarith) l64 (le_trans (by linarith) floor)
    have e : signedBy false (tinyF false (real a)) = log (1 - E) := by
      simp only [signedBy, Bool.cond_false]; rw [F, neg_neg]
    rw [← e] at near
    have floor' : (l:ℝ) ≤ tinyF false (real a) := by rw [F]; exact floor
    exact rel_abs o near sz (le_trans (by norm_num at ok ⊢; linarith) (mul_le_mul_of_nonneg_left floor' r0))
  · simp only [Bool.cond_true, decide_eq_true_eq] at ok
    have ok := (Rat.cast_le (K := ℝ)).mpr ok
    push_cast at ok
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (δ + 101/100)*q/(1 + q) := ⟨_, rfl⟩
    rw [← hκ] at ok
    have hκ' : κ*(1 + q) = (δ + 101/100)*q := by rw [hκ, div_mul_cancel₀ _ (by linarith)]
    have κ0 : 0 ≤ κ := by rw [hκ]; positivity
    have κ1 : κ ≤ 12 := by
      rw [hκ, div_le_iff₀ (by linarith)]
      linarith [mul_nonneg (show 0 ≤ 10 - (δ:ℝ) by linarith) q0.le]
    obtain ⟨f1, r1⟩ := AsIfReal.Sigmoid1.one_word
    have s1 : |E + 1| = 1 + E := by rw [add_comm]; exact abs_of_pos (by linarith)
    have y := R.addf (q := 0x3f800000#32) (τ := 101/100 + κ) f1 (δ1.trans (by norm_num)) (by rw [r1, s1, aE]; norm_num; linarith)
      (by rw [r1, aE, abs_one]; norm_num; linarith) (by
        rw [r1, s1, aE]
        have u1 : ((δ:ℝ) + 101/100)*E ≤ κ*(1 + E) := by
          have g : κ ≤ δ + 101/100 := by
            by_contra c
            have := mul_nonneg (show 0 ≤ κ - ((δ:ℝ) + 101/100) by linarith) q0.le
            linarith
          linarith [mul_nonneg (show 0 ≤ (δ:ℝ) + 101/100 - κ by linarith) (show 0 ≤ (q:ℝ) - E by linarith)]
        norm_num at u1 ⊢; linarith)
    rw [r1] at y
    obtain ⟨o, near⟩ := log_rel_one y (by linarith) (by norm_num; linarith) (by norm_num at p0 ⊢; linarith) (by norm_num at q1 ⊢; linarith)
    have e : signedBy true (tinyF true (real a)) = log (E + 1) := by
      rw [add_comm, ← S]; rfl
    rw [← e] at near
    simp only [Bool.cond_true] at L
    refine rel_abs o near sz (le_trans ?_ (mul_le_mul_of_nonneg_left L r0))
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    norm_num at ok ⊢; linarith

end Low


/-! ### The branches from 3/2 on -/

section High
open Softplus (Rel)
variable {a : W}

theorem fall_size (x : ℝ) : log (erfc x) = signedBy false (tinyF false x) := by
  simp only [signedBy, tinyF, Bool.cond_false]; rw [neg_neg]; rfl

/-- The conditions of `fall_rel`. -/
def fallOk (x0 x1 l δ rate : ℚ) (N : ℕ) : Bool :=
  decide (3/2 ≤ x0) && (decide (x1 ≤ 2^25) && (Nat.ble N 26 && (decide (1001/1000*x1 ≤ 458/1000*2^N) && (decide (0 ≤ l) && (decide (l ≤ 64) &&
    (decide (56419/100000/x0 ≤ (1 - l/64)^64) && (decide (0 ≤ rate) &&
      (decide ((15*(N+1) + 114/10)/2 + 10002/10000*δ + 303/100*(x0^2 + l) ≤ rate*(x0^2 + l)) &&
        (cond (decide (x1 ≤ 10)) (decide (δ = 265/10)) (decide (δ = 11) && decide (10 ≤ x0)))))))))))

theorem fall_zone {x0 x1 l δ rate : ℚ} {N : ℕ} (ok : fallOk x0 x1 l δ rate N = true) (fa : finite a) (h1 : (x0:ℝ) ≤ real a)
    (h2 : real a < x1) : Rel (fallLog a) (signedBy false (tinyF false (real a))) rate := by
  unfold fallOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨a0, a1, N26, hN, l0, l1, hl, r0, hr, side⟩ := ok
  have a0 := (Rat.cast_le (K := ℝ)).mpr a0
  have a1 := (Rat.cast_le (K := ℝ)).mpr a1
  have hN := (Rat.cast_le (K := ℝ)).mpr hN
  have l0 := (Rat.cast_le (K := ℝ)).mpr l0
  have l1 := (Rat.cast_le (K := ℝ)).mpr l1
  have hl := (Rat.cast_le (K := ℝ)).mpr hl
  have r0 := (Rat.cast_le (K := ℝ)).mpr r0
  have hr := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at a0 a1 hN l0 l1 hl r0 hr
  have R : Rel (ratioPair a) (erfcx (real a)) δ ∧ (0:ℝ) ≤ δ ∧ (δ:ℝ) ≤ 2^10 := by
    by_cases c : x1 ≤ 10
    · rw [decide_eq_true c, Bool.cond_true, decide_eq_true_eq] at side
      have c := (Rat.cast_le (K := ℝ)).mpr c
      push_cast at c
      rw [side]
      push_cast
      refine ⟨(ratio_rel fa (a0.trans h1) (lt_of_lt_of_le h2 c)).mono (by norm_num), by norm_num, by norm_num⟩
    · rw [decide_eq_false c, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at side
      have c := (Rat.cast_le (K := ℝ)).mpr side.2
      push_cast at c
      rw [side.1]
      push_cast
      exact ⟨ratio_far fa (c.trans h1) (lt_of_lt_of_le h2 a1), by norm_num, by norm_num⟩
  rw [← fall_size]
  exact fall_rel (ℓ := l) (N := N) R.1 fa R.2.1 R.2.2 N26 a0 h1 h2.le a1 (by norm_num at hN ⊢; linarith) l0 l1
    (by norm_num at hl ⊢; exact hl) (by norm_num at hr ⊢; linarith) r0

/-- A pair as an argument of the exponential. -/
theorem valid_of {r : DF} {e : ℕ} (o : Ok r) (he : e ≤ 7) (h : |dv r| ≤ 2^e*(1-1/2^24)) : Exp.Valid r e := by
  have os := o.small
  have E0 : (0:ℝ) < 2^e := by positivity
  have n (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
  refine ⟨o.hi, o.lo, ?_, he, ?_⟩
  · have s := os
    rw [n, n, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity), one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at s
    rw [mul_comm]
    exact_mod_cast s
  · have : |real r.hi| ≤ 2^e := by
      have t := abs_sub (dv r) (real r.lo)
      rw [show dv r - real r.lo = real r.hi by unfold dv; ring] at t
      have k : |real r.hi| *(1-1/2^24) ≤ 2^e*(1-1/2^24) := by norm_num [-abs_nonneg] at *; linarith
      exact le_of_mul_le_mul_right k (by norm_num)
    rw [n, div_le_iff₀ (by positivity), ← pow_add, add_comm] at this
    exact_mod_cast this

/-- Half of a power of two, as in the code. -/
theorem half_power : ∀ n : ℕ, n < 41 → (fmul 0x3f000000#32 ((BitVec.ofInt 32 (-(n:ℤ)) + 127#32) <<< 23)).toNat % 2^31 < 0x7f800000 ∧
    val (fmul 0x3f000000#32 ((BitVec.ofInt 32 (-(n:ℤ)) + 127#32) <<< 23)) = (2:ℤ)^(148-n) := by decide +kernel

theorem exp_low : (1:ℝ)/2^38 ≤ exp (-25) := by
  have h : (0.36787944 : ℝ) ≤ exp (-1) := le_trans (by norm_num) exp_neg_one_gt_d9.le
  have e : exp (-25:ℝ) = (exp (-1))^25 := by rw [← exp_natCast_mul]; norm_num
  rw [e]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 25)

set_option maxHeartbeats 1000000 in
/-- `erfc a/2` between 3/2 and 5. -/
theorem rest_rel {e : ℕ} (fa : finite a) (x0 : 3/2 ≤ real a) (x1 : real a ≤ 5) (he : e ≤ 5) (h : real a^2 ≤ 2^e*(1-1/2^24)) :
    Rel (restPair a) (erfc (real a)/2) (51.51 + 5*2^e) := by
  have R := ratio_rel fa x0 (by linarith)
  obtain ⟨oq, dq⟩ := minus_square fa (le_trans (by norm_num) x0) (x1.trans (by norm_num))
  have va := valid_of (e := e) oq (by omega) (by rw [dq, abs_neg, abs_of_nonneg (by positivity)]; exact h)
  have core := exp_parts va rfl
  unfold restPair
  generalize asif_exp_df_scaled (minusProd a) = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at core ⊢
  rw [dq] at core
  obtain ⟨pv, -, ev, g0, g1⟩ := core
  change |dv v - _| ≤ _ at ev
  have t5 : (2:ℝ)^e ≤ 2^5 := pow_le_pow_right₀ (by norm_num) he
  have t0 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  generalize (2:ℝ)^e = t at *
  have sq : real a^2 ≤ 25 := by nlinarith
  have X0 := exp_pos (-real a^2)
  -- The exponent.
  obtain ⟨n, hn, kn⟩ : ∃ n < 41, k.toInt = -((n:ℕ):ℤ) := by
    have up : k.toInt ≤ 0 := by
      by_contra c
      have c : -k.toInt ≤ -1 := by omega
      have p : (2:ℝ)^(-k.toInt) ≤ 2^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) c
      have q : exp (-real a^2) ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg (real a)])
      have : exp (-real a^2)*(2:ℝ)^(-k.toInt) ≤ 1*2^(-1:ℤ) := by gcongr
      norm_num at g0 this; linarith
    have low : -40 ≤ k.toInt := by
      by_contra c
      have c : (41:ℤ) ≤ -k.toInt := by omega
      have p : (2:ℝ)^(41:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) c
      have q : (1:ℝ)/2^38 ≤ exp (-real a^2) := exp_low.trans (exp_le_exp.mpr (by linarith))
      have : (1:ℝ)/2^38*2^(41:ℤ) ≤ exp (-real a^2)*(2:ℝ)^(-k.toInt) := by gcongr
      norm_num at g1 this; linarith
    exact ⟨(-k.toInt).toNat, by omega, by omega⟩
  obtain ⟨fw, vw⟩ := half_power n hn
  have kb : BitVec.ofInt 32 (-(n:ℤ)) = k := by rw [← kn, BitVec.ofInt_toInt]
  rw [kb] at fw vw
  have fw : finite (fmul 0x3f000000#32 ((k + 127#32) <<< 23)) := by unfold finite; rw [F_sign, F_inf]; exact fw
  have rw' : real (fmul 0x3f000000#32 ((k + 127#32) <<< 23)) = 1/2^(n+1) := by
    unfold real; rw [vw]; push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, show 148-n+(n+1) = 149 by omega]
  generalize fmul 0x3f000000#32 ((k + 127#32) <<< 23) = w at *
  obtain ⟨G, hG⟩ : ∃ G, G = exp (-real a^2)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  rw [← hG] at ev g0 g1
  have G0 : 0 < G := by linarith
  have eG : exp (-real a^2) = G*(1/2^n) := by
    rw [hG, kn, neg_neg, zpow_natCast]; field_simp
  have Rv : Rel v G (17 + 5*t) := ⟨ok_norm pv, by rwa [abs_of_pos G0]⟩
  obtain ⟨b0, b1, b2⟩ := erfcx_between x0
  have c0 : 0.09 ≤ erfcx (real a) := by
    refine le_trans ?_ b0; rw [le_div_iff₀ (by linarith)]; norm_num at x1 ⊢; linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = erfcx (real a) := ⟨_, rfl⟩
  have eT : erfc (real a)/2 = Y*G*(1/2^(n+1)) := by
    rw [erfc_eq_erfcx, ← hY, eG, pow_succ]; field_simp
  rw [← hY] at c0 b2 R
  rw [eT]
  have Z1 : 0.08 ≤ Y*G := by
    calc (0.08:ℝ) ≤ 0.09*0.98 := by norm_num
      _ ≤ Y*G := mul_le_mul c0 g0 (by norm_num) (by linarith)
  have Z2 : Y*G ≤ 1 := by
    calc Y*G ≤ 0.4*2.02 := mul_le_mul b2 g1 G0.le (by norm_num)
      _ ≤ 1 := by norm_num
  have m := R.mul (τ := 49.503 + 5*t) Rv (by norm_num) (by norm_num at t5 ⊢; linarith) (by norm_num at t5 ⊢; linarith)
    (by rw [abs_of_pos (by linarith)]; exact le_trans (by norm_num) Z1) (by rw [abs_of_pos (by linarith)]; exact Z2.trans (by norm_num))
    (by norm_num; linarith)
  have Q0 : (0:ℝ) < 1/2^(n+1) := by positivity
  have Q1 : (1:ℝ)/2^41 ≤ 1/2^(n+1) := by gcongr <;> [norm_num; omega]
  have Q2 : (1:ℝ)/2^(n+1) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have P0 : 0 < Y*G*(1/2^(n+1)) := by positivity
  exact m.mulf (ε := 0) fw (by rw [rw']; simp) (by norm_num) (by norm_num at t5 ⊢; linarith) (by norm_num)
    (by rw [abs_of_pos P0]
        calc (1:ℝ)/2^59 ≤ 0.08*(1/2^41) := by norm_num
          _ ≤ _ := by gcongr)
    (by rw [abs_of_pos P0]
        calc Y*G*(1/2^(n+1)) ≤ 1*1 := by gcongr
          _ ≤ _ := by norm_num)
    (by norm_num; linarith)

/-- The stored `ln 2`. -/
theorem ln2_rel : Rel ln2Pair (log 2) 0.1 := by
  have h := ln2_is 0 0
  unfold Is at h
  simp only [line, zero_mul, add_zero, Nat.cast_zero] at h
  have l0 := log_two_gt_d9
  have n : ((val ln2Pair.hi + val ln2Pair.lo)*2 - ((((0+2)*ln2N : ℕ) : ℤ))*2^49).natAbs ≤ 2^97 := by decide +kernel
  have n : |(((val ln2Pair.hi + val ln2Pair.lo)*2 - ((((0+2)*ln2N : ℕ) : ℤ))*2^49 : ℤ) : ℝ)| ≤ 2^97 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast n
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_add] at n
  have d : dv ln2Pair = ((val ln2Pair.hi : ℝ) + val ln2Pair.lo)/2^149 := by unfold dv real; ring
  have sm : Ok ln2Pair := by
    refine ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩
    unfold real; exact natAbs_real (by decide +kernel)
  refine ⟨sm, ?_⟩
  rw [abs_of_pos (show 0 < log 2 by linarith), d]
  generalize (val ln2Pair.hi : ℝ) + val ln2Pair.lo = A at *
  generalize ((((0+2)*ln2N : ℕ) : ℤ) : ℝ) = B at *
  have h := abs_le.mp h
  have n := abs_le.mp n
  have u : |A/2^149 - log 2| ≤ 1/2^52 := by
    rw [abs_le]; push_cast at h n; norm_num at h n ⊢; constructor <;> linarith [h.1, h.2, n.1, n.2]
  refine u.trans ?_
  norm_num at l0 ⊢; linarith

/-- The last addition for a negative argument. -/
theorem rise_last {l : DF} {U ρ u rate : ℝ} (R : Rel l U ρ) (ρ1 : ρ ≤ 2^24) (U0 : U ≤ 0) (U1 : -(1/40) ≤ U) (hu : ρ*|U| ≤ u)
    (hr : 0.07 + u + 2.1005 ≤ rate*(log 2 + U)) : Rel (asif_df_add ln2Pair l) (log 2 + U) rate := by
  have l0 := log_two_gt_d9
  have l1 := log_two_lt_d9
  have S : |log 2 + U| = log 2 + U := abs_of_pos (by norm_num at l0 U1 ⊢; linarith)
  have L : |log 2| = log 2 := abs_of_pos (by linarith)
  have A : |U| = -U := abs_of_nonpos U0
  refine ln2_rel.add R (by norm_num) ρ1 ?_ ?_ ?_
  · rw [S, L, A]; norm_num at l0 l1 U1 ⊢; linarith
  · rw [L, A]; norm_num at l0 l1 U1 ⊢; linarith
  · rw [S, L]; rw [A] at hu ⊢; norm_num at l0 l1 U1 hr ⊢; linarith

/-- `p` is a bound of `erf x0`, and `2^e` one of the square. -/
def riseOk (x0 x1 p rate : ℚ) (e : ℕ) : Bool :=
  decide (3/2 ≤ x0) && (decide (x1 ≤ 5) && (Nat.ble e 5 && (decide (x1^2*(2^24/(2^24-1)) ≤ 2^e) && (decide (96/100 ≤ p) && (decide (p ≤ 1) &&
    (decide (7/100 + (103/100*(5151/100 + 5*2^e) + 1734/100)*((1-p)/2/(1-(1-p)/2)) + 21005/10000 ≤ rate*(2*p/(2+p))) &&
      (decide ((1+1/2^22)*((1-p)/2) < 1/2^6) || (decide (e ≤ 3) &&
        decide (7/100 + (601/100 + 10002/10000*(((5151/100 + 5*2^e)*((1-p)/2) + 101/100)/(1-(1-p)/2))) + 21005/10000 ≤ rate*(2*p/(2+p)))))))))))

set_option maxHeartbeats 1000000 in
theorem rise_zone {x0 x1 p rate : ℚ} {e : ℕ} (ok : riseOk x0 x1 p rate e = true) (hp : (p:ℝ) ≤ erf x0) (r0 : (0:ℝ) ≤ rate) (fa : finite a)
    (h1 : (x0:ℝ) ≤ real a) (h2 : real a < x1) : Rel (riseLog a) (signedBy true (tinyF true (real a))) rate := by
  unfold riseOk at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨a0, a1, e5, sq, p0, p1, small, side⟩ := ok
  have a0 := (Rat.cast_le (K := ℝ)).mpr a0
  have a1 := (Rat.cast_le (K := ℝ)).mpr a1
  have sq := (Rat.cast_le (K := ℝ)).mpr sq
  have p0 := (Rat.cast_le (K := ℝ)).mpr p0
  have p1 := (Rat.cast_le (K := ℝ)).mpr p1
  have small := (Rat.cast_le (K := ℝ)).mpr small
  push_cast at a0 a1 sq p0 p1 small
  have xp : 0 < real a := by linarith
  have R := rest_rel (e := e) fa (a0.trans h1) (h2.le.trans a1) e5 (by
    have : real a^2 ≤ (x1:ℝ)^2 := by gcongr
    have s2 : (x1:ℝ)^2 ≤ 2^e*(1-1/2^24) := by
      rw [show (1:ℝ)-1/2^24 = (2^24-1)/2^24 by norm_num, ← mul_div_assoc, le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_right sq (show (0:ℝ) ≤ 2^24-1 by norm_num)
      calc (x1:ℝ)^2*2^24 = (x1:ℝ)^2*(2^24/(2^24-1))*(2^24-1) := by norm_num; ring
        _ ≤ _ := this
    exact this.trans s2)
  have pE : (p:ℝ) ≤ erf (real a) := hp.trans (erf_strictMono.monotone h1)
  have E1 := erf_lt_one (real a)
  obtain ⟨T, hT⟩ : ∃ T, T = erfc (real a)/2 := ⟨_, rfl⟩
  have eT : T = (1 - erf (real a))/2 := by rw [hT]; rfl
  have T0 : 0 < T := by rw [eT]; linarith
  have T1 : T ≤ (1-p)/2 := by rw [eT]; linarith
  have t2 : (1-(p:ℝ))/2 ≤ 1/50 := by linarith
  have T55 : 1/2^55 ≤ T := by
    rw [hT, erfc_eq_erfcx]
    obtain ⟨b0, -, -⟩ := erfcx_between (a0.trans h1)
    have c0 : 0.09 ≤ erfcx (real a) := by
      refine le_trans ?_ b0; rw [le_div_iff₀ xp]; norm_num at a1 ⊢; linarith
    have q : (1:ℝ)/2^38 ≤ exp (-real a^2) := exp_low.trans (exp_le_exp.mpr (by nlinarith))
    have : (1:ℝ)/2^38*0.09 ≤ exp (-real a^2)*erfcx (real a) := by gcongr
    norm_num at this ⊢; linarith
  rw [← hT] at R
  have N := R.neg
  change Rel (AsIf.Erfcx.negPair (restPair a)) (-T) _ at N
  have t5 : (2:ℝ)^e ≤ 2^5 := pow_le_pow_right₀ (by norm_num) e5
  have t0 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have aT : |-T| = T := by rw [abs_neg, abs_of_pos T0]
  obtain ⟨U, hU⟩ : ∃ U, U = log (1 + -T) := ⟨_, rfl⟩
  have eM : signedBy true (tinyF true (real a)) = log 2 + U := by
    simp only [signedBy, tinyF, Bool.cond_true]
    rw [hU, ← log_mul (by norm_num) (by linarith), eT]; congr 1; ring
  have L := size_low (neg := true) xp (p := p) (by linarith) pE
  have eM' : tinyF true (real a) = log 2 + U := eM
  rw [eM', Bool.cond_true] at L
  have U0 : U ≤ 0 := by rw [hU]; exact log_nonpos (by linarith) (by linarith)
  -- `|log (1 - T)| ≤ T/(1-T)`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1-p)/2/(1-(1-p)/2) := ⟨_, rfl⟩
  have Uq : |U| ≤ q := by
    rw [abs_of_nonpos U0, hU, hq]
    have b := one_sub_inv_le_log_of_pos (show 0 < 1 + -T by linarith)
    have c : (1 + -T)⁻¹ - 1 = T/(1-T) := by
      have : 1 + -T ≠ 0 := by linarith
      have : 1 - T ≠ 0 := by linarith
      field_simp; ring
    have d : T/(1-T) ≤ (1-p)/2/(1-(1-p)/2) := div_le_div₀ (by linarith) T1 (by linarith) (by linarith)
    linarith
  have q1 : q ≤ 1/40 := by rw [hq, div_le_iff₀ (by linarith)]; linarith
  have U1 : -(1/40) ≤ U := by have := neg_abs_le U; linarith
  rw [eM]
  unfold riseLog
  have goal {u : ℝ} (h : 7/100 + u + 21005/10000 ≤ rate*(2*(p:ℝ)/(2+p))) : 0.07 + u + 2.1005 ≤ rate*(log 2 + U) := by
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left L r0)); norm_num
  by_cases c : |real (AsIf.Erfcx.negPair (restPair a)).hi| < 1/2^6
  · have l := log1p_small N (by rw [aT]; exact T55) (by positivity) (by norm_num at t5 ⊢; linarith) c
    rw [← hU] at l
    refine rise_last (ρ := 1.03*(51.51 + 5*2^e) + slopeGap + 6.4) l (by unfold slopeGap; norm_num at t5 ⊢; linarith) U0 U1 ?_ (goal small)
    rw [← hq]
    have : 1.03*(51.51 + 5*(2:ℝ)^e) + slopeGap + 6.4 ≤ 103/100*(5151/100 + 5*2^e) + 1734/100 := by unfold slopeGap; norm_num; linarith
    exact mul_le_mul this Uq (abs_nonneg _) (by positivity)
  · have H := (N.hi (by norm_num at t5 ⊢; linarith)).2
    rw [aT] at H
    rcases side with s | ⟨e3, s⟩
    · exfalso
      have s := (Rat.cast_lt (K := ℝ)).mpr s
      push_cast at s
      have : (1+1/2^22)*T ≤ (1+1/2^22)*((1-(p:ℝ))/2) := by gcongr
      linarith [not_lt.mp c]
    · have s := (Rat.cast_le (K := ℝ)).mpr s
      push_cast at s
      have t3 : (2:ℝ)^e ≤ 2^3 := pow_le_pow_right₀ (by norm_num) e3
      obtain ⟨o, near⟩ := log1p_large N (by positivity) (by norm_num at t3 ⊢; linarith) (not_lt.mp c) (by norm_num at t2 ⊢; linarith)
        (by norm_num at t2 ⊢; linarith)
      rw [← hU, aT] at near
      have T3 : 1/65 ≤ T := by have := not_lt.mp c; norm_num at this H ⊢; linarith
      have Ub : 1/65 ≤ |U| := by
        rw [abs_of_nonpos U0, hU]
        have := log_le_sub_one_of_pos (show 0 < 1 + -T by linarith)
        linarith
      have Un : |U| ≠ 0 := (lt_of_lt_of_le (by norm_num) Ub).ne'
      obtain ⟨err, he⟩ : ∃ err, err = 6.01 + 1.0002*((51.51 + 5*(2:ℝ)^e)*T + 1.01*(1 + -T + T))/(1 + -T) := ⟨_, rfl⟩
      rw [← he] at near
      have k : ((51.51 + 5*(2:ℝ)^e)*T + 1.01*(1 + -T + T))/(1 + -T) ≤ ((5151/100 + 5*2^e)*((1-(p:ℝ))/2) + 101/100)/(1-(1-p)/2) := by
        refine div_le_div₀ (add_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)) ?_ (by linarith) (by linarith)
        have : (51.51 + 5*(2:ℝ)^e)*T ≤ (51.51 + 5*2^e)*((1-(p:ℝ))/2) := by gcongr
        norm_num at this ⊢; linarith
      have err1 : err ≤ 601/100 + 10002/10000*(((5151/100 + 5*2^e)*((1-(p:ℝ))/2) + 101/100)/(1-(1-p)/2)) := by
        rw [he, mul_div_assoc]; norm_num at k ⊢; linarith
      have err0 : 0 ≤ err := by
        by_contra n
        have n := not_le.mp n
        have : err/2^48 < 0 := div_neg_of_neg_of_pos n (by positivity)
        linarith [abs_nonneg (dv (asif_lgamma_log1p_df (AsIf.Erfcx.negPair (restPair a))) - U)]
      have err2 : err ≤ 100 := by
        refine err1.trans ?_
        have : ((5151/100 + 5*(2:ℝ)^e)*((1-(p:ℝ))/2) + 101/100)/(1-(1-p)/2) ≤ 10 := by
          rw [div_le_iff₀ (by linarith)]
          have : (5151/100 + 5*(2:ℝ)^e)*((1-(p:ℝ))/2) ≤ (5151/100 + 5*2^3)*(1/50) := by gcongr
          norm_num at this ⊢; linarith
        linarith
      have r' : Rel (asif_lgamma_log1p_df (AsIf.Erfcx.negPair (restPair a))) U (err/|U|) :=
        rel_abs o near rfl (by rw [div_mul_cancel₀ _ Un])
      refine rise_last (u := err) r' ?_ U0 U1 (by rw [div_mul_cancel₀ _ Un]) (goal (by linarith))
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) Ub)]
      calc err ≤ 100 := err2
        _ ≤ 2^24*(1/65) := by norm_num
        _ ≤ _ := by gcongr

end High


/-! ### Very small and very large arguments -/

section Ends
open Softplus (Rel)
variable {a x : W}

theorem tail_erfc (x : ℝ) : AsIfReal.Erf.tailAt 2 (2/√π) x = erfc x := by
  have p : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have one : √(((2:ℕ):ℝ)/2) = 1 := by norm_num
  unfold AsIfReal.Erf.tailAt AsIfReal.Erf.mills
  rw [one, erfc_eq_erfcx, one_mul, show -(((2:ℕ):ℝ)*x^2)/2 = -x^2 by push_cast; ring]
  field_simp

/-- The word with the sign `neg` and the magnitude `a`. -/
def withSign (neg : Bool) (a : W) : W := a ||| cond neg 0x80000000#32 0#32

theorem with_sign (neg : Bool) (h : a.toNat < 2^31) : (withSign neg a).toNat = cond neg (2^31) 0 + a.toNat := by
  unfold withSign
  cases neg
  · rw [Bool.cond_false, Bool.cond_false, BitVec.or_zero, Nat.zero_add]
  · rw [Bool.cond_true, Bool.cond_true, BitVec.toNat_or, Nat.or_comm, show (0x80000000#32 : W).toNat = 2^31*1 from rfl,
      ← Nat.two_pow_add_eq_or_of_lt h, Nat.mul_one]

theorem real_sign (neg : Bool) (h : a.toNat < 2^31) : real (withSign neg a) = cond neg (-real a) (real a) := by
  rw [Atan.real_of_code h]
  unfold real
  have e := with_sign neg h
  rw [val_signed]
  cases neg
  · rw [Bool.cond_false, Nat.zero_add] at e
    rw [ite_eq_right (by omega), e, Nat.mod_eq_of_lt h, Bool.cond_false, Int.cast_natCast]
  · rw [Bool.cond_true] at e
    rw [ite_eq_left (by omega), e, Nat.add_mod_left, Nat.mod_eq_of_lt h, Bool.cond_true, Int.cast_neg, Int.cast_natCast, neg_div]

/-- Bounds of a value from bounds of its code. -/
theorem code_low {c n : ℕ} (hc : value F.n c = n) (h : c ≤ a.toNat) (s : a.toNat < 2^31) : (n:ℝ)/2^149 ≤ real a := by
  rw [Atan.real_of_code s, ← hc]
  have := value_le.mpr h
  gcongr

theorem code_high {c n : ℕ} (hc : value F.n c = n) (h : a.toNat < c) (s : a.toNat < 2^31) : real a < (n:ℝ)/2^149 := by
  rw [Atan.real_of_code s, ← hc]
  have : value F.n a.toNat < value F.n c := by
    by_contra k
    exact absurd (value_le.mp (not_lt.mp k)) (by omega)
  have : (value F.n a.toNat : ℝ) < value F.n c := by exact_mod_cast this
  gcongr

theorem slope_rel : Rel slopePair (2/√π) 1 := by
  have e : slopePair = AsIfReal.Erff.stored := by unfold slopePair AsIfReal.Erff.stored; rw [show at1 ASIF_ERF0_HI 0#32 = 0x3f906ebb#32 by decide +kernel,
    show at1 ASIF_ERF0_LO 0#32 = 0xb37bd649#32 by decide +kernel]
  obtain ⟨o, -, -, near⟩ := AsIfReal.Erff.stored_near
  rw [e]
  refine ⟨o, near.trans ?_⟩
  rw [abs_of_pos factor_pos]
  have := factor_ge
  norm_num at this ⊢; linarith

/-- Half of the square of `2/√π`, and the stored number. -/
theorem second_near : |real 0x3f22f983#32 - (2/√π)^2/2| ≤ 3/10^8 ∧ finite 0x3f22f983#32 := by
  have v : real 0x3f22f983#32 = 10680707/2^24 := by
    unfold real; rw [show val 0x3f22f983#32 = 10680707*2^125 by decide +kernel]; push_cast; norm_num
  have s0 := sqrt_pos.mpr pi_pos
  have sq : (2/√π)^2/2 = 2/π := by rw [div_pow, sq_sqrt pi_pos.le]; ring
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  refine ⟨?_, by unfold finite; decide +kernel⟩
  rw [v, sq, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ pi_pos]; norm_num at p1 ⊢; linarith
  · rw [sub_le_comm, le_div_iff₀ pi_pos]; norm_num at p2 ⊢; linarith

theorem tiny_near (neg : Bool) (n1 : 0x20000000 ≤ a.toNat) (n2 : a.toNat < 0x32800000) :
    ∃ V, Nearest V (tinyMag (withSign neg a) a) ∧ |V - tinyF neg (real a)| ≤ 6/2^48*tinyF neg (real a) := by
  obtain ⟨M, K, m1, m2, k26, k149, q, k, v⟩ := AsIf.Sincos.split_spec (ax := a) (by omega) (by omega)
  have s31 : a.toNat < 2^31 := by omega
  have r : real a = (M:ℝ)/2^(23+K) := by
    rw [Atan.real_of_code s31, div_eq_div_iff (by positivity) (by positivity), pow_add,
      show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    have v' : (value F.n a.toNat : ℝ)*2^K = M*2^126 := by exact_mod_cast v
    linear_combination (2:ℝ)^23*v'
  have mR : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  obtain ⟨X, hX⟩ : ∃ X, X = (M:ℝ)/2^23 := ⟨_, rfl⟩
  have X1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by positivity)]; linarith
  have X2 : X ≤ 2 := by rw [hX, div_le_iff₀ (by positivity)]; linarith
  have xX : real a = X/2^K := by rw [r, hX, pow_add]; field_simp
  obtain ⟨sf, sr⟩ : finite (AsIf.Sincos.splitOf a).1 ∧ real (AsIf.Sincos.splitOf a).1 = X := by
    generalize (AsIf.Sincos.splitOf a).1 = w at *
    have w31 : w.toNat < 2^31 := by omega
    refine ⟨by unfold finite; rw [F_sign, F_inf, Nat.mod_eq_of_lt w31]; omega, ?_⟩
    rw [Atan.real_of_code w31, value_fields (by omega), show w.toNat % 2^23 = M - 2^23 by omega, show w.toNat/2^23 - 1 = 126 by omega,
      show 2^23 + (M - 2^23) = M by omega, hX]
    push_cast; rw [show (2:ℝ)^149 = 2^126*2^23 by norm_num]; field_simp; norm_num
  have a1 : 1/2^63 ≤ real a := le_trans (by norm_num) (code_low (c := 0x20000000) (n := 2^86) (by decide +kernel) n1 s31)
  have a2 : real a ≤ 1/2^26 := (code_high (c := 0x32800000) (n := 2^123) (by decide +kernel) n2 s31).le.trans (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = real a := ⟨_, rfl⟩
  rw [← ht] at a1 a2 xX
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) a1
  have fx : finite (withSign neg a) := by
    have := with_sign neg s31
    unfold finite; rw [F_sign, F_inf, this]; cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  obtain ⟨σ, hσ, rx⟩ : ∃ σ : ℝ, (σ = cond neg (-1) 1) ∧ real (withSign neg a) = σ*t := by
    refine ⟨_, rfl, ?_⟩; rw [real_sign neg s31, ht]; cases neg <;> simp
  have σ1 : |σ| = 1 := by rw [hσ]; cases neg <;> simp
  -- The coefficient.
  obtain ⟨c1, fc⟩ := second_near
  obtain ⟨V0, hV⟩ : ∃ V0, V0 = 2/√π := ⟨_, rfl⟩
  have V1 : 1.12 ≤ V0 := hV ▸ factor_ge
  have V2 : V0 ≤ 1.15 := hV ▸ factor_le
  have S := slope_rel
  have logs := small_logs (a := t) t0.le a2
  rw [← hV] at c1 S logs
  have c2 : (V0^2/2 : ℝ) ≤ 0.67 := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) V2 2) (by norm_num)).trans (by norm_num)
  have c3 : (0.6 : ℝ) ≤ V0^2/2 := le_trans (by norm_num) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) V1 2) (by norm_num))
  have cb := abs_le.mp c1
  have cx : |real 0x3f22f983#32 * real (withSign neg a)| ≤ 0.7*t := by
    rw [rx, abs_mul, abs_mul, σ1, one_mul, abs_of_pos t0]
    gcongr
    rw [abs_le]; constructor <;> norm_num at cb ⊢ <;> linarith
  obtain ⟨fw, ew⟩ := mul_real fc fx (cx.trans (by norm_num at a2 ⊢; linarith))
  have near : |real (fmul 0x3f22f983#32 (withSign neg a)) - σ*(V0^2/2)*t| ≤ 1/10^7*t := by
    have e : real 0x3f22f983#32*real (withSign neg a) - σ*(V0^2/2)*t = (real 0x3f22f983#32 - V0^2/2)*(σ*t) := by rw [rx]; ring
    have b : |(real 0x3f22f983#32 - V0^2/2)*(σ*t)| ≤ 3/10^8*t := by
      rw [abs_mul, abs_mul, σ1, one_mul, abs_of_pos t0]; gcongr
    have tri := abs_add_le (real (fmul 0x3f22f983#32 (withSign neg a)) - real 0x3f22f983#32*real (withSign neg a))
      (real 0x3f22f983#32*real (withSign neg a) - σ*(V0^2/2)*t)
    rw [sub_add_sub_cancel, e] at tri
    norm_num [-abs_nonneg] at ew cx b tri a1 ⊢; linarith
  unfold tinyMag coeffOf
  rw [show BitVec.ule 0x20000000#32 a = true from AsIf.Atan.ule_t n1, Bool.cond_true]
  generalize fmul 0x3f22f983#32 (withSign neg a) = w at *
  have wb : |real w| ≤ 0.7*t := by
    have tri := abs_add_le (real w - σ*(V0^2/2)*t) (σ*(V0^2/2)*t)
    rw [sub_add_cancel, abs_mul, abs_mul, σ1, one_mul, abs_of_pos t0, abs_of_nonneg (show 0 ≤ V0^2/2 by positivity)] at tri
    have : V0^2/2*t ≤ 0.67*t := by gcongr
    norm_num [-abs_nonneg] at *; linarith
  have wt : |real w| ≤ 1/2^26 := by norm_num [-abs_nonneg] at wb a2 ⊢; linarith
  have wt' := abs_le.mp wt
  have C0 : |V0 + real w| = V0 + real w := abs_of_pos (by norm_num at V1 wt' ⊢; linarith [wt'.1])
  have A0 : |V0| = V0 := abs_of_pos (by linarith)
  have R1 := S.addf (q := w) (τ := 3.04) fw (by norm_num) (by rw [C0, A0]; norm_num at V1 wt' ⊢; linarith [wt'.1])
    (by rw [A0]; norm_num [-abs_nonneg] at V2 wt ⊢; linarith) (by rw [C0, A0]; norm_num at V1 wt' ⊢; linarith [wt'.1])
  obtain ⟨C, hC⟩ : ∃ C, C = V0 + real w := ⟨_, rfl⟩
  rw [← hC] at R1
  have C1 : 1.1 ≤ C := by rw [hC]; norm_num at V1 wt' ⊢; linarith [wt'.1]
  have C2 : C ≤ 1.2 := by rw [hC]; norm_num at V2 wt' ⊢; linarith [wt'.2]
  have CX1 : 1.1 ≤ C*X := le_trans (by norm_num) (mul_le_mul C1 X1 (by norm_num) (by linarith))
  have CX2 : C*X ≤ 2.4 := (mul_le_mul C2 X2 (by linarith) (by norm_num)).trans (by norm_num)
  have aCX : |C*X| = C*X := abs_of_pos (by linarith)
  have R2 := R1.mulf (q := (AsIf.Sincos.splitOf a).1) (Q := X) (ε := 0) (τ := 5.05) sf (by rw [sr]; simp) (by norm_num) (by norm_num) (by norm_num)
    (by rw [aCX]; exact le_trans (by norm_num) CX1) (by rw [aCX]; exact CX2.trans (by norm_num)) (by norm_num)
  have pr := (mulf_real R1.ok sf (by
      have h := (R1.hi (by norm_num)).2
      rw [sr, abs_mul, abs_of_pos (show 0 < X by linarith)]
      rw [abs_of_pos (show 0 < C by linarith)] at h
      calc _ ≤ (1+1/2^22)*C*2 := by gcongr
        _ ≤ (1+1/2^22)*1.2*2 := by gcongr
        _ ≤ _ := by norm_num) (by
      have h := (R1.hi (by norm_num)).1
      rw [sr, abs_mul, abs_of_pos (show 0 < X by linarith)]
      rw [abs_of_pos (show 0 < C by linarith)] at h
      calc (1:ℝ)/2^60 ≤ (1-1/2^22)*1.1*1 := by norm_num
        _ ≤ (1-1/2^22)*C*1 := by gcongr
        _ ≤ _ := by gcongr)).1
  generalize asif_df_mul_f (asif_df_add_f slopePair w) (AsIf.Sincos.splitOf a).1 = p at *
  obtain ⟨-, ep⟩ := R2
  rw [aCX] at ep
  have epb := abs_le.mp ep
  have small : 5.05/2^48*(C*X) ≤ 1/2^40 := by
    calc 5.05/2^48*(C*X) ≤ 5.05/2^48*2.4 := by gcongr
      _ ≤ _ := by norm_num
  have p0 : 1 ≤ dv p := by norm_num at small CX1 epb ⊢; linarith [epb.1]
  have p4 : dv p ≤ 4 := by norm_num at small CX2 epb ⊢; linarith [epb.2]
  obtain ⟨z, pz⟩ := pr
  have N := AsIfReal.Erf.scaled_nearest (k := (AsIf.Sincos.splitOf a).2) (AsIfReal.Erf.pair_word pz (by linarith)) (le_trans (by norm_num) p0) p4
    (by rw [k]; omega) (by rw [k]; omega)
  rw [k, zpow_neg, zpow_natCast] at N
  refine ⟨_, N, ?_⟩
  -- The value and the function.
  have T : |tinyF neg t - (V0*t + σ*(V0^2/2)*t^2)| ≤ 2*t^3 := by
    rw [hσ]
    cases neg
    · simp only [tinyF, Bool.cond_false]; rw [one_mul]; exact logs.1
    · simp only [tinyF, Bool.cond_true]
      rw [show V0*t + -1*(V0^2/2)*t^2 = V0*t - V0^2/2*t^2 by ring]; exact logs.2
  have J0 : (0:ℝ) < 2^K := by positivity
  have e1 : C*X*(2^K)⁻¹ = V0*t + real w*t := by rw [hC, xX]; field_simp
  have b1 : |dv p*(2^K)⁻¹ - (V0*t + real w*t)| ≤ 5.05/2^48*(V0*t + real w*t) := by
    rw [← e1, ← sub_mul, abs_mul, abs_of_pos (show 0 < ((2:ℝ)^K)⁻¹ by positivity), ← mul_assoc]
    gcongr
  have b2 : |(V0*t + real w*t) - (V0*t + σ*(V0^2/2)*t^2)| ≤ 1/10^7*(t*t) := by
    rw [show (V0*t + real w*t) - (V0*t + σ*(V0^2/2)*t^2) = (real w - σ*(V0^2/2)*t)*t by ring, abs_mul, abs_of_pos t0, ← mul_assoc]
    gcongr
  have tt : t*t ≤ 1/2^26*t := by gcongr
  have ttt : t^3 ≤ 1/2^52*t := by
    calc t^3 = t*t*t := by ring
      _ ≤ 1/2^26*(1/2^26)*t := by gcongr
      _ = _ := by ring
  have wtt := abs_le.mp (show |real w*t| ≤ 1/2^26*t by rw [abs_mul, abs_of_pos t0]; gcongr)
  have low : 1.12*t ≤ V0*t := by gcongr
  have up : V0*t ≤ 1.15*t := by gcongr
  rw [← ht]
  generalize tinyF neg t = Y at *
  obtain ⟨T1, T2⟩ := abs_le.mp T
  obtain ⟨b3, b4⟩ := abs_le.mp b1
  obtain ⟨b5, b6⟩ := abs_le.mp b2
  obtain ⟨w1, w2⟩ := wtt
  clear T b1 b2
  generalize dv p*(2^K)⁻¹ = D at *
  generalize V0*t + σ*(V0^2/2)*t^2 = Z at *
  generalize real w*t = wt at *
  generalize V0*t = vt at *
  generalize t^3 = t3 at *
  generalize t*t = t2 at *
  rw [abs_le]
  clear ep epb small R1 S c1 cb cx ew near wb logs
  constructor <;> norm_num at T1 T2 b3 b4 b5 b6 w1 w2 tt ttt low up ⊢ <;> linarith

end Ends


/-! ### Large arguments -/

section Tops
variable {a x : W}

/-- A midpoint above `2^46`, next to the square of a word: the distance is a multiple of the grid of the square. -/
theorem mid_top {M e i : ℕ} (m1 : 2^23 ≤ M) (hi : i < 0x7f800000) (h : ((M:ℝ)*2^e)^2 < cut i) :
    ∃ K : ℤ, cut i = ((M:ℝ)*2^e)^2 + 4^e*K ∧ (e = 0 → K ≠ 17) := by
  have big : (2:ℝ)^46*4^e ≤ ((M:ℝ)*2^e)^2 := by
    have : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
    rw [mul_pow, ← pow_mul, mul_comm e 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    gcongr
    calc (2:ℝ)^46 = (2^23)^2 := by norm_num
      _ ≤ _ := by gcongr
  have i23 : 2^23 ≤ i := by
    by_contra c
    have m : mid i ≤ mid (2^23) := mid_mono (by omega)
    rw [show mid (2^23) = 2^24+1 by decide +kernel] at m
    have m : (mid i : ℝ) ≤ 2^24+1 := by exact_mod_cast m
    have p : (1:ℝ) ≤ 4^e := one_le_pow₀ (by norm_num)
    have : cut i ≤ 1 := by unfold cut; rw [div_le_one (by positivity)]; exact m.trans (by norm_num)
    have : (2:ℝ)^46*1 ≤ 2^46*4^e := by gcongr
    norm_num at this; linarith
  -- The midpoint is an odd multiple of a power of two.
  obtain ⟨m, f, m24, f0, mi⟩ : ∃ m f, m < 2^23 ∧ f < 254 ∧ mid i = (2*(2^23+m)+1)*2^f := by
    refine ⟨i % 2^23, i/2^23 - 1, by omega, by omega, ?_⟩
    unfold mid
    rw [value_fields (by omega)]
    by_cases l : i % 2^23 = 2^23 - 1
    · rw [value_fields (by omega), show (i+1)/2^23 - 1 = i/2^23 - 1 + 1 by omega, show (i+1) % 2^23 = 0 by omega, l, pow_succ]
      ring
    · rw [value_fields (by omega), show (i+1)/2^23 - 1 = i/2^23 - 1 by omega, show (i+1) % 2^23 = i % 2^23 + 1 by omega]
      ring
  have f1 : 172 + 2*e ≤ f := by
    by_contra c
    have h1 := big.trans h.le
    unfold cut at h1
    rw [mi, le_div_iff₀ (by positivity)] at h1
    push_cast at h1
    have m' : (m:ℝ) + 1 ≤ 2^23 := by exact_mod_cast m24
    have p : (2:ℝ)^f ≤ 2^(171+2*e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have q : (2*(2^23+(m:ℝ))+1)*2^f < 2^25*2^(171+2*e) := by
      have : (2*(2^23+(m:ℝ))+1) < 2^25 := by norm_num at m' ⊢; linarith
      calc _ < 2^25*(2:ℝ)^f := by gcongr
        _ ≤ _ := by gcongr
    rw [show (2:ℝ)^25*2^(171+2*e) = 2^46*4^e*2^150 by rw [pow_add, pow_mul]; norm_num; ring] at q
    linarith
  obtain ⟨t, ht⟩ : ∃ t, f = 172 + 2*e + t := ⟨f - (172+2*e), by omega⟩
  refine ⟨((2*(2^23+m)+1)*2^t*2^22 : ℕ) - ((M*M : ℕ) : ℤ), ?_, ?_⟩
  · unfold cut
    rw [mi, ht, div_eq_iff (by positivity)]
    push_cast
    have e4 : (2:ℝ)^(2*e) = 4^e := by rw [pow_mul]; norm_num
    have e5 : ((2:ℝ)^e)^2 = 4^e := by rw [← pow_mul, mul_comm e 2, e4]
    rw [pow_add, pow_add, mul_pow, e4, e5, show (2:ℝ)^172 = 4194304*2^150 by norm_num]
    ring
  · intro _ k
    have k : (2*(2^23+m)+1)*2^t*2^22 = M*M + 17 := by omega
    have s : M*M % 8 = 0 ∨ M*M % 8 = 1 ∨ M*M % 8 = 4 := by
      rw [Nat.mul_mod]
      have := Nat.mod_lt M (show 0 < 8 by decide)
      generalize M % 8 = r at *
      interval_cases r <;> decide
    have z : (2*(2^23+m)+1)*2^t*2^22 % 8 = 0 := by
      rw [show (2*(2^23+m)+1)*2^t*2^22 = 8*((2*(2^23+m)+1)*2^t*2^19) by ring]; exact Nat.mul_mod_right 8 _
    omega

/-- No midpoint lies between the square of a word plus 16 and plus `18+e`, except perhaps `17`. -/
theorem no_mid {M e i : ℕ} (m1 : 2^23 ≤ M) (hi : i < 0x7f800000) {r s : ℝ} (r0 : 16 < r) (r1 : r < 18+e) (s0 : 16 < s) (s1 : s < 18+e) :
    (cut i < ((M:ℝ)*2^e)^2 + r ∧ cut i < ((M:ℝ)*2^e)^2 + s) ∨ (((M:ℝ)*2^e)^2 + r < cut i ∧ ((M:ℝ)*2^e)^2 + s < cut i) := by
  by_cases lo : cut i ≤ ((M:ℝ)*2^e)^2 + 16
  · left; constructor <;> linarith
  by_cases up : ((M:ℝ)*2^e)^2 + (18+e) ≤ cut i
  · right; constructor <;> linarith
  exfalso
  have lo := not_le.mp lo
  have up := not_le.mp up
  obtain ⟨K, eq, ne⟩ := mid_top m1 hi (by linarith)
  rw [eq] at lo up
  have lo : (16:ℝ) < 4^e*K := by linarith
  have up : (4:ℝ)^e*K < 18 + e := by linarith
  have lo : (16:ℤ) < 4^e*K := by exact_mod_cast lo
  have up : (4:ℤ)^e*K < 18 + e := by exact_mod_cast up
  have K0 : 1 ≤ K := by
    by_contra c
    have : (4:ℤ)^e*K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    omega
  rcases e with _ | _ | _ | e
  · have := ne rfl; norm_num at lo up; omega
  · norm_num at lo up; omega
  · norm_num at lo up; omega
  · have g : (21:ℤ) + e ≤ 4^(e+3) := by
      have : e + 1 ≤ 4^e := Nat.lt_pow_self (by norm_num)
      have : (e:ℤ) + 1 ≤ 4^e := by exact_mod_cast this
      rw [pow_add]; norm_num; linarith
    have : (4:ℤ)^(e+3)*1 ≤ 4^(e+3)*K := by gcongr
    push_cast at up
    linarith

/-- The rounding function of the proofs gives the word nearest to `N/d` units. -/
theorem nearest_quotient {d : ℕ} (hd : 0 < d) (N : ℕ) {w : W} (hw : w.toNat = Grid.round F d N) :
    Nearest ((N:ℝ)/d/2^149) w := by
  have c := round_correct F hd N
  rw [F_inf, ← hw] at c
  refine ⟨c.1, fun i hi => ?_⟩
  rw [c.2 i hi]
  have D : (0:ℝ) < d := by exact_mod_cast hd
  have two : (2:ℝ)^150 = 2*2^149 := by norm_num
  have key : cut i = ((mid i : ℕ) : ℝ)/2/2^149 := by unfold cut; rw [two]; field_simp
  have m : mid i*d = d*value F.n i + d*value F.n (i+1) := by unfold mid; ring
  have p : (2:ℝ)^149 ≠ 0 := by positivity
  rw [key, div_lt_div_iff_of_pos_right (by positivity), div_left_inj₀ p, div_lt_div_iff₀ two_pos D,
    div_eq_div_iff two_ne_zero D.ne']
  have a : ((mid i : ℕ) : ℝ)*d < N*2 ↔ mid i*d < 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  have b : ((mid i : ℕ) : ℝ)*d = N*2 ↔ mid i*d = 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  rw [a, b, m]
  exact Iff.rfl

theorem fused_code {b c : W} (ha : finite a) (hb : finite b) (hc : finite c)
    (n : val a*val b + val c*(EFT.Product.scale F : ℤ) < 0) :
    (fmaf a b c).toNat = 2^31 + Grid.round F (EFT.Product.scale F) (val a*val b + val c*(EFT.Product.scale F : ℤ)).natAbs := by
  have key (x : ℤ) (z : Bool) (h : x < 0) : (BitVec.ofNat 32 (Fused.write F .nearest 0x7fc00000 (.finite x z))).toNat =
      2^31 + Grid.round F (EFT.Product.scale F) x.natAbs := by
    have bound : Fused.write F .nearest 0x7fc00000 (.finite x z) < 2^32 := AsIf.Fused.write_bound (f := F) (by decide) _ _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    change F.pack (AsIf.Fused.negative x z) _ = _
    rw [show AsIf.Fused.negative x z = true by unfold AsIf.Fused.negative; simp; omega]
    rfl
  unfold fmaf fused
  rw [read_val ha, read_val hb, read_val hc]
  exact key _ _ n

/-- `-log (erfcx x)` for a word from `2^23` on. -/
theorem rest_between {M e : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) :
    16 < -log (erfcx ((M:ℝ)*2^e)) ∧ -log (erfcx ((M:ℝ)*2^e)) < 18 + e := by
  have M1 : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have M2 : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have p : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x, x = (M:ℝ)*2^e := ⟨_, rfl⟩
  have x1 : (2:ℝ)^23 ≤ x := by rw [hx]; nlinarith
  have x2 : x ≤ 2^(24+e) := by rw [hx, pow_add]; gcongr
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x1
  rw [← hx]
  obtain ⟨b0, b1, -⟩ := erfcx_between (x := x) (le_trans (by norm_num) x1)
  have l0 := log_two_gt_d9
  have l1 := log_two_lt_d9
  have E := erfcx_pos x
  constructor
  · have h := log_le_log E b1
    rw [log_div (by norm_num) xp.ne'] at h
    have a := log_le_log (by positivity) x1
    rw [log_pow] at a
    have b := log_floor (u := 0.56419) (q := 0.5) (by norm_num) (by norm_num) (by norm_num)
    push_cast at a; norm_num at a b h l0 ⊢; linarith
  · have h := log_le_log (by positivity) b0
    rw [log_div (by norm_num) xp.ne'] at h
    have a := log_le_log xp x2
    rw [log_pow] at a
    have b : -1 ≤ log 0.458 := by
      have : exp (-1) ≤ 0.458 := exp_neg_one_lt_d9.le.trans (by norm_num)
      have := log_le_log (exp_pos _) this
      rwa [log_exp] at this
    have c : (e:ℝ)*log 2 ≤ e*1 := by gcongr; linarith
    push_cast at a; norm_num at a b h l1 ⊢; linarith

theorem nearest_beside {V Y : ℝ} {w : W} (N : Nearest V w)
    (h : ∀ i < 0x7f800000, (cut i < V ∧ cut i < Y) ∨ (V < cut i ∧ Y < cut i)) : Nearest Y w := by
  refine ⟨N.1, fun i hi => ?_⟩
  rw [N.2 i hi]
  rcases h i hi with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => .inl b, fun _ => .inl a⟩
  · constructor <;> rintro (c | c)
    · linarith
    · linarith [c.1]
    · linarith
    · linarith [c.1]

/-- **From `2^23` on** the C function rounds `-x^2 - 17`. -/
theorem big_rounds (s : x.toNat < 2^31) (lo : 0x4b000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Rounds (log (erfc (real x))) (fmaf (fneg x) x (fneg 0x41880000#32)) := by
  obtain ⟨M, e, m1, m2, r⟩ : ∃ M e : ℕ, 2^23 ≤ M ∧ M < 2^24 ∧ real x = (M:ℝ)*2^e := by
    refine ⟨2^23 + x.toNat % 2^23, x.toNat/2^23 - 150, by omega, by omega, ?_⟩
    rw [Atan.real_of_code s, value_fields (by omega), show x.toNat/2^23 - 1 = (x.toNat/2^23 - 150) + 149 by omega, pow_add]
    push_cast; field_simp; norm_num
  have v17 : val (fneg 0x41880000#32) = -(17*2^149) := by decide +kernel
  have fx : finite x := by unfold finite; rw [F_sign, F_inf, Nat.mod_eq_of_lt s]; exact hi
  have sc : (EFT.Product.scale F : ℤ) = 2^149 := by decide +kernel
  have N : val (fneg x)*val x + val (fneg 0x41880000#32)*(EFT.Product.scale F : ℤ) = -(val x*val x + 17*2^149*2^149) := by
    rw [show val (fneg x) = -val x from neg_val x, v17, sc]; ring
  have pos : 0 < val x*val x + 17*2^149*2^149 := add_pos_of_nonneg_of_pos (mul_self_nonneg _) (by norm_num)
  have code := fused_code (a := fneg x) (finite_neg fx) fx (show finite (fneg 0x41880000#32) by unfold finite; decide +kernel) (by rw [N]; exact neg_neg_of_pos pos)
  rw [N, Int.natAbs_neg] at code
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (val x*val x + 17*2^149*2^149).natAbs := ⟨_, rfl⟩
  have hn' : ((n:ℕ):ℤ) = val x*val x + 17*2^149*2^149 := by rw [hn]; exact Int.natAbs_of_nonneg pos.le
  rw [← hn] at code
  have bound := (round_correct F (Nat.pow_pos (by decide)) (d := EFT.Product.scale F) n).1
  rw [F_inf] at bound
  have near := nearest_quotient (d := EFT.Product.scale F) (Nat.pow_pos (by decide)) n
    (w := fmaf (fneg x) x (fneg 0x41880000#32) &&& 0x7fffffff#32) (by rw [mag_eq, code]; omega)
  have sq : ((n:ℕ):ℝ)/((EFT.Product.scale F : ℕ) : ℝ)/2^149 = ((M:ℝ)*2^e)^2 + 17 := by
    have a : ((n:ℕ):ℝ) = (val x:ℝ)*val x + 17*2^149*2^149 := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hn'
    have b : ((EFT.Product.scale F : ℕ) : ℝ) = 2^149 := by exact_mod_cast congrArg (Int.cast (R := ℝ)) sc
    rw [← r, a, b]; unfold real; field_simp
  rw [sq] at near
  obtain ⟨r0, r1⟩ := rest_between (e := e) m1 m2
  have val : -log (erfc (real x)) = ((M:ℝ)*2^e)^2 + -log (erfcx ((M:ℝ)*2^e)) := by rw [log_erfc, r]; ring
  have p : (0:ℝ) ≤ e := Nat.cast_nonneg e
  refine .inr ⟨?_, by rw [code]; omega, ?_⟩
  · have : 0 < -log (erfc (real x)) := by rw [val]; positivity
    linarith
  · rw [val]
    exact nearest_beside near fun i hi => no_mid m1 hi (by norm_num) (by linarith) r0 r1

/-- **From -5 down** the result is the word next to `ln 2`. -/
theorem ln2_rounds {t : ℝ} (h : 5 ≤ t) : Rounds (log (erfc (-t))) 0x3f317218#32 := by
  have l0 := log_two_gt_d9
  have l1 := log_two_lt_d9
  obtain ⟨-, -, b⟩ := erfcx_between (x := t) (by linarith)
  have E := erfc_pos t
  have small : erfc t ≤ 1/10^10 := by
    rw [erfc_eq_erfcx]
    have a : exp (-t^2) ≤ exp (-25) := exp_le_exp.mpr (by nlinarith)
    have e1 : exp (-25:ℝ) = (exp (-1))^25 := by rw [← exp_natCast_mul]; norm_num
    have e3 : (exp (-1:ℝ))^25 ≤ 0.3679^25 := pow_le_pow_left₀ (exp_pos _).le (exp_neg_one_lt_d9.le.trans (by norm_num)) 25
    calc _ ≤ 0.3679^25*0.4 := mul_le_mul (a.trans (e1.le.trans e3)) b (erfcx_pos t).le (by positivity)
      _ ≤ _ := by norm_num
  have v : log (erfc (-t)) = log 2 + log (1 - erfc t/2) := by
    rw [erfc_neg, ← log_mul (by norm_num) (by norm_num at small ⊢; linarith)]; congr 1; ring
  have hi : log (1 - erfc t/2) ≤ 0 := log_nonpos (by norm_num at small ⊢; linarith) (by linarith)
  have lo : -erfc t ≤ log (1 - erfc t/2) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num at small ⊢; linarith))
    have q : 0 < 1 - erfc t/2 := by norm_num at small ⊢; linarith
    rw [show 1 - (1 - erfc t/2)⁻¹ = -(erfc t/2)/(1 - erfc t/2) by
      rw [eq_div_iff q.ne', sub_mul, inv_mul_cancel₀ q.ne']; ring, le_div_iff₀ q]
    norm_num at small ⊢; nlinarith
  rw [v]
  refine .inl ⟨by norm_num at small l0 ⊢; linarith, AsIfReal.nearest_between (by decide) (by decide) ?_ ?_⟩
  · unfold cut
    rw [show mid ((0x3f317218#32 : W).toNat - 1) = 23258159*2^125 by decide +kernel]
    push_cast; norm_num at small l0 ⊢; linarith
  · unfold cut
    rw [show mid (0x3f317218#32 : W).toNat = 23258161*2^125 by decide +kernel]
    push_cast; norm_num at l1 ⊢; linarith

end Tops


/-! ### The spans -/

section Spans
open Softplus (Rel)
variable {a : W}

/-- The input for the integer `s` of a job. -/
def atQ (u : Job) (s : ℤ) : ℚ := cond (Nat.beq u.kind 0) (s/2^(u.r.g+u.j)) (cond (Nat.beq u.kind 3) (s*2^u.j/2^u.r.g) (s/2^u.r.g))

/-- The input for the argument `X` of the maker. -/
noncomputable def back (kind j : ℕ) (X : ℝ) : ℝ := cond (Nat.beq kind 0) (X/2^j) (cond (Nat.beq kind 3) (2^j*X) X)

/-- The shape of a job. -/
def shaped (u : Job) : Bool := Nat.ble 1 u.r.g && Nat.ble u.r.g 60 && decide (u.r.rel ≤ 2^52) && decide (2^23 ≤ u.r.lo) && decide (u.r.hi ≤ 2^24) &&
  cond (Nat.beq u.kind 0) (Nat.beq u.r.g 23 && Nat.ble 27 u.j && Nat.ble u.j 63)
    (cond (Nat.beq u.kind 3) (!u.neg && Nat.beq u.r.g 23 && Nat.ble u.j 60) (Nat.beq u.kind (cond u.neg 2 1)))

/-- The separation of a job is above the error of the C function. `t` tells the branch, and the rest are bounds of `erf` and of a
logarithm for it. -/
def fit (u : Job) (t : ℕ) (p q : ℤ) (L N : ℕ) : Bool :=
  let x0 := atQ u u.r.lo
  let x1 := atQ u u.r.hi
  let rate : ℚ := u.r.rel/2^32
  match t with
  | 0 => Nat.beq u.kind 0 && decide (6 ≤ rate)
  | 1 => decide (1/2^26 ≤ x0) && (decide (x1 ≤ 14513/2^20) && decide (25 ≤ rate))
  | 2 => decide (1/2^26 ≤ x0) && nearOk u.neg x0 x1 rate
  | 3 => Nat.ble 1 u.kind && (Nat.ble u.kind 2 && (decide (1/4 ≤ x0) && (decide (x1 ≤ 3/2) && (erfIn u.r.g u.r.lo.toNat p 1000000 &&
      (erfIn u.r.g u.r.hi.toNat 0 q && midOk u.neg (p/10^6) (q/10^6) (L/2^10) (cond (decide (x1 ≤ 1/2) || decide (1 ≤ x0)) (74/10) (98/10)) rate N)))))
  | 4 => !u.neg && fallOk x0 x1 (L/2^10) (cond (decide (x1 ≤ 10)) (265/10) 11) rate N
  | 5 => u.neg && (Nat.ble 1 u.kind && (Nat.ble u.kind 2 && (erfIn u.r.g u.r.lo.toNat p 1000000 && riseOk x0 x1 (p/10^6) rate N)))
  | _ => false

def fitAll : List Job → List (ℕ × ℤ × ℤ × ℕ × ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | u::us, c::cs => shaped u && (fit u c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 && fitAll us cs)

theorem fitAll_sound : ∀ {us : List Job} {cs : List (ℕ × ℤ × ℤ × ℕ × ℕ)}, fitAll us cs = true → ∀ u ∈ us, shaped u = true ∧ ∃ t p q L N, fit u t p q L N = true
  | [], _, _, _, m => absurd m List.not_mem_nil
  | v::us, [], h, _, _ => absurd h (by unfold fitAll; decide)
  | v::us, c::cs, h, u, m => by
    rw [fitAll, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨h.1, _, _, _, _, _, h.2.1⟩
    · exact fitAll_sound h.2.2 u m

theorem jobs_fit : fitAll jobs certs = true := by decide +kernel

/-! What the C function computes in its branches. -/

theorem sign_sel (neg : Bool) : ((cond neg 0x80000000#32 0#32 : W) != 0) = neg := by cases neg <;> decide

theorem out_tiny (neg : Bool) (h : a.toNat < 0x32800000) : outcome neg a = tinyMag (withSign neg a) a := by
  unfold AsIf.Logerfc.outcome AsIf.Logerfc.main
  rw [show BitVec.ult a 0x32800000#32 = true from AsIf.Atan.ult_t h, Bool.cond_true]
  change (tinyMag (withSign neg a) a ^^^ _) ^^^ _ = _
  generalize tinyMag (withSign neg a) a = y
  cases neg
  · exact flip_twice _
  · rw [Bool.cond_true, Bool.cond_true, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_zero]

theorem three_halves : finite 0x3fc00000#32 ∧ real 0x3fc00000#32 = 3/2 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  unfold real; rw [show val 0x3fc00000#32 = 3*2^148 by decide +kernel]; push_cast; norm_num

theorem one_quarter : finite 0x3e800000#32 ∧ real 0x3e800000#32 = 1/4 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  unfold real; rw [show val 0x3e800000#32 = 2^147 by decide +kernel]; push_cast; norm_num

theorem out_near (neg : Bool) (fa : finite a) (h : 0x32800000 ≤ a.toNat) (h1 : real a < 1/4) :
    outcome neg a = word (nearLog neg (erfPair a)) ^^^ cond neg 0#32 0x80000000#32 := by
  unfold AsIf.Logerfc.outcome AsIf.Logerfc.main
  rw [show BitVec.ult a 0x32800000#32 = false from AsIf.Atan.ult_f h, Bool.cond_false, sign_sel,
    AsIfReal.Exprel.flt_real fa three_halves.1, three_halves.2, decide_eq_true (show real a < 3/2 by linarith), Bool.cond_true,
    AsIfReal.Exprel.flt_real fa one_quarter.1, one_quarter.2, decide_eq_true h1, Bool.cond_true]

theorem out_mid (neg : Bool) (fa : finite a) (h : 0x32800000 ≤ a.toNat) (h1 : 1/4 ≤ real a) (h2 : real a < 3/2) :
    outcome neg a = word (midLog neg (erfPair a)) ^^^ cond neg 0#32 0x80000000#32 := by
  unfold AsIf.Logerfc.outcome AsIf.Logerfc.main
  rw [show BitVec.ult a 0x32800000#32 = false from AsIf.Atan.ult_f h, Bool.cond_false, sign_sel,
    AsIfReal.Exprel.flt_real fa three_halves.1, three_halves.2, decide_eq_true h2, Bool.cond_true,
    AsIfReal.Exprel.flt_real fa one_quarter.1, one_quarter.2, decide_eq_false (not_lt.mpr h1), Bool.cond_false]

theorem out_high (neg : Bool) (fa : finite a) (h : 0x32800000 ≤ a.toNat) (h1 : 3/2 ≤ real a) :
    outcome neg a = cond neg (word (riseLog a)) (word (fallLog a)) ^^^ cond neg 0#32 0x80000000#32 := by
  unfold AsIf.Logerfc.outcome AsIf.Logerfc.main
  rw [show BitVec.ult a 0x32800000#32 = false from AsIf.Atan.ult_f h, Bool.cond_false, sign_sel,
    AsIfReal.Exprel.flt_real fa three_halves.1, three_halves.2, decide_eq_false (not_lt.mpr h1), Bool.cond_false]

theorem atQ_mono (u : Job) {s t : ℤ} (h : s ≤ t) : ((atQ u s : ℚ) : ℝ) ≤ (atQ u t : ℚ) := by
  have : (s:ℚ) ≤ t := by exact_mod_cast h
  refine (Rat.cast_le (K := ℝ)).mpr ?_
  unfold atQ
  cases Nat.beq u.kind 0 <;> cases Nat.beq u.kind 3 <;> simp only [Bool.cond_true, Bool.cond_false] <;> gcongr

theorem atQ_strict (u : Job) {s t : ℤ} (h : s < t) : ((atQ u s : ℚ) : ℝ) < (atQ u t : ℚ) := by
  have : (s:ℚ) < t := by exact_mod_cast h
  refine (Rat.cast_lt (K := ℝ)).mpr ?_
  unfold atQ
  cases Nat.beq u.kind 0 <;> cases Nat.beq u.kind 3 <;> simp only [Bool.cond_true, Bool.cond_false] <;> gcongr

/-- An input of a job, with the rate of the job. -/
structure Place (u : Job) (rate : ℚ) (a : W) : Prop where
  s31 : a.toNat < 2^31
  fa : finite a
  low : 0x20000000 ≤ a.toNat
  k0 : u.kind = 0 → a.toNat < 0x32800000
  g1 : ((atQ u u.r.lo : ℚ) : ℝ) ≤ real a
  g2 : real a < (atQ u u.r.hi : ℚ)
  hr : rate = u.r.rel/2^32
  r20 : (rate:ℝ) ≤ 2^20
  lo0 : 0 ≤ u.r.lo
  hi0 : 0 ≤ u.r.hi

/-- The error of the C function at `a`. -/
def Near1 (u : Job) (rate : ℚ) (a : W) : Prop :=
  ∃ V, Nearest V (outcome u.neg a) ∧ |V - tinyF u.neg (real a)| ≤ (rate:ℝ)/2^48*tinyF u.neg (real a)

section Branches
variable {u : Job} {rate : ℚ} {p q : ℤ} {L N : ℕ}

theorem Place.pos (P : Place u rate a) : 0 < real a :=
  lt_of_lt_of_le (by positivity) (code_low (c := 0x20000000) (n := 2^86) (by decide +kernel) P.low P.s31)

theorem Place.kind_ne (P : Place u rate a) (h : (1:ℝ)/2^26 ≤ (atQ u u.r.lo : ℚ)) : 0x32800000 ≤ a.toNat := by
  by_contra c
  have k := code_high (c := 0x32800000) (n := 2^123) (by decide +kernel) (not_le.mp c) P.s31
  have g := h.trans P.g1
  norm_num at k g; linarith

/-- Kinds 1 and 2 have the plain grid. -/
theorem plain_at (x1 : 1 ≤ u.kind) (x2 : u.kind ≤ 2) {z : ℤ} (hz : 0 ≤ z) : ((atQ u z : ℚ) : ℝ) = (z.toNat:ℝ)/2^u.r.g := by
  unfold atQ
  rw [show Nat.beq u.kind 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega,
    show Nat.beq u.kind 3 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega, Bool.cond_false, Bool.cond_false]
  have c : (z:ℝ) = (z.toNat:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz).symm
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, c]

theorem near_0 (P : Place u rate a) (ok : (Nat.beq u.kind 0 && decide (6 ≤ rate)) = true) : Near1 u rate a := by
  rw [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at ok
  have k := P.k0 ok.1
  have r6 : (6:ℝ) ≤ rate := by exact_mod_cast ok.2
  obtain ⟨V, N, near⟩ := tiny_near u.neg P.low k
  unfold Near1
  rw [out_tiny u.neg k]
  exact ⟨V, N, near.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right r6 (by positivity)) (size_pos u.neg P.pos).le)⟩

theorem near_1 {x0 x1 : ℚ} (h0 : x0 = atQ u u.r.lo) (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (decide (1/2^26 ≤ x0) && (decide (x1 ≤ 14513/2^20) && decide (25 ≤ rate))) = true) : Near1 u rate a := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨b0, b1, r22⟩ := ok
  have b0 := (Rat.cast_le (K := ℝ)).mpr b0
  have b1 := (Rat.cast_le (K := ℝ)).mpr b1
  have r22 := (Rat.cast_le (K := ℝ)).mpr r22
  push_cast at b0 b1 r22
  have g1 := P.g1
  have g2 := P.g2
  have k := P.kind_ne (by rw [← h0]; exact b0)
  rw [← h0] at g1
  rw [← h1] at g2
  unfold Near1
  rw [out_near u.neg P.fa k (by norm_num at b1 ⊢; linarith)]
  exact word_near ((near_small u.neg P.fa (b0.trans g1) (g2.le.trans b1)).mono r22) (size_pos u.neg P.pos) P.r20

theorem near_2 {x0 x1 : ℚ} (h0 : x0 = atQ u u.r.lo) (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (decide (1/2^26 ≤ x0) && nearOk u.neg x0 x1 rate) = true) : Near1 u rate a := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨b0, ok⟩ := ok
  have b0 := (Rat.cast_le (K := ℝ)).mpr b0
  push_cast at b0
  have b1 : (x1:ℝ) ≤ 1/4 := by
    simp only [nearOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ((Rat.cast_le (K := ℝ)).mpr ok.2.2.1).trans_eq (by norm_num)
  have g1 := P.g1
  have g2 := P.g2
  have k := P.kind_ne (by rw [← h0]; exact b0)
  rw [← h0] at g1
  rw [← h1] at g2
  unfold Near1
  rw [out_near u.neg P.fa k (g2.trans_le b1)]
  exact word_near (near_rel ok P.fa g1 g2.le (b0.trans g1)) (size_pos u.neg P.pos) P.r20

theorem rate_cond {x0 x1 : ℚ} (g1 : (x0:ℝ) ≤ real a) (g2 : real a < x1) :
    cond (decide (1/2 ≤ real a ∧ real a < 1)) 9.8 7.4 ≤ ((cond (decide (x1 ≤ 1/2) || decide (1 ≤ x0)) (74/10) (98/10) : ℚ) : ℝ) := by
  by_cases c : x1 ≤ 1/2 ∨ 1 ≤ x0
  · have n : ¬ (1/2 ≤ real a ∧ real a < 1) := by
      rintro ⟨d1, d2⟩
      rcases c with c | c
      · have c := (Rat.cast_le (K := ℝ)).mpr c
        push_cast at c; linarith
      · have c := (Rat.cast_le (K := ℝ)).mpr c
        push_cast at c; linarith
    rw [show (decide (x1 ≤ 1/2) || decide (1 ≤ x0)) = true by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact c,
      Bool.cond_true, decide_eq_false n, Bool.cond_false]
    push_cast; norm_num
  · rw [show (decide (x1 ≤ 1/2) || decide (1 ≤ x0)) = false by
      rw [Bool.eq_false_iff, ne_eq, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact c, Bool.cond_false]
    push_cast
    cases decide (1/2 ≤ real a ∧ real a < 1)
    · rw [Bool.cond_false]; norm_num
    · rw [Bool.cond_true]; norm_num

theorem near_3 {x0 x1 : ℚ} (h0 : x0 = atQ u u.r.lo) (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (Nat.ble 1 u.kind && (Nat.ble u.kind 2 && (decide (1/4 ≤ x0) && (decide (x1 ≤ 3/2) && (erfIn u.r.g u.r.lo.toNat p 1000000 &&
      (erfIn u.r.g u.r.hi.toNat 0 q && midOk u.neg (p/10^6) (q/10^6) (L/2^10) (cond (decide (x1 ≤ 1/2) || decide (1 ≤ x0)) (74/10) (98/10)) rate N)))))) = true) :
    Near1 u rate a := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨u1, u2, b0, b1, e0, e1, ok⟩ := ok
  have b0 := (Rat.cast_le (K := ℝ)).mpr b0
  have b1 := (Rat.cast_le (K := ℝ)).mpr b1
  push_cast at b0 b1
  have e0 := (erf_in e0).1
  have e1 := (erf_in e1).2
  rw [← plain_at u1 u2 P.lo0, ← h0] at e0
  rw [← plain_at u1 u2 P.hi0, ← h1] at e1
  have g1 := P.g1
  have g2 := P.g2
  have k := P.kind_ne (by rw [← h0]; exact le_trans (by norm_num) b0)
  rw [← h0] at g1
  rw [← h1] at g2
  have e0 : (((p:ℚ)/10^6 : ℚ) : ℝ) ≤ erf (real a) := by push_cast; exact e0.trans (erf_strictMono.monotone g1)
  have e1 : erf (real a) ≤ (((q:ℚ)/10^6 : ℚ) : ℝ) := by push_cast; exact (erf_strictMono.monotone g2.le).trans e1
  have R := (erf_pair P.fa (le_trans (le_trans (by norm_num) b0) g1) ((g2.trans_le b1).trans (by norm_num))).mono (rate_cond g1 g2)
  unfold Near1
  rw [out_mid u.neg P.fa k (b0.trans g1) (g2.trans_le b1)]
  exact word_near (mid_rel ok P.pos R e0 e1) (size_pos u.neg P.pos) P.r20

theorem near_4 {x0 x1 : ℚ} (h0 : x0 = atQ u u.r.lo) (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (!u.neg && fallOk x0 x1 (L/2^10) (cond (decide (x1 ≤ 10)) (265/10) 11) rate N) = true) : Near1 u rate a := by
  rw [Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨n, ok⟩ := ok
  have b0 : (3:ℝ)/2 ≤ x0 := by
    simp only [fallOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).mpr ok.1)
  have M0 := size_pos u.neg P.pos
  have g1 := P.g1
  have g2 := P.g2
  have k := P.kind_ne (by rw [← h0]; exact le_trans (by norm_num) b0)
  rw [← h0] at g1
  rw [← h1] at g2
  unfold Near1
  rw [n] at M0 ⊢
  rw [out_high false P.fa k (b0.trans g1), Bool.cond_false]
  exact word_near (fall_zone ok P.fa g1 g2) M0 P.r20

theorem near_5 {x0 x1 : ℚ} (h0 : x0 = atQ u u.r.lo) (h1 : x1 = atQ u u.r.hi) (P : Place u rate a)
    (ok : (u.neg && (Nat.ble 1 u.kind && (Nat.ble u.kind 2 && (erfIn u.r.g u.r.lo.toNat p 1000000 && riseOk x0 x1 (p/10^6) rate N)))) = true) :
    Near1 u rate a := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨n, u1, u2, e0, ok⟩ := ok
  have b0 : (3:ℝ)/2 ≤ x0 := by
    simp only [riseOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).mpr ok.1)
  have e0 := (erf_in e0).1
  rw [← plain_at u1 u2 P.lo0, ← h0] at e0
  have e0 : (((p:ℚ)/10^6 : ℚ) : ℝ) ≤ erf (x0:ℝ) := by push_cast; exact e0
  have rp : (0:ℝ) ≤ rate := by rw [P.hr]; push_cast; positivity
  have M0 := size_pos u.neg P.pos
  have g1 := P.g1
  have g2 := P.g2
  have k := P.kind_ne (by rw [← h0]; exact le_trans (by norm_num) b0)
  rw [← h0] at g1
  rw [← h1] at g2
  unfold Near1
  rw [n] at M0 ⊢
  rw [out_high true P.fa k (b0.trans g1), Bool.cond_true]
  exact word_near (rise_zone ok e0 rp P.fa g1 g2) M0 P.r20

theorem near_job {t : ℕ} (P : Place u rate a) (ok : fit u t p q L N = true) : Near1 u rate a := by
  have hr := P.hr
  unfold fit at ok
  match t with
  | 0 => exact near_0 P (by rw [hr]; exact ok)
  | 1 => exact near_1 rfl rfl P (by rw [hr]; exact ok)
  | 2 => exact near_2 rfl rfl P (by rw [hr]; exact ok)
  | 3 => exact near_3 (p := p) (q := q) (L := L) (N := N) rfl rfl P (by rw [hr]; exact ok)
  | 4 => exact near_4 (L := L) (N := N) rfl rfl P (by rw [hr]; exact ok)
  | 5 => exact near_5 (p := p) (N := N) rfl rfl P (by rw [hr]; exact ok)
  | t+6 => exact absurd (show false = true from ok) Bool.false_ne_true

end Branches

/-- **The error of the C function** in a job. -/
theorem job_near {u : Job} {t : ℕ} {p q : ℤ} {L N : ℕ} (sh : shaped u = true) (ok : fit u t p q L N = true) {s : ℤ} (h1 : u.r.lo ≤ s) (h2 : s < u.r.hi)
    (s31 : a.toNat < 2^31) (fa : finite a) (ha : real a = (atQ u s : ℚ)) (low : 0x20000000 ≤ a.toNat)
    (k0 : u.kind = 0 → a.toNat < 0x32800000) :
    ∃ V, Nearest V (outcome u.neg a) ∧ |V - tinyF u.neg (real a)| ≤ (u.r.rel:ℝ)/2^80*tinyF u.neg (real a) := by
  obtain ⟨rate, hr⟩ : ∃ rate : ℚ, rate = u.r.rel/2^32 := ⟨_, rfl⟩
  have er : (u.r.rel:ℝ)/2^80 = (rate:ℝ)/2^48 := by rw [hr]; push_cast; rw [div_div]; norm_num
  simp only [shaped, Bool.and_eq_true, decide_eq_true_eq] at sh
  obtain ⟨⟨⟨-, rel⟩, lo⟩, -⟩ := sh.1
  have r20 : (rate:ℝ) ≤ 2^20 := by
    rw [hr]; push_cast; rw [div_le_iff₀ (by positivity)]
    have : (u.r.rel:ℝ) ≤ 2^52 := by exact_mod_cast rel
    exact this.trans (by norm_num)
  rw [er]
  exact near_job ⟨s31, fa, low, k0, by rw [ha]; exact atQ_mono u h1, by rw [ha]; exact atQ_strict u h2, hr, r20, by omega, by omega⟩ ok

end Spans


/-! ### The assembly -/

section Assembly
open Softplus (Rel)
variable {a x : W}

/-- The stored `√π`. -/
theorem inv_near : |((2:ℕ):ℝ)/(2/√π) - (invKappa:ℝ)/2^100| ≤ 1/2^98 := by
  have p := abs_le.mp pi_near
  have s0 := sqrt_pos.mpr pi_pos
  have sq : √π^2 = π := sq_sqrt pi_pos.le
  rw [show ((2:ℕ):ℝ)/(2/√π) = √π by push_cast; field_simp]
  have lo : (((invKappa:ℚ) - 4)/2^100)^2 ≤ piQ - 1/2^100 := by decide +kernel
  have hi : piQ + 1/2^100 ≤ (((invKappa:ℚ) + 4)/2^100)^2 := by decide +kernel
  have lo : (((invKappa:ℝ) - 4)/2^100)^2 ≤ (piQ:ℝ) - 1/2^100 := by
    have := (Rat.cast_le (K := ℝ)).mpr lo; push_cast at this; exact this
  have hi : (piQ:ℝ) + 1/2^100 ≤ (((invKappa:ℝ) + 4)/2^100)^2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hi; push_cast at this; exact this
  have l : ((invKappa:ℝ) - 4)/2^100 ≤ √π := le_of_sq_le_sq (by rw [sq]; linarith) s0.le
  have u : √π ≤ ((invKappa:ℝ) + 4)/2^100 := le_of_sq_le_sq (by rw [sq]; linarith) (by positivity)
  rw [abs_le]
  constructor
  · have := sub_div (invKappa:ℝ) 4 (2^100); norm_num at this l ⊢; linarith
  · have := add_div (invKappa:ℝ) 4 (2^100); norm_num at this u ⊢; linarith

/-- The function of a maker in terms of its argument. -/
theorem job_makes {u : Job} (sh : shaped u = true) (n l : ℕ) :
    Makes (makeOf u.kind u.neg u.j n l) (fun X => 1/2^60 ≤ X ∧ (u.kind = 0 ∨ u.kind = 3 → 1 ≤ X ∧ X ≤ 2)) (fun X => tinyF u.neg (back u.kind u.j X)) := by
  obtain ⟨kind, neg, j, r⟩ := u
  simp only [shaped, Bool.and_eq_true] at sh
  obtain ⟨-, sh⟩ := sh
  dsimp only at sh ⊢
  have two : (AsIf.Erf.kappa : ℝ) = AsIf.Erf.kappa := rfl
  have q2 := factor_le.trans (show (1.15:ℝ) ≤ 2 by norm_num)
  cases k0 : Nat.beq kind 0 with
  | true =>
    rw [k0, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at sh
    unfold makeOf back
    rw [k0, Bool.cond_true]
    simp only [Bool.cond_true]
    intro R z f hR ok y hy d
    exact tiny_makes neg sh.1.2 n R z f hR ok y hy (d.2 (.inl (Nat.eq_of_beq_eq_true k0)))
  | false =>
    rw [k0, Bool.cond_false] at sh
    cases k3 : Nat.beq kind 3 with
    | true =>
      rw [k3, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at sh
      obtain ⟨⟨rfl, -⟩, -⟩ := sh
      have e := Nat.eq_of_beq_eq_true k3
      subst e
      unfold back
      simp only [k0, k3, Bool.cond_true, Bool.cond_false]
      intro R z f hR ok y hy d
      have M := far_makes (c := 2) (Q := invKappa) (e := 2^48) (q := 2/√π) (.inr rfl) inv_near factor_pos j n l R z f hR ok y hy (d.2 (by simp))
      simp only [tail_erfc] at M
      exact M
    | false =>
      rw [k3, Bool.cond_false] at sh
      unfold back
      simp only [k0, k3, Bool.cond_false]
      cases neg with
      | true =>
        have e := Nat.eq_of_beq_eq_true sh
        rw [Bool.cond_true] at e
        subst e
        intro R z f hR ok y hy d
        have M := rise_makes kappa_near factor_pos q2 n (l+5) R z f hR ok y hy (le_trans (by positivity) d.1)
        simp only [tail_erfc] at M
        simp only [tinyF, Bool.cond_true]
        simp only [erfc, show ∀ t : ℝ, 2 - (1 - t) = 1 + t from fun t => by ring] at M
        exact M
      | false =>
        have e := Nat.eq_of_beq_eq_true sh
        rw [Bool.cond_false] at e
        subst e
        intro R z f hR ok y hy d
        have M := fall_makes (.inr rfl) kappa_near factor_pos q2 n l R z f hR ok y hy (le_trans (by positivity) d.1)
        simp only [tail_erfc] at M
        exact M

/-- The input from the grid integer of a job. -/
theorem input_real {kind j g m f : ℕ} (hf : f = cond (Nat.beq kind 0) (150-g-j) (cond (Nat.beq kind 3) (150-g+j) (150-g))) (f1 : 1 ≤ f)
    (hg : 1 ≤ g) (hg' : g ≤ 60) (low : kind = 0 → g + j ≤ 149) (e : a.toNat = f*2^23 + m) (m23 : m < 2^23) (s31 : a.toNat < 2^31) :
    real a = back kind j (((2^23 + m : ℕ) : ℝ)/2^g) := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [Atan.real_of_code s31, value_fields (by omega), show a.toNat/2^23 - 1 = f-1 by omega, show a.toNat%2^23 = m by omega]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  generalize ((2^23 + m : ℕ) : ℝ) = D
  unfold back
  cases k0 : Nat.beq kind 0 with
  | true =>
    rw [k0, Bool.cond_true] at hf
    have l := low (Nat.eq_of_beq_eq_true k0)
    have p : (2:ℝ)^(f-1)*2^g*2^j = 2^149 := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [Bool.cond_true, div_div, div_eq_div_iff T.ne' (by positivity), ← p]; ring
  | false =>
    rw [k0, Bool.cond_false] at hf
    rw [Bool.cond_false]
    cases k3 : Nat.beq kind 3 with
    | true =>
      rw [k3, Bool.cond_true] at hf
      have p : (2:ℝ)^(f-1)*2^g = 2^149*2^j := by rw [← pow_add, ← pow_add]; congr 1; omega
      rw [Bool.cond_true, mul_div_assoc', div_eq_div_iff T.ne' (by positivity)]
      linear_combination D*p
    | false =>
      rw [k3, Bool.cond_false] at hf
      have p : (2:ℝ)^(f-1)*2^g = 2^149 := by rw [← pow_add]; congr 1; omega
      rw [Bool.cond_false, div_eq_div_iff T.ne' (by positivity), ← p]; ring

theorem job_shape {u : Job} (sh : shaped u = true) : 1 ≤ u.r.g ∧ u.r.g ≤ 60 ∧ (u.kind = 0 → u.r.g = 23 ∧ 27 ≤ u.j ∧ u.j ≤ 63) ∧
    (u.kind = 3 → u.r.g = 23) := by
  simp only [shaped, Bool.and_eq_true, Nat.ble_eq] at sh
  obtain ⟨⟨⟨⟨⟨g1, g60⟩, -⟩, -⟩, -⟩, kinds⟩ := sh
  refine ⟨g1, g60, fun z => ?_, fun z => ?_⟩
  · rw [z, show Nat.beq 0 0 = true from rfl, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.ble_eq] at kinds
    exact ⟨kinds.1.1, kinds.1.2, kinds.2⟩
  · rw [z, show Nat.beq 3 0 = false from rfl, show Nat.beq 3 3 = true from rfl, Bool.cond_false, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true,
      Nat.beq_eq] at kinds
    exact kinds.1.2

theorem job_grid (u : Job) : u.field = cond (Nat.beq u.kind 0) (150-u.r.g-u.j) (cond (Nat.beq u.kind 3) (150-u.r.g+u.j) (150-u.r.g)) := by
  unfold Job.field backOf
  generalize 150 - u.r.g = g
  generalize u.j = j
  have p : 0 < 2^23 := by decide
  cases Nat.beq u.kind 0 with
  | true => rw [Bool.cond_true, Bool.cond_true, ← Nat.sub_mul, Nat.mul_div_cancel _ p]
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    cases Nat.beq u.kind 3 with
    | true => rw [Bool.cond_true, Bool.cond_true, ← Nat.add_mul, Nat.mul_div_cancel _ p]
    | false => rw [Bool.cond_false, Bool.cond_false, Nat.mul_div_cancel _ p]

/-- The magnitude of a job back from its word. -/
theorem job_code (u : Job) (m : ℕ) (h : u.kind = 0 → u.j ≤ 150 - u.r.g) : backOf u.kind u.j ((150-u.r.g)*2^23 + m) =
    (cond (Nat.beq u.kind 0) (150-u.r.g-u.j) (cond (Nat.beq u.kind 3) (150-u.r.g+u.j) (150-u.r.g)))*2^23 + m := by
  unfold backOf
  generalize 150 - u.r.g = g at *
  generalize u.j = j at *
  cases z : Nat.beq u.kind 0 with
  | true =>
    have l := Nat.mul_le_mul_right (2^23) (h (Nat.eq_of_beq_eq_true z))
    rw [Bool.cond_true, Bool.cond_true, Nat.sub_mul]
    exact Nat.sub_add_comm l
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    cases Nat.beq u.kind 3 with
    | true => rw [Bool.cond_true, Bool.cond_true, Nat.add_mul, Nat.add_right_comm]
    | false => rw [Bool.cond_false, Bool.cond_false]

/-- **`2^-63 ≤ a` up to the ends of the range**, without the table. -/
theorem ordinary_rounds (neg : Bool) (low : 0x20000000 ≤ a.toNat) (high : a.toNat < cond neg 0x40a00000 0x4b000000) (soft : a ∉ hardAbs neg) :
    Nearest (tinyF neg (real a)) (outcome neg a) := by
  have hi : a.toNat < 0x4b000000 := by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at high <;> omega
  have s31 : a.toNat < 2^31 := by omega
  have fa : finite a := by unfold finite; rw [F_sign, F_inf, Nat.mod_eq_of_lt s31]; omega
  obtain ⟨u, mem, un, uf, lo, up⟩ : ∃ u ∈ jobs, u.neg = neg ∧ u.field = a.toNat/2^23 ∧ u.r.lo ≤ ((2^23 + a.toNat%2^23 : ℕ) : ℤ) ∧
      ((2^23 + a.toNat%2^23 : ℕ) : ℤ) < u.r.hi := by
    cases neg
    · exact coverAll_sound covers_pos low high
    · exact coverAll_sound covers_neg low high
  clear high
  obtain ⟨m, hm⟩ : ∃ m, m = a.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = a.toNat/2^23 := ⟨_, rfl⟩
  have m23 : m < 2^23 := by omega
  have code : a.toNat = f*2^23 + m := by omega
  rw [← hf] at uf
  rw [← hm] at lo up
  have fr : 64 ≤ f ∧ f ≤ 149 := by omega
  have grid := uf.symm.trans (job_grid u)
  clear uf
  obtain ⟨swept, points⟩ := all_jobs u mem
  have sound := List.all_eq_true.mp jobs_sound u mem
  obtain ⟨sh, t, p, q, L, N, ok⟩ := fitAll_sound jobs_fit u mem
  obtain ⟨g1, g60, j63, g3⟩ := job_shape sh
  have value := input_real grid (by omega) g1 g60 (fun z => by have := j63 z; omega) code m23 s31
  obtain ⟨X, hX⟩ : ∃ X, X = ((2^23 + m : ℕ) : ℝ)/2^u.r.g := ⟨_, rfl⟩
  rw [← hX] at value
  have hXs : X*2^u.r.g = (((2^23 + m : ℕ) : ℤ) : ℝ) := by rw [hX]; push_cast; field_simp
  have Xb : (2:ℝ)^23 ≤ ((2^23 + m : ℕ) : ℝ) ∧ ((2^23 + m : ℕ) : ℝ) ≤ 2^24 := ⟨by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)], by
    exact_mod_cast (show 2^23 + m ≤ 2^24 by omega)⟩
  have dom : 1/2^60 ≤ X ∧ (u.kind = 0 ∨ u.kind = 3 → 1 ≤ X ∧ X ≤ 2) := by
    constructor
    · rw [hX, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (2:ℝ)^u.r.g ≤ 2^60 := pow_le_pow_right₀ (by norm_num) g60
        _ ≤ 2^23*2^60 := by norm_num
        _ ≤ _ := by gcongr; exact Xb.1
    · intro z
      have g : u.r.g = 23 := by rcases z with z | z; exacts [(j63 z).1, g3 z]
      rw [hX, g]
      exact ⟨by rw [le_div_iff₀ (by positivity), one_mul]; exact Xb.1, by rw [div_le_iff₀ (by positivity)]; exact Xb.2.trans (by norm_num)⟩
  subst un
  by_cases sk : (((2^23 + m : ℕ) : ℤ) - u.r.lo).toNat ∈ u.r.skip
  · have k := of_pointRange points sk lo up
    rw [AsIf.Sigmoid1.pointOk, forceWord_eq, List.contains_nil, Bool.false_or] at k
    have w : (AsIf.Exp.wordOf u.r.g ((2^23 + m : ℕ) : ℤ)).toNat = (150-u.r.g)*2^23 + m := by
      unfold AsIf.Exp.wordOf
      rw [decide_eq_false (by omega), Bool.cond_false, BitVec.toNat_ofNat, Int.natAbs_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have k := (codeF_sound k (a := a) (by rw [w, job_code u m (fun z => by have := j63 z; omega), ← grid, code])).resolve_left soft
    rw [value]
    exact point_nearest (job_makes sh 1 14) k hXs dom
  · obtain ⟨F0, far⟩ := span_far (job_makes sh u.r.n 8) sound swept lo up sk hXs dom
    have q1 : real a = (atQ u ((2^23 + m : ℕ) : ℤ) : ℚ) := by
      rw [value, hX]; unfold atQ back
      cases Nat.beq u.kind 0 <;> cases Nat.beq u.kind 3 <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;>
        first | rw [div_div, ← pow_add] | field_simp
    have below : u.kind = 0 → a.toNat < 0x32800000 := by
      intro z
      have := j63 z
      rw [z, show Nat.beq 0 0 = true from rfl, Bool.cond_true] at grid
      omega
    obtain ⟨V, N, near⟩ := job_near sh ok lo up s31 fa q1 low below
    rw [← value] at far
    exact nearest_of_far N near far

/-- The entries of the table. -/
theorem entry_rounds {neg : Bool} {y : W} (ok : AsIf.Logerfc.entryOk neg a y = true) (s31 : a.toNat < 2^31) : Nearest (tinyF neg (real a)) y := by
  unfold AsIf.Logerfc.entryOk at ok
  extract_lets k at ok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨lo, hi⟩, g1⟩, g60⟩, ok⟩ := ok
  obtain ⟨m, hm⟩ : ∃ m, m = a.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = a.toNat/2^23 := ⟨_, rfl⟩
  have m23 : m < 2^23 := by omega
  have code : a.toNat = f*2^23 + m := by omega
  rw [← hm] at ok
  have sh : shaped ⟨k.1, neg, k.2.1, ⟨k.2.2, 2^23, 2^24, 0, 0, 0, 0, 0, 0, 0, false, []⟩⟩ = true ∧
      f = cond (Nat.beq k.1 0) (150-k.2.2-k.2.1) (cond (Nat.beq k.1 3) (150-k.2.2+k.2.1) (150-k.2.2)) ∧ (k.1 = 0 ∨ k.1 = 3 → k.2.2 = 23) ∧
      (k.1 = 0 → k.2.2 + k.2.1 ≤ 149) := by
    have e1 : k = kindOf neg a.toNat := rfl
    clear_value k
    unfold kindOf at e1
    rw [← hf] at e1
    unfold shaped
    cases c1 : Nat.blt a.toNat 0x32800000 with
    | true =>
      rw [c1, Bool.cond_true] at e1
      have c1 := Nat.blt_eq.mp c1
      subst e1
      dsimp only at g1 g60 ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, show Nat.beq 0 0 = true from rfl, Bool.cond_true, Nat.beq_eq]
      refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by norm_num⟩, by norm_num⟩, by norm_num⟩, ⟨trivial, by omega⟩, by omega⟩, by omega, fun _ => trivial, fun _ => by omega⟩
    | false =>
      rw [c1, Bool.cond_false] at e1
      have c1 : ¬ a.toNat < 0x32800000 := fun h => by rw [Nat.blt_eq.mpr h] at c1; exact absurd c1 (by decide)
      cases neg with
      | true =>
        rw [Bool.cond_true] at e1
        subst e1
        dsimp only at g1 g60 ⊢
        simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 3 = false from rfl, Bool.cond_false,
          Bool.cond_true]
        exact ⟨⟨⟨⟨⟨⟨g1, g60⟩, by norm_num⟩, by norm_num⟩, by norm_num⟩, rfl⟩, by omega, by omega, by omega⟩
      | false =>
        rw [Bool.cond_false] at e1
        cases c2 : Nat.blt a.toNat 0x41200000 with
        | true =>
          rw [c2, Bool.cond_true] at e1
          subst e1
          dsimp only at g1 g60 ⊢
          simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 3 = false from rfl, Bool.cond_false]
          exact ⟨⟨⟨⟨⟨⟨g1, g60⟩, by norm_num⟩, by norm_num⟩, by norm_num⟩, rfl⟩, by omega, by omega, by omega⟩
        | false =>
          rw [c2, Bool.cond_false] at e1
          have c2 : ¬ a.toNat < 0x41200000 := fun h => by rw [Nat.blt_eq.mpr h] at c2; exact absurd c2 (by decide)
          subst e1
          dsimp only at g1 g60 ⊢
          simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, show Nat.beq 3 0 = false from rfl, show Nat.beq 3 3 = true from rfl, Bool.cond_false,
            Bool.cond_true, Bool.not_false, Nat.beq_eq]
          exact ⟨⟨⟨⟨⟨⟨g1, g60⟩, by norm_num⟩, by norm_num⟩, by norm_num⟩, ⟨trivial, trivial⟩, by omega⟩, by omega, fun _ => trivial, by omega⟩
  obtain ⟨sh, grid, g3, low⟩ := sh
  clear_value k
  obtain ⟨kind, j, g⟩ := k
  dsimp only at *
  have value := input_real grid (by omega) g1 g60 low code m23 s31
  obtain ⟨X, hX⟩ : ∃ X, X = ((2^23 + m : ℕ) : ℝ)/2^g := ⟨_, rfl⟩
  rw [← hX] at value
  have hXs : X*2^g = (((2^23 + m : ℕ) : ℤ) : ℝ) := by rw [hX]; push_cast; field_simp
  have Xb : (2:ℝ)^23 ≤ ((2^23 + m : ℕ) : ℝ) ∧ ((2^23 + m : ℕ) : ℝ) ≤ 2^24 := ⟨by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)], by
    exact_mod_cast (show 2^23 + m ≤ 2^24 by omega)⟩
  rw [value]
  refine point_nearest (job_makes sh 1 14) ok hXs ⟨?_, fun z => ?_⟩
  · rw [hX, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (2:ℝ)^g ≤ 2^60 := pow_le_pow_right₀ (by norm_num) g60
      _ ≤ 2^23*2^60 := by norm_num
      _ ≤ _ := by gcongr; exact Xb.1
  · rw [hX, g3 z]
    exact ⟨by rw [le_div_iff₀ (by positivity), one_mul]; exact Xb.1, by rw [div_le_iff₀ (by positivity)]; exact Xb.2.trans (by norm_num)⟩

/-- Below `2^-63` the result is that of `2/√π*x`. -/
theorem linear_rounds (neg : Bool) (n0 : 0 < a.toNat) (h : a.toNat < 0x20000000) : Nearest (tinyF neg (real a)) (outcome neg a) := by
  have s31 : a.toNat < 2^31 := by omega
  have e : outcome neg a = AsIf.Erf.tinyOf a := by
    rw [out_tiny neg (by omega)]
    unfold tinyMag coeffOf AsIf.Erf.tinyOf
    rw [show BitVec.ule 0x20000000#32 a = false from AsIf.Atan.ule_f h, Bool.cond_false,
      show at1 ASIF_ERF0_HI 0#32 = 0x3f906ebb#32 by decide +kernel, show at1 ASIF_ERF0_LO 0#32 = 0xb37bd649#32 by decide +kernel]
    rfl
  rw [e]
  have t1 : real a ≤ 1/2^63 := (code_high (c := 0x20000000) (n := 2^86) (by decide +kernel) h s31).le.trans (by norm_num)
  have t0 : 0 < real a := lt_of_lt_of_le (by positivity) (code_low (c := 1) (n := 1) (by decide +kernel) n0 s31)
  refine AsIfReal.Erff.tiny_nearest_of n0 (by omega) ?_
  have logs := small_logs (a := real a) t0.le (t1.trans (by norm_num))
  have f0 := factor_pos
  have f1 := factor_le
  generalize (2:ℝ)/√π = V at *
  generalize real a = t at *
  have c2 : V^2/2 ≤ 0.67 := by nlinarith
  have sq : V^2/2*t^2 ≤ 0.67*(1/2^63)*t := by
    calc V^2/2*t^2 = V^2/2*t*t := by ring
      _ ≤ _ := by gcongr
  have sq0 : 0 ≤ V^2/2*t^2 := by positivity
  have cu : 2*t^3 ≤ 1/2^100*t := by
    calc 2*t^3 = 2*t*t*t := by ring
      _ ≤ 2*(1/2^63)*(1/2^63)*t := by gcongr
      _ ≤ _ := by gcongr; norm_num
  cases neg
  · simp only [tinyF, Bool.cond_false]
    have l := abs_le.mp logs.1
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [l.1, l.2]
  · simp only [tinyF, Bool.cond_true]
    have l := abs_le.mp logs.2
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [l.1, l.2]

end Assembly

end AsIfReal.Logerfc

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIfReal.Erf AsIfReal.Logerfc

set_option maxRecDepth 10000

/-- **`logerfcf` is correctly rounded** for every finite input. The result for a zero is `+0`. -/
theorem logerfcf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_logerfcf_cr x = 0x00000000#32) ∨ Rounds (Real.log (erfc (real x))) (as_if_logerfcf_cr x) := by
  have top : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have lt := x.isLt
  by_cases z : x.toNat % 2^31 = 0
  · left
    refine ⟨?_, AsIf.Logerfc.eq_zero z⟩
    unfold real; rw [val_signed, z, show Grid.value F.n 0 = 0 by decide +kernel]; simp
  right
  obtain ⟨neg, hn⟩ : ∃ neg, neg = decide (2^31 ≤ x.toNat) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = AsIf.Atan.mag x := ⟨_, rfl⟩
  have ac : a.toNat = x.toNat % 2^31 := by rw [ha]; exact AsIf.Atan.mag_toNat x
  have a31 : a.toNat < 2^31 := by omega
  have ex : withSign neg a = x := by
    apply BitVec.eq_of_toNat_eq
    rw [with_sign neg a31, ac, hn]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, Bool.cond_true]; omega
    · rw [decide_eq_false s, Bool.cond_false]; omega
  have sg : AsIf.Atan.sign x = cond neg 0x80000000#32 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (AsIf.Atan.sign x).toNat = x.toNat/2^31*2^31 from sign_eq x, hn]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, Bool.cond_true]; change _ = 2^31; omega
    · rw [decide_eq_false s, Bool.cond_false]; change _ = 0; omega
  have rx : real x = cond neg (-real a) (real a) := by rw [← AsIfReal.Logerfc.real_sign neg a31, ex]
  have pos : 0 < real a := lt_of_lt_of_le (by positivity) (code_low (c := 1) (n := 1) (by decide +kernel) (by omega) a31)
  -- The ends.
  by_cases big : neg = false ∧ 0x4b000000 ≤ x.toNat
  · have s : x.toNat < 2^31 := by
      by_contra c; rw [decide_eq_true (not_lt.mp c)] at hn; exact absurd (hn.symm.trans big.1) (by decide)
    rw [AsIf.Logerfc.eq_big s big.2 (by omega)]
    exact big_rounds s big.2 (by omega)
  by_cases five : neg = true ∧ 0x40a00000 ≤ x.toNat % 2^31
  · have s : 2^31 ≤ x.toNat := by rw [five.1] at hn; exact of_decide_eq_true hn.symm
    rw [AsIf.Logerfc.eq_ln2 s five.2 top, rx, five.1, Bool.cond_true]
    exact ln2_rounds (le_trans (by norm_num) (code_low (c := 0x40a00000) (n := 5*2^149) (by decide +kernel) (by omega) a31))
  -- The magnitude decides.
  have value : Real.log (erfc (real x)) = if !neg then -tinyF neg (real a) else tinyF neg (real a) := by
    rw [rx]
    cases neg
    · simp only [Bool.cond_false, Bool.not_false, ite_true, tinyF]; rw [neg_neg]; rfl
    · simp only [Bool.cond_true, Bool.not_true, Bool.false_eq_true, ite_false, tinyF]; unfold erfc; rw [erf_neg, sub_neg_eq_add]
  have finish {y : W} (N : Nearest (tinyF neg (real a)) y) (e : as_if_logerfcf_cr x = y ^^^ cond neg 0#32 0x80000000#32) :
      Rounds (Real.log (erfc (real x))) (as_if_logerfcf_cr x) := by
    rw [value, e]
    have := rounds_flip (size_pos neg pos) N (!neg)
    cases neg <;> exact this
  have cancel (y : W) : (y ^^^ cond neg 0#32 0x80000000#32) ^^^ cond neg 0#32 0x80000000#32 = y := by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hiP : neg = false → a.toNat < 0x4b000000 := by
    intro n
    have : ¬ 0x4b000000 ≤ x.toNat := fun c => big ⟨n, c⟩
    omega
  have hiN : neg = true → a.toNat < 0x40a00000 := by
    intro n
    have : ¬ 0x40a00000 ≤ x.toNat % 2^31 := fun c => five ⟨n, c⟩
    omega
  have a4b : a.toNat < 0x4b000000 := by
    cases h : neg
    · exact hiP h
    · have := hiN h; omega
  rcases AsIf.Logerfc.eq_main (x := x) z (by omega) (fun s => by rw [← ac]; exact hiN (by rw [hn]; exact decide_eq_true s)) with
    ⟨l, hl, e1, e2⟩ | ⟨miss, e2⟩
  · -- A hit in the table.
    have k := List.all_eq_true.mp AsIf.Logerfc.entries_ok l hl
    rw [← e1, ← e2] at k
    refine finish (y := as_if_logerfcf_cr x ^^^ cond neg 0#32 0x80000000#32) (entry_rounds ?_ a31) (cancel _).symm
    change cond (AsIf.Atan.sign x == 0#32) _ _ = true at k
    rw [sg] at k
    cases h : neg
    · rw [h, Bool.cond_false, show ((0#32 : W) == 0#32) = true by decide, Bool.cond_true] at k
      rw [h] at ex
      rw [show a = x by rw [← ex]; unfold withSign; rw [Bool.cond_false, BitVec.or_zero], Bool.cond_false]
      exact k
    · rw [h, Bool.cond_true, show ((0x80000000#32 : W) == 0#32) = false by decide, Bool.cond_false] at k
      rw [Bool.cond_true, BitVec.xor_zero, ha]
      exact k
  · -- The computed value.
    have soft : a ∉ AsIf.Logerfc.hardAbs neg := by
      intro m
      apply miss
      rw [AsIf.Logerfc.hard_split, List.mem_append]
      cases h : neg
      · left
        rw [h] at m ex
        rwa [show a = x by rw [← ex]; unfold withSign; rw [Bool.cond_false, BitVec.or_zero]] at m
      · right
        rw [h] at m ex
        exact List.mem_map.mpr ⟨a, m, ex⟩
    have e3 : as_if_logerfcf_cr x = AsIf.Logerfc.outcome neg a ^^^ cond neg 0#32 0x80000000#32 := by
      rw [e2, sg, ← ha]
      unfold AsIf.Logerfc.outcome
      rw [cancel]
      congr 1
      exact ex.symm
    refine finish ?_ e3
    by_cases l : a.toNat < 0x20000000
    · exact linear_rounds neg (by omega) l
    · refine ordinary_rounds neg (not_lt.mp l) ?_ soft
      cases h : neg
      · exact hiP h
      · exact hiN h

theorem logerfcf_infinity : as_if_logerfcf_cr 0x7f800000#32 = 0xff800000#32 ∧ as_if_logerfcf_cr 0xff800000#32 = 0x3f317218#32 := by
  constructor <;> decide +kernel

/-- A NaN gives the default NaN. -/
theorem logerfcf_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_logerfcf_cr x = 0x7fc00000#32 := by
  rw [AsIf.Logerfc.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

/-- **Zeros, infinities and NaN.** -/
theorem logerfcf_special : as_if_logerfcf_cr 0#32 = 0#32 ∧ as_if_logerfcf_cr 0x80000000#32 = 0#32 ∧
    as_if_logerfcf_cr 0x7f800000#32 = 0xff800000#32 ∧ as_if_logerfcf_cr 0xff800000#32 = 0x3f317218#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_logerfcf_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, logerfcf_infinity.1, logerfcf_infinity.2, fun _ h => logerfcf_nan h⟩

end AsIfReal

