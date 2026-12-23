import AsIfReal.BesselKLow
import AsIfReal.BesselKWide
import AsIfReal.BesselKTrail
import AsIf.MathCore.BesselKSeries

/-!
The constant and the coefficients of the series of `K_0` below 2, and the polynomial of the C code for them.
-/

namespace AsIfReal.BesselK
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK Softsign AsIfReal.Erf
open AsIf.Sweep (forceNat_eq)
open AsIf.BesselI (evalT)
open AsIfReal.BesselI (fit_ok fit_mono fit_dv real_of_val addf_fit)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem Y_plain (n : ℕ) (x : ℝ) : Y false n x = besselK n x := by unfold Y; rw [Bool.cond_false, one_mul]
theorem Y_scaled (n : ℕ) (x : ℝ) : Y true n x = exp x*besselK n x := by unfold Y; rw [Bool.cond_true]

/-! ### The constant -/

theorem harQ_real (k : ℕ) : ((harQ k : ℚ) : ℝ) = har k := by
  induction k with
  | zero => simp [harQ, har]
  | succ k ih => rw [harQ, har, ← ih]; push_cast; ring

theorem fact_eq (k : ℕ) : fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fact, Nat.factorial_succ, ih]

theorem coef0_real (c : ℚ) (k : ℕ) : ((coef0 c k : ℚ) : ℝ) = ((c:ℝ) + har k)/(k.factorial:ℝ)^2 := by
  unfold coef0; rw [fact_eq]; push_cast; rw [harQ_real]

theorem sumQ_real (f : ℕ → ℚ) (N : ℕ) : ((sumQ f N : ℚ) : ℝ) = ∑ k ∈ Finset.range N, (f k : ℝ) := by
  induction N with
  | zero => simp [sumQ]
  | succ N ih => rw [sumQ, Finset.sum_range_succ, ← ih]; push_cast; ring

theorem cr0_eq (k : ℕ) : cr0 k = cK*ci k + cs k := by unfold cr0 ci cs; ring

theorem cr0_small : Small cr0 (|cK| + 1) := fun k => by
  have a := mul_le_mul_of_nonneg_left (ci_small k) (abs_nonneg cK)
  have b := cs_small k
  rw [cr0_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, show (|cK| + 1)/(k.factorial:ℝ) = |cK| *(1/k.factorial) + 1/k.factorial by ring]
  linarith

theorem coef_diff (k : ℕ) : cr0 k - (coef0 eulerQ k : ℝ) = (cK - (eulerQ : ℚ))*ci k := by
  rw [coef0_real]; unfold cr0 ci; ring

theorem fact22 : (3:ℝ)/(22 : ℕ).factorial ≤ 1/2^68 := by norm_num [Nat.factorial]

theorem at_two : at' false 408 (cellLo false 408) = 2 := by
  have e : 2^cellS false 408*cellLo false 408 = 2*(2^53*2^cellG false 408) := by decide +kernel
  have e : (2:ℝ)^cellS false 408*cellLo false 408 = 2*(2^53*2^cellG false 408) := by exact_mod_cast e
  unfold at' wid
  rw [div_mul_eq_mul_div, div_div, div_eq_iff (by positivity), e]

/-- The constant of the logarithmic series is `-γ`, here as a number. -/
theorem cK_near : |cK - ((eulerQ : ℚ) : ℝ)| ≤ 1/2^63 := by
  have h := const_ok
  simp only [constOk, cellLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have c := cell_line (v := false) (n := 0) (i := 408) (m := cellLo false 408) (by norm_num) (by decide) le_rfl (by decide +kernel)
  rw [at_two, Erf.ev_int, Y_plain] at c
  generalize Poly.eval (cellLine false 0 408) ((cellLo false 408:ℤ)-(cellO false 408:ℤ)) = S at *
  have T : sumQ (coef0 eulerQ) 22 ≤ 1 := by decide +kernel
  have h1 : ((((S:ℚ)/2^lineU false 0 408 - sumQ (coef0 eulerQ) 22 : ℚ)) : ℝ) ≤ ((1/2^64 : ℚ) : ℝ) := Rat.cast_le.mpr h1
  have h2 : (((sumQ (coef0 eulerQ) 22 - (S:ℚ)/2^lineU false 0 408 : ℚ)) : ℝ) ≤ ((1/2^64 : ℚ) : ℝ) := Rat.cast_le.mpr h2
  have T : ((sumQ (coef0 eulerQ) 22 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast T
  rw [Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] at h1 h2
  have h3 : ((1/2^64 : ℚ) : ℝ) = 1/2^64 := by push_cast; rfl
  rw [h3] at h1 h2
  generalize (S:ℝ)/2^lineU false 0 408 = s at *
  have s1 := K0_series (x := 2) two_pos
  rw [show (2:ℝ)/2 = 1 by norm_num, log_one, zero_mul, _root_.sub_zero, show (2:ℝ)^2/4 = 1 by norm_num] at s1
  have s2 := ser_near cr0_small 22 (z := 1) (by norm_num)
  simp only [one_pow, mul_one] at s2
  rw [← s1] at s2
  have F := fact22
  have F2 : (|cK| + 1)*(3/((22 : ℕ).factorial:ℝ)) ≤ (|cK| + 1)*(1/2^68) := mul_le_mul_of_nonneg_left F (by positivity)
  have s2 := s2.trans F2
  have W : (1:ℝ) ≤ ∑ k ∈ Finset.range 22, ci k := by
    have := Finset.single_le_sum (f := ci) (s := Finset.range 22) (fun k _ => by unfold ci; positivity)
      (Finset.mem_range.mpr (by norm_num : 0 < 22))
    refine le_trans (le_of_eq ?_) this
    unfold ci; norm_num [Nat.factorial]
  have D : ∑ k ∈ Finset.range 22, cr0 k - ((sumQ (coef0 eulerQ) 22 : ℚ) : ℝ) = (cK - (eulerQ : ℚ))*∑ k ∈ Finset.range 22, ci k := by
    rw [sumQ_real, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => coef_diff k
  have E : |((eulerQ : ℚ) : ℝ)| ≤ 0.6 := by
    have : |eulerQ| ≤ 6/10 := by decide +kernel
    have : ((|eulerQ| : ℚ) : ℝ) ≤ ((6/10 : ℚ) : ℝ) := Rat.cast_le.mpr this
    rw [Rat.cast_abs] at this; exact this.trans (by norm_num)
  have t := abs_near (le_refl |cK - ((eulerQ : ℚ) : ℝ)|)
  have M : |cK - ((eulerQ : ℚ) : ℝ)| ≤ |∑ k ∈ Finset.range 22, cr0 k - ((sumQ (coef0 eulerQ) 22 : ℚ) : ℝ)| := by
    rw [D, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos W)]
    exact le_mul_of_one_le_right (abs_nonneg _) W
  have K0 := (K0_pos (x := 2) two_pos).le
  generalize ∑ k ∈ Finset.range 22, cr0 k = z at *
  generalize ((sumQ (coef0 eulerQ) 22 : ℚ) : ℝ) = q at *
  generalize besselK 0 2 = y at *
  generalize |cK - ((eulerQ : ℚ) : ℝ)| = d at *
  generalize |cK| = c0 at *
  obtain ⟨c1, c2⟩ := abs_le.mp c
  obtain ⟨b1, b2⟩ := abs_le.mp s2
  have : |z - q| ≤ (c0+1)*(1/2^68) + y/2^72 + 1/2^64 := by rw [abs_le]; constructor <;> linarith
  have y2 : y ≤ 2 := by norm_num at *; linarith
  norm_num at *; linarith

theorem cK_small : |cK| ≤ 0.58 := by
  have a := abs_near cK_near
  have : |eulerQ| ≤ 578/1000 := by decide +kernel
  have : ((|eulerQ| : ℚ) : ℝ) ≤ ((578/1000 : ℚ) : ℝ) := Rat.cast_le.mpr this
  rw [Rat.cast_abs] at this
  norm_num [-abs_nonneg] at *; linarith

/-! ### The series -/

theorem ev_sum (x : ℝ) : ∀ l : List ℤ, ev l x = ∑ k ∈ Finset.range l.length, ((l.getD k 0 : ℤ) : ℝ)*x^k
  | [] => by rw [List.length_nil, Finset.range_zero, Finset.sum_empty]; rfl
  | a::l => by
    change (a:ℝ) + x*ev l x = _
    rw [List.length_cons, Finset.sum_range_succ', ev_sum x l, Finset.mul_sum, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [List.getD_cons_succ, pow_succ]; ring
    · rw [List.getD_cons_zero, pow_zero, mul_one]

/-- A list of rounded coefficients. -/
theorem floors_sound {f : ℕ → ℚ} {l : List ℤ} (h : floorsOk f l = true) {z : ℝ} (hz : |z| ≤ 1) :
    |ev l z/2^130 - ∑ k ∈ Finset.range l.length, (f k : ℝ)*z^k| ≤ (l.length : ℝ)/2^130 := by
  rw [ev_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have t (k : ℕ) (hk : k ∈ Finset.range l.length) : |((l.getD k 0 : ℤ) : ℝ)*z^k/2^130 - (f k : ℝ)*z^k| ≤ 1/2^130 := by
    simp only [floorsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b⟩ := h k (Finset.mem_range.mp hk)
    generalize l.getD k 0 = c at *
    have a : (c:ℝ) ≤ f k*2^130 := by exact_mod_cast a
    have b : (f k:ℝ)*2^130 ≤ c+1 := by exact_mod_cast b
    have p : |z^k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
    have q : |(c:ℝ)/2^130 - f k| ≤ 1/2^130 := by
      rw [show (c:ℝ)/2^130 - f k = (c - f k*2^130)/2^130 by field_simp, abs_div, abs_of_pos (show (0:ℝ) < 2^130 by positivity)]
      gcongr; rw [abs_le]; constructor <;> linarith
    rw [show (c:ℝ)*z^k/2^130 - f k*z^k = ((c:ℝ)/2^130 - f k)*z^k by ring]
    exact (mul_le_abs q p).trans (by rw [mul_one])
  refine (Finset.sum_le_sum t).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem ser0_near {z : ℝ} (hz : |z| ≤ 1) : |ser cr0 z - ev low0 z/2^130| ≤ 1/2^58 := by
  have a := floors_sound low0_ok hz
  rw [show low0.length = 22 by decide] at a
  have b := ser_near cr0_small 22 hz
  have F2 : (|cK| + 1)*(3/((22 : ℕ).factorial:ℝ)) ≤ (0.58 + 1)*(1/2^68) := mul_le_mul (by linarith [cK_small]) fact22 (by positivity) (by norm_num)
  have b := b.trans F2
  have c : |∑ k ∈ Finset.range 22, cr0 k*z^k - ∑ k ∈ Finset.range 22, (coef0 eulerQ k : ℝ)*z^k| ≤ 22/2^63 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have t (k : ℕ) (_ : k ∈ Finset.range 22) : |cr0 k*z^k - (coef0 eulerQ k : ℝ)*z^k| ≤ 1/2^63 := by
      have p : |z^k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
      have q : |ci k| ≤ 1 := by
        refine (ci_small k).trans ?_
        rw [div_le_one (fact_pos k)]; exact one_le_fact k
      rw [← sub_mul, coef_diff]
      exact (mul_le_abs (mul_le_abs cK_near q) p).trans (by rw [mul_one, mul_one])
    refine (Finset.sum_le_sum t).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  generalize ∑ k ∈ Finset.range 22, cr0 k*z^k = s at *
  generalize ∑ k ∈ Finset.range 22, (coef0 eulerQ k : ℝ)*z^k = t at *
  generalize ev low0 z/2^130 = w at *
  obtain ⟨a1, a2⟩ := abs_le.mp a
  obtain ⟨b1, b2⟩ := abs_le.mp b
  obtain ⟨c1, c2⟩ := abs_le.mp c
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- The polynomial `R0` in `u = x²/2-1`. -/
theorem rest_table {u : ℝ} (hu : |u| ≤ 1) : |Erf.poly R0 u - ser cr0 ((u+1)/2)| ≤ 1/4/2^48 := by
  have a := BesselI.seriesOk_sound table_R0 hu
  have b := ev_zoom 1 1 low0 hu
  rw [show low0.length = 22 by decide, pow_one, Int.cast_one] at b
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have c := ser0_near (z := (u+1)/2) (by rw [abs_le]; constructor <;> linarith)
  have d : ((17*2^101/100 : ℕ) : ℝ) ≤ 17*2^101/100 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 17*2^101) (n := 100)
  generalize ev (zoom 1 1 low0) u = z0 at *
  generalize ev low0 ((u+1)/2) = z1 at *
  generalize ((17*2^101/100 : ℕ) : ℝ) = n0 at *
  obtain ⟨a, a'⟩ := abs_le.mp a
  obtain ⟨b, b'⟩ := abs_le.mp b
  obtain ⟨c, c'⟩ := abs_le.mp c
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- The first term, for tiny `z`. -/
theorem ser_first {a : ℕ → ℝ} {C : ℝ} (h : Small a C) {z : ℝ} (hz : |z| ≤ 1) : |ser a z - a 0| ≤ |z| *(3*C) := by
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (h 0); simpa using this
  have e : ser a z = a 0 + z*ser (fun k => a (k+1)) z := by
    unfold ser
    rw [(h.summable z).tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · simp
    · exact tsum_congr fun k => by ring
  have s : Small (fun k => a (k+1)) C := fun k => (h (k+1)).trans (by
    have := fact_pos k
    refine div_le_div_of_nonneg_left C0 this ?_
    rw [fact_step]; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have b := ser_near s 0 hz
  rw [Finset.range_zero, Finset.sum_empty, _root_.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one] at b
  rw [e, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_left (b.trans (le_of_eq (mul_comm _ _))) (abs_nonneg z)

/-! ### The arguments -/

/-- `x²/2-1`. -/
theorem rest_arg {a : BitVec 32} (fa : finite a) (lo : 1/2^40 ≤ real a) (hi : real a ≤ 2) :
    Fit (1+1/2^17) (restArg a) ∧ |dv (restArg a) - (real a^2/2 - 1)| ≤ 5.06/2^48 := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have sq : real a*real a ≤ 4 := by nlinarith
  have sq0 : 0 < real a*real a := by positivity
  have fm := (mul_real fa fa (by rw [abs_of_pos sq0]; exact sq.trans (by norm_num))).1
  obtain ⟨o, e⟩ := Asin.prod_ok fa fa fm (le_trans (by norm_num) lo) (le_trans (by norm_num) lo)
  unfold restArg
  generalize asif_df_2prod a a = t at *
  generalize real a = x at *
  have k := (Rsqrt1p.ok_parts o).1
  rw [e, abs_of_pos sq0] at k
  have r2 : real (fneg 0x40000000#32) = -2 := by
    have := real_of_val (w := fneg 0x40000000#32) (z := -2) (by decide +kernel); rw [this]; norm_num
  have r1 : real 0x3f000000#32 = 1/2 := by
    have v : val 0x3f000000#32 = 2^148 := by decide +kernel
    unfold real; rw [v]; norm_num
  obtain ⟨F, e1⟩ := addf_fit (q := fneg 0x40000000#32) (A := 4*(1+1/2^23)) (C := 2) (E := 6.001) o
    (k.trans (by norm_num at *; linarith)) (by unfold finite; decide +kernel)
    (by rw [e, r2, abs_le]; constructor <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [r2]; norm_num)
  rw [e, r2] at e1
  generalize asif_df_add_f t (fneg 0x40000000#32) = w at *
  obtain ⟨G, e2⟩ := mulf_fit (q := 0x3f000000#32) (Q := 1/2) F (by unfold finite; decide +kernel) (by rw [r1]; norm_num)
    (by norm_num) (by norm_num)
  rw [r1] at e2
  refine ⟨fit_mono G (by norm_num), ?_⟩
  obtain ⟨a1, a2⟩ := abs_le.mp e1
  obtain ⟨b1, b2⟩ := abs_le.mp e2
  rw [pow_two, abs_le]; constructor <;> norm_num at * <;> linarith

end AsIfReal.BesselK
