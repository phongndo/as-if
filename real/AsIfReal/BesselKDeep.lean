import AsIfReal.BesselKValue

/-!
`K_0` below `2^-26`, where the C code computes `-γ - log (x/2)`, and all inputs below `2^-50` from
`K_0 (x/2^k) ≈ K_0 x + k*log 2`.
-/

namespace AsIfReal.BesselK
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK Softsign AsIfReal.Erf
open AsIf.Sweep (forceNat_eq)
open AsIfReal.BesselI (fit_ok fit_mono fit_dv sum_nearest)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The value for tiny arguments -/

theorem ci_zero : ci 0 = 1 := by unfold ci; simp
theorem cr0_zero : cr0 0 = cK := by unfold cr0 har; simp

/-- `K_0 x = -γ - log (x/2)` up to `O(x² log x)`. -/
theorem K0_log {x Λ : ℝ} (x0 : 0 < x) (hΛ : Λ = -log (x/2)) (Λ0 : 0 ≤ Λ) (x1 : x ≤ 1) :
    |besselK 0 x - (cK + Λ)| ≤ x^2/4*(4.75+3*Λ) := by
  have z0 : 0 ≤ x^2/4 := by positivity
  have z1 : |x^2/4| ≤ 1 := by rw [abs_of_nonneg z0]; nlinarith
  have a := ser_first cr0_small z1
  have b := ser_first ci_small z1
  rw [ci_zero, show ser ci (x^2/4) = besselI 0 x from A_eq x, abs_of_nonneg z0] at b
  rw [cr0_zero, abs_of_nonneg z0] at a
  have c := mul_le_abs (le_of_eq (abs_of_nonneg Λ0)) b
  have t := abs_add_le (ser cr0 (x^2/4) - cK) (Λ*(besselI 0 x - 1))
  have e : besselK 0 x - (cK + Λ) = ser cr0 (x^2/4) - cK + Λ*(besselI 0 x - 1) := by rw [K0_series x0, hΛ]; ring
  rw [e]
  have k := mul_le_mul_of_nonneg_left (show 3*(|cK| + 1) ≤ 4.75 by linarith [cK_small]) z0
  calc _ ≤ x^2/4*4.75 + Λ*(x^2/4*(3*1)) := by linarith
    _ = _ := by ring

/-- The pair for `-γ`. -/
def gammaP : DF := DF.mk 0xbf13c468#32 0x31e4127a#32

theorem gammaP_near : Fit 0.57722 gammaP ∧ |dv gammaP - cK| ≤ 0.04/2^48 := by
  have w : wordsOk gammaP = true := by decide +kernel
  have s : size gammaP ≤ 57722/100000 := by decide +kernel
  have s : ((size gammaP : ℚ) : ℝ) ≤ ((57722/100000 : ℚ) : ℝ) := Rat.cast_le.mpr s
  rw [size_real] at s
  refine ⟨fit_mono (BesselI.fit_words w) (s.trans (by norm_num)), ?_⟩
  have e : |coef gammaP - eulerQ| ≤ 3/100/2^48 := by decide +kernel
  have e : ((|coef gammaP - eulerQ| : ℚ) : ℝ) ≤ ((3/100/2^48 : ℚ) : ℝ) := Rat.cast_le.mpr e
  rw [Rat.cast_abs, Rat.cast_sub, coef_real] at e
  have l := cK_near
  push_cast at e
  generalize ((eulerQ : ℚ) : ℝ) = g at *
  obtain ⟨e1, e2⟩ := abs_le.mp e
  obtain ⟨l1, l2⟩ := abs_le.mp l
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem word_high {a : BitVec 32} {c v : ℕ} (small : a.toNat < 2^31) (h : a.toNat < c) (hv : value AsIf.EFT.Lane.F.n c = v) :
    real a < v/2^149 := by
  have s := value_strict h
  rw [hv] at s
  rw [Atan.real_of_code small]
  exact div_lt_div_of_pos_right (by exact_mod_cast s) (by positivity)

theorem marks_low : value AsIf.EFT.Lane.F.n 0x32800000 = 2^123 ∧ value AsIf.EFT.Lane.F.n 0x28000000 = 2^102 ∧
    value AsIf.EFT.Lane.F.n 0x26800000 = 2^99 := by decide +kernel

/-- **The value below `2^-26`.** -/
theorem tiny0_value {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x32800000) :
    real a ≤ 1/2^26 ∧ 18 ≤ besselK 0 (real a) ∧ besselK 0 (real a) ≤ 105 ∧ Fit (1.0012*besselK 0 (real a)) (tiny0 a) ∧
      |dv (tiny0 a) - besselK 0 (real a)| ≤ 14.2/2^48*besselK 0 (real a) := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) (word_low a0 (by omega))
  have x1 : real a ≤ 1/2^26 := by
    refine (word_high (by omega) a1 marks_low.1).le.trans ?_
    norm_num
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = -log (real a/2) := ⟨_, rfl⟩
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have Λ1 : 18.7 ≤ Λ := by
    have h := log_le_log (by positivity) (show real a/2 ≤ 1/2^27 by norm_num at *; linarith)
    rw [one_div, log_inv, log_pow] at h
    push_cast at h
    norm_num at *; linarith
  have Λ2 : Λ ≤ 104 := by
    have := log_small a0 (by omega)
    rw [log_div x0.ne' two_ne_zero] at hΛ
    norm_num at *; linarith
  have K := K0_log x0 hΛ (by linarith) (x1.trans (by norm_num))
  have sq : real a^2/4 ≤ 1/2^54 := by
    calc real a^2/4 ≤ (1/2^26)^2/4 := by gcongr
      _ = _ := by norm_num
  have K := K.trans (mul_le_mul_of_nonneg_right sq (by linarith))
  obtain ⟨F, e⟩ := ln_near a0 (by omega) (.inl ⟨rfl, x1.trans (by norm_num)⟩) hΛ
  obtain ⟨v1, v2, -⟩ := ln_values
  rw [v1] at F
  rw [v2] at e
  push_cast at F e
  obtain ⟨G, g⟩ := gammaP_near
  have F := fit_neg F
  have s := (add_fit G F (by norm_num; linarith) (by norm_num; linarith)).2
  have z := add_size G F (by norm_num; linarith) (by norm_num; linarith)
  rw [dv_neg] at s z
  have c := abs_le.mp cK_small
  change real a ≤ 1/2^26 ∧ _ ∧ _ ∧ Fit _ (asif_df_add gammaP (neg (lnHalf a))) ∧ |dv (asif_df_add gammaP (neg (lnHalf a))) - _| ≤ _
  generalize asif_df_add gammaP (neg (lnHalf a)) = r at *
  generalize besselK 0 (real a) = k at *
  have K' := abs_le.mp K
  have k1 : Λ - 0.5801 ≤ k := by norm_num at *; linarith
  have k2 : k ≤ Λ + 0.5801 := by norm_num at *; linarith
  have k3 : Λ - 0.578 ≤ k := by
    have q : ((eulerQ : ℚ) : ℝ) ≥ -0.5773 := by
      have : -5773/10000 ≤ eulerQ := by decide +kernel
      have : ((-5773/10000 : ℚ) : ℝ) ≤ ((eulerQ : ℚ) : ℝ) := Rat.cast_le.mpr this
      push_cast at this; norm_num at *; linarith
    have := (abs_le.mp cK_near).1
    norm_num at *; linarith
  have all : |dv gammaP + -dv (lnHalf a) - k| ≤ (10.37*Λ+3.1)/2^48 := by
    have t1 := abs_sub (dv gammaP - cK) (dv (lnHalf a) + Λ)
    have t2 := abs_sub (dv gammaP - cK - (dv (lnHalf a) + Λ)) (k - (cK + Λ))
    rw [show dv gammaP - cK - (dv (lnHalf a) + Λ) - (k - (cK + Λ)) = dv gammaP + -dv (lnHalf a) - k by ring] at t2
    norm_num [-abs_nonneg] at *; linarith
  refine ⟨x1, by linarith, by linarith, fit_mono z ?_, ?_⟩
  · have n := abs_near all
    rw [abs_of_pos (by linarith : 0 < k)] at n
    norm_num [-abs_nonneg] at *; linarith
  · have t := abs_add_le (dv r - (dv gammaP + -dv (lnHalf a))) (dv gammaP + -dv (lnHalf a) - k)
    rw [show dv r - (dv gammaP + -dv (lnHalf a)) + (dv gammaP + -dv (lnHalf a) - k) = dv r - k by ring] at t
    norm_num [-abs_nonneg] at *; linarith

theorem tiny_plain {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x32800000) :
    ∃ V, Nearest V (fadd (tiny0 a).hi (tiny0 a).lo) ∧ |V - besselK 0 (real a)| ≤ 14.2/2^48*besselK 0 (real a) := by
  obtain ⟨-, k1, -, F, e⟩ := tiny0_value a0 a1
  refine ⟨dv (tiny0 a), sum_nearest F.hi F.lo ?_, e⟩
  have := (abs_le.mp e).1
  norm_num at *; linarith

theorem exp_small {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : 1 + x ≤ exp x ∧ exp x ≤ 1 + x + x^2 := by
  refine ⟨by linarith [add_one_le_exp x], ?_⟩
  have := (abs_le.mp (abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg x0]))).2
  linarith

/-- `e^x*K_0 x` below `2^-47`, where the code leaves out the factor, and up to `2^-26`, where it is `1+x`. -/
theorem tiny_scaled {a : BitVec 32} (a0 : 0 < a.toNat) :
    (a.toNat < 0x28000000 → ∃ V, Nearest V (fadd (tiny0 a).hi (tiny0 a).lo) ∧
      |V - exp (real a)*besselK 0 (real a)| ≤ 17.5/2^48*(exp (real a)*besselK 0 (real a))) ∧
    (a.toNat < 0x32800000 → ∃ V, Nearest V (fadd (asif_df_add (tiny0 a) (asif_df_mul_f (tiny0 a) a)).hi
        (asif_df_add (tiny0 a) (asif_df_mul_f (tiny0 a) a)).lo) ∧
      |V - exp (real a)*besselK 0 (real a)| ≤ 17.5/2^48*(exp (real a)*besselK 0 (real a))) := by
  constructor <;> intro a1
  · obtain ⟨V, N, e⟩ := tiny_plain a0 (by omega)
    obtain ⟨-, k1, -, -, -⟩ := tiny0_value a0 (by omega)
    have x0 : 0 < real a := lt_of_lt_of_le (by positivity) (word_low a0 (by omega))
    have x1 : real a ≤ 1/2^47 := by
      refine (word_high (by omega) a1 marks_low.2.1).le.trans ?_
      norm_num
    refine ⟨V, N, ?_⟩
    obtain ⟨E1, E2⟩ := exp_small x0.le (x1.trans (by norm_num))
    have E3 : exp (real a) - 1 ≤ 2.001/2^48 := by
      have : real a^2 ≤ (1/2^47)^2 := by gcongr
      norm_num at *; linarith
    generalize besselK 0 (real a) = k at *
    generalize exp (real a) = E at *
    have p := mul_le_mul_of_nonneg_right E3 (by linarith : (0:ℝ) ≤ k)
    have q := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ E) (by linarith : (0:ℝ) ≤ k)
    rw [show (E-1)*k = E*k - k by ring] at p
    generalize E*k = y at *
    obtain ⟨e1, e2⟩ := abs_le.mp e
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  · obtain ⟨x1, k1, k2, F, e⟩ := tiny0_value a0 a1
    have x0 : 0 < real a := lt_of_lt_of_le (by positivity) (word_low a0 (by omega))
    obtain ⟨E1, E2⟩ := exp_small x0.le (x1.trans (by norm_num))
    have fa := code_fin (a := a) (by omega)
    generalize tiny0 a = v at *
    obtain ⟨M, m⟩ := mulf_fit F fa (show |real a| ≤ 1/2^26 by rwa [abs_of_pos x0]) (by norm_num; linarith) (by norm_num; linarith)
    have s := (add_fit F M (by norm_num; linarith) (by norm_num; linarith)).2
    have S := (add_fit F M (by norm_num; linarith) (by norm_num; linarith)).1
    generalize asif_df_mul_f v a = w at *
    generalize asif_df_add v w = r at *
    have sq : real a^2 ≤ 1/2^52 := by
      calc real a^2 ≤ (1/2^26)^2 := by gcongr
        _ = _ := by norm_num
    generalize besselK 0 (real a) = k at *
    generalize real a = x at *
    have k0 : 0 < k := by linarith
    have p : |dv v*x - k*x| ≤ 14.2/2^48*k*(1/2^26) := by
      rw [← sub_mul]; exact mul_le_abs e (by rwa [abs_of_pos x0])
    have E3 : |exp x - 1 - x| ≤ 1/2^52 := by rw [abs_le]; constructor <;> linarith
    have E3 := mul_le_abs E3 (le_of_eq (abs_of_pos k0))
    rw [show (exp x - 1 - x)*k = exp x*k - k - k*x by ring] at E3
    have q := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ exp x) k0.le
    generalize exp x*k = y at *
    generalize dv v*x = vx at *
    generalize k*x = kx at *
    have near : |dv r - y| ≤ 17.5/2^48*y := by
      obtain ⟨e1, e2⟩ := abs_le.mp e
      obtain ⟨m1, m2⟩ := abs_le.mp m
      obtain ⟨s1, s2⟩ := abs_le.mp s
      obtain ⟨p1, p2⟩ := abs_le.mp p
      obtain ⟨q1, q2⟩ := abs_le.mp E3
      rw [abs_le]; constructor <;> norm_num at * <;> linarith
    refine ⟨dv r, sum_nearest S.hi S.lo ?_, near⟩
    have := (abs_le.mp near).1
    norm_num at *; linarith

/-! ### Below `2^-50` -/

theorem tiny_facts : ∀ i < 8, cellS false i = 0 ∧ cellG false i = 20 ∧ cellLo false i = (8+i)*2^20 ∧ cellHi false i = (9+i)*2^20 ∧
    100 ≤ lineU false 0 i := by decide +kernel

theorem tiny_at {i : ℕ} (hi : i < 8) (m : ℕ) : at' false i m = m/2^73 := by
  obtain ⟨s, g, -⟩ := tiny_facts i hi
  unfold at' wid; rw [s, g]; norm_num; ring

/-- `K_0` at `x/2^k`. -/
noncomputable def deep (k i m : ℕ) : ℝ := besselK 0 (at' false i m) + k*log 2

theorem deep_near {k i m : ℕ} (k1 : k < 100) (hi : i < 8) (lo : cellLo false i ≤ m) (up : m ≤ cellHi false i) :
    |besselK 0 (at' false i m/2^k) - deep k i m| ≤ 1/2^90 ∧ 18 ≤ deep k i m := by
  obtain ⟨-, -, c1, c2, -⟩ := tiny_facts i hi
  have m1 : 2^23 ≤ m := by rw [c1] at lo; omega
  have m2 : m ≤ 2^24 := by rw [c2] at up; omega
  have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2
  unfold deep
  rw [tiny_at hi]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = m/2^73 := ⟨_, rfl⟩
  rw [← hy]
  have y1 : 1/2^50 ≤ y := by rw [hy, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have y2 : y ≤ 1/2^49 := by rw [hy, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) y1
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have low : -log (y/2) ≤ 51*log 2 := by
    have h := log_le_log (by positivity) (show 1/2^51 ≤ y/2 by norm_num at *; linarith)
    rw [one_div, log_inv, log_pow] at h
    push_cast at h; linarith
  have high : 50*log 2 ≤ -log (y/2) := by
    have h := log_le_log (by positivity) (show y/2 ≤ 1/2^50 by norm_num at *; linarith)
    rw [one_div, log_inv, log_pow] at h
    push_cast at h; linarith
  have k2 : (k:ℝ) ≤ 99 := by exact_mod_cast (by omega : k ≤ 99)
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have pk : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have xy : y/2^k ≤ y := div_le_self y0.le pk
  have e : -log (y/2^k/2) = -log (y/2) + k*log 2 := by
    rw [show y/2^k/2 = y/2/2^k by ring, log_div (by positivity) (by positivity), log_pow]; ring
  have kl : (k:ℝ)*log 2 ≤ 99*log 2 := mul_le_mul_of_nonneg_right k2 (by linarith)
  have kl0 : 0 ≤ (k:ℝ)*log 2 := mul_nonneg k0 (by linarith)
  have A := K0_log (x := y) y0 rfl (by linarith) (y2.trans (by norm_num))
  have B := K0_log (x := y/2^k) (by positivity) rfl (by rw [e]; linarith) (xy.trans (y2.trans (by norm_num)))
  rw [e] at B
  generalize -log (y/2) = Λ at *
  generalize (k:ℝ)*log 2 = κ at *
  have s1 : y^2/4 ≤ 1/2^100 := by
    calc y^2/4 ≤ (1/2^49)^2/4 := by gcongr
      _ = _ := by norm_num
  have s2 : (y/2^k)^2/4 ≤ 1/2^100 := by
    calc (y/2^k)^2/4 ≤ y^2/4 := by gcongr
      _ ≤ _ := s1
  have A : |besselK 0 y - (cK + Λ)| ≤ 1/2^100*(4.75+3*105) :=
    A.trans (mul_le_mul s1 (by linarith) (by linarith) (by positivity))
  have B : |besselK 0 (y/2^k) - (cK + (Λ + κ))| ≤ 1/2^100*(4.75+3*105) :=
    B.trans (mul_le_mul s2 (by linarith) (by linarith) (by positivity))
  have c := abs_le.mp cK_small
  obtain ⟨a1, a2⟩ := abs_le.mp A
  obtain ⟨b1, b2⟩ := abs_le.mp B
  constructor
  · rw [abs_le]; constructor <;> norm_num at * <;> linarith
  · norm_num at *; linarith

theorem ev_raise (c : ℤ) {l : List ℤ} (h : l ≠ []) (t : ℝ) : ev (Arc.raise c l) t = ev l t + c := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rw [Arc.raise, ev, ev]; push_cast; ring

theorem deep_line {k i m : ℕ} (k1 : k < 100) (hi : i < 8) (lo : cellLo false i ≤ m) (up : m ≤ cellHi false i) :
    |ev (tinyLine k i) (((m:ℤ)-(cellO false i:ℤ) : ℤ) : ℝ)/2^(lineU false 0 i) - deep k i m| ≤ deep k i m/2^72 := by
  have c := cell_line (v := false) (n := 0) (by norm_num) (by rw [Bool.cond_false]; omega) lo up
  obtain ⟨-, -, -, -, u⟩ := tiny_facts i hi
  have ne : cellLine false 0 i ≠ [] := by
    intro h
    have p := (deep_near k1 hi lo up).2
    have q := Y_pos false (n := 0) (by norm_num) (at_pos (v := false) (by rw [Bool.cond_false]; omega) lo)
    rw [h, ev, zero_div, zero_sub, abs_neg, abs_of_pos q] at c
    norm_num at *; linarith
  unfold tinyLine
  rw [ev_raise _ ne]
  rw [Y_plain] at c
  unfold deep
  have pos := K0_pos (at_pos (v := false) (by rw [Bool.cond_false]; omega) lo)
  have e : ((((k*ln2N*2^(lineU false 0 i-100) : ℕ) : ℤ)) : ℝ)/2^(lineU false 0 i) = k*((ln2N:ℝ)/2^100) := by
    push_cast
    rw [show (2:ℝ)^(lineU false 0 i) = 2^(lineU false 0 i-100)*2^100 by rw [← pow_add]; congr 1; omega]
    field_simp
  rw [add_div, e]
  have l := AsIfReal.Log.ln2_near
  rw [show ((AsIfReal.Log.ln2 : ℤ) : ℝ) = (ln2N:ℝ) by unfold AsIfReal.Log.ln2 ln2N; norm_num] at l
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have l := mul_le_abs (le_of_eq (abs_of_nonneg k0)) l
  have l2 := mul_le_mul_of_nonneg_left (show (1:ℝ)/2^99 ≤ log 2/2^72 by
    have := Real.log_two_gt_d9; norm_num at *; linarith) k0
  rw [show (k:ℝ)*(log 2/2^72) = k*log 2/2^72 by ring] at l2
  rw [show (k:ℝ)*(log 2 - (ln2N:ℝ)/2^100) = k*log 2 - k*((ln2N:ℝ)/2^100) by ring] at l
  generalize ev (cellLine false 0 i) _/2^(lineU false 0 i) = s at *
  generalize besselK 0 (at' false i m) = y at *
  generalize (k:ℝ)*log 2 = κ at *
  generalize (k:ℝ)*((ln2N:ℝ)/2^100) = κ' at *
  obtain ⟨c1, c2⟩ := abs_le.mp c
  obtain ⟨d1, d2⟩ := abs_le.mp l
  rw [add_div, abs_le]; constructor <;> linarith

theorem deep_word {k i m : ℕ} (k1 : k < 100) (hi : i < 8) (lo : cellLo false i ≤ m) (up : m < cellHi false i)
    (w : noWord k m = false) : real (BitVec.ofNat 32 (tinyCode k m)) = at' false i m/2^k := by
  obtain ⟨-, -, c1, c2, -⟩ := tiny_facts i hi
  have m1 : 2^23 ≤ m := by rw [c1] at lo; omega
  have m2 : m < 2^24 := by rw [c2] at up; omega
  rw [tiny_at hi]
  unfold tinyCode
  rcases Nat.lt_or_ge 76 k with s | s
  · obtain ⟨j, rfl⟩ : ∃ j, k = 76+j := ⟨k-76, by omega⟩
    rw [show Nat.ble (76+j) 76 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, Bool.cond_false,
      show 76+j-76 = j by omega]
    have P : 0 < 2^j := by positivity
    have d : m%2^j = 0 := by
      rw [noWord, Bool.eq_false_iff, ne_eq, Nat.blt_eq, show 76+j-76 = j by omega] at w; omega
    obtain ⟨n, rfl⟩ := Nat.dvd_of_mod_eq_zero d
    rw [Nat.mul_div_cancel_left _ P]
    have n2 : n < 2^24 := lt_of_le_of_lt (Nat.le_mul_of_pos_left n P) m2
    have t : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Atan.real_of_code (by omega), t, value_low n2, pow_add]
    push_cast; field_simp
  · rw [Nat.ble_eq.mpr s, Bool.cond_true]
    have t : (BitVec.ofNat 32 ((76-k)*2^23+m)).toNat = (76-k)*2^23+m := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [(Atan.real_code (b := 77-k) (m := m) (by omega) (by omega) (by omega) (by omega)).2]
    have p : (2:ℝ)^(77-k)*2^k = 2^77 := by rw [← pow_add]; congr 1; omega
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    calc (m:ℝ)*2^(77-k)*(2^73*2^k) = m*2^73*(2^(77-k)*2^k) := by ring
      _ = _ := by rw [p]; ring

/-- The scale and the cell of a small word. -/
theorem find_deep {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x26800000) : ∃ k i m, 1 ≤ k ∧ k < 100 ∧ i < 8 ∧
    cellLo false i ≤ m ∧ m < cellHi false i ∧ noWord k m = false ∧ BitVec.ofNat 32 (tinyCode k m) = a := by
  have cell {m : ℕ} (h1 : 2^23 ≤ m) (h2 : m < 2^24) : m/2^20-8 < 8 ∧ cellLo false (m/2^20-8) ≤ m ∧ m < cellHi false (m/2^20-8) := by
    have h : m/2^20-8 < 8 := by omega
    obtain ⟨-, -, c1, c2, -⟩ := tiny_facts _ h
    rw [c1, c2]; omega
  have word {n : ℕ} (h : n = a.toNat) : BitVec.ofNat 32 n = a :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt a.isLt])
  rcases Nat.lt_or_ge a.toNat (2^23) with s | s
  · obtain ⟨l, hl⟩ : ∃ l, l = Nat.log2 a.toNat := ⟨_, rfl⟩
    have l1 : 2^l ≤ a.toNat := by rw [hl]; exact Nat.log2_self_le (by omega)
    have l2 : a.toNat < 2^(l+1) := by rw [hl]; exact Nat.lt_log2_self
    have l3 : l < 23 := (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt l1 s)
    obtain ⟨j, hj⟩ : ∃ j, j = 23-l := ⟨_, rfl⟩
    have P : 0 < 2^j := by positivity
    have m1 : 2^23 ≤ a.toNat*2^j := by
      calc 2^23 = 2^l*2^j := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ l1
    have m2 : a.toNat*2^j < 2^24 := by
      calc a.toNat*2^j < 2^(l+1)*2^j := Nat.mul_lt_mul_of_pos_right l2 P
        _ = _ := by rw [← pow_add]; congr 1; omega
    obtain ⟨c0, c1, c2⟩ := cell m1 m2
    refine ⟨76+j, _, a.toNat*2^j, by omega, by omega, c0, c1, c2, ?_, word ?_⟩
    · unfold noWord; rw [show 76+j-76 = j by omega, Nat.mul_mod_left]; rfl
    · unfold tinyCode
      rw [show Nat.ble (76+j) 76 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, Bool.cond_false,
        show 76+j-76 = j by omega, Nat.mul_div_cancel _ P]
  · obtain ⟨c0, c1, c2⟩ := cell (m := 2^23 + a.toNat%2^23) (by omega) (by omega)
    refine ⟨77-a.toNat/2^23, _, _, by omega, by omega, c0, c1, c2, ?_, word ?_⟩
    · unfold noWord; rw [show 77-a.toNat/2^23-76 = 0 by omega, pow_zero, Nat.mod_one]; rfl
    · unfold tinyCode
      rw [Nat.ble_eq.mpr (by omega : 77-a.toNat/2^23 ≤ 76), Bool.cond_true]; omega

/-- `e^x` is close to 1 on the scale of the sweep. -/
theorem deep_factor {v : Bool} {k i m : ℕ} (k0 : 1 ≤ k) (k1 : k < 100) (hi : i < 8) (lo : cellLo false i ≤ m) (up : m ≤ cellHi false i) :
    |Y v 0 (at' false i m/2^k) - deep k i m| ≤ deep k i m*(1/2^(49+k)*(1+1/2^40)) + 1/2^89 := by
  obtain ⟨n, d⟩ := deep_near k1 hi lo up
  obtain ⟨-, -, c1, c2, -⟩ := tiny_facts i hi
  have m2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast (by rw [c2] at up; omega : m ≤ 2^24)
  have x0 : 0 < at' false i m/2^k := div_pos (at_pos (v := false) (by rw [Bool.cond_false]; omega) lo) (by positivity)
  have x1 : at' false i m/2^k ≤ 1/2^(49+k) := by
    rw [tiny_at hi, pow_add, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (m:ℝ)*(2^49*2^k) ≤ 2^24*(2^49*2^k) := by gcongr
      _ = _ := by ring
  have x2 : (1:ℝ)/2^(49+k) ≤ 1/2^50 := by gcongr <;> [norm_num; omega]
  generalize (1:ℝ)/2^(49+k) = δ at *
  generalize deep k i m = g at *
  generalize at' false i m/2^k = x at *
  obtain ⟨n1, n2⟩ := abs_le.mp n
  have δ0 : 0 < δ := lt_of_lt_of_le x0 x1
  have g0 : 0 ≤ g*(δ*(1+1/2^40)) := by positivity
  cases v
  · rw [Y_plain, abs_le]; constructor <;> norm_num at * <;> linarith
  · rw [Y_scaled]
    obtain ⟨E1, E2⟩ := exp_small x0.le (by linarith [show (1:ℝ)/2^50 ≤ 1 by norm_num])
    have sq : x^2 ≤ δ*(1/2^50) := by rw [pow_two]; exact mul_le_mul x1 (x1.trans x2) x0.le δ0.le
    have K := K0_pos x0
    have E3 : exp x - 1 ≤ δ*(1+1/2^45) := by norm_num at *; linarith
    have E4 : exp x - 1 ≤ 1/2^49 := by norm_num at *; linarith
    generalize besselK 0 x = y at *
    generalize exp x = E at *
    have a1 : y ≤ E*y := le_mul_of_one_le_left K.le (by linarith)
    have a2 : E*y - y ≤ (E-1)*g + 1/2^49*(1/2^90) := by
      have : (E-1)*(y-g) ≤ (E-1)*(1/2^90) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have : (E-1)*(1/2^90) ≤ 1/2^49*(1/2^90) := mul_le_mul_of_nonneg_right E4 (by positivity)
      have : E*y - y = (E-1)*g + (E-1)*(y-g) := by ring
      linarith
    have a3 : (E-1)*g ≤ g*(δ*(1+1/2^45)) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left E3 (by linarith)
    have a4 : g*(δ*(1+1/2^45)) ≤ g*(δ*(1+1/2^40)) := by gcongr <;> norm_num
    generalize g*(δ*(1+1/2^45)) = p at *
    generalize g*(δ*(1+1/2^40)) = q at *
    generalize (E-1)*g = r at *
    generalize E*y = z at *
    rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem lineNear_nearest {v : Bool} {k i m : ℕ} {y : BitVec 32} (k0 : 1 ≤ k) (k1 : k < 100) (hi : i < 8) (lo : cellLo false i ≤ m)
    (up : m ≤ cellHi false i) (h : lineNear k (tinyLine k i) (lineU false 0 i) (cellO false i) m y = true) :
    Nearest (Y v 0 (at' false i m/2^k)) y := by
  simp only [lineNear, forceNat_eq, Arc.evalI_eq, forceInt_eq] at h
  refine inside_nearest h ?_
  have l := deep_line k1 hi lo up
  have f := deep_factor (v := v) k0 k1 hi lo up
  have g18 := (deep_near k1 hi lo up).2
  have W1 := (tiny_facts i hi).2.2.2.2
  rw [ev_int] at l
  generalize Poly.eval (tinyLine k i) ((m:ℤ)-(cellO false i:ℤ)) = S at *
  generalize lineU false 0 i = W at *
  have P : (0:ℝ) < 2^W := by positivity
  have PW : (1:ℝ)/2^W ≤ 1/2^100 := by gcongr; norm_num
  have δ2 : (1:ℝ)/2^(49+k) ≤ 1/2^50 := by gcongr <;> [norm_num; omega]
  have δ0 : (0:ℝ) < 1/2^(49+k) := by positivity
  have fl (n : ℕ) : (S:ℝ)/2^n ≤ ((S/2^n : ℤ) : ℝ) + 1 := by
    have := Int.lt_ediv_add_one_mul_self S (show (0:ℤ) < 2^n by positivity)
    have : (S:ℝ) < ((S/2^n : ℤ)+1)*2^n := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; exact this.le
  have r : (S:ℝ)/2^W/2^71 + S/2^W*(1/2^(49+k)) - 1/2^W ≤ ((S/2^71+S/2^(49+k)+1 : ℤ) : ℝ)/2^W := by
    rw [show (S:ℝ)/2^W/2^71 + S/2^W*(1/2^(49+k)) - 1/2^W = (S/2^71 + S/2^(49+k) - 1)/2^W by ring]
    refine div_le_div_of_nonneg_right ?_ P.le
    have a := fl 71
    have b := fl (49+k)
    rw [Int.cast_add, Int.cast_add, Int.cast_one]
    linarith
  refine le_trans ?_ r
  generalize (S:ℝ)/2^W = s at *
  generalize (1:ℝ)/2^(49+k) = δ at *
  generalize deep k i m = g at *
  generalize Y v 0 (at' false i m/2^k) = y at *
  obtain ⟨l1, l2⟩ := abs_le.mp l
  have a1 : (g - g/2^72)*δ ≤ s*δ := mul_le_mul_of_nonneg_right (by linarith) δ0.le
  have a2 : g*δ ≤ g*(1/2^50) := mul_le_mul_of_nonneg_left δ2 (by linarith)
  rw [show (g - g/2^72)*δ = g*δ - g*δ/2^72 by ring] at a1
  rw [show g*(δ*(1+1/2^40)) = g*δ + g*δ/2^40 by ring] at f
  generalize g*δ = p at *
  generalize s*δ = q at *
  obtain ⟨f1, f2⟩ := abs_le.mp f
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- **Every input below `2^-50`.** `P` lists the pieces of the sweeps and `hard` the inputs of the table. -/
theorem deep_nearest (v : Bool) {hard : List (BitVec 32)} {P : ℕ → ℕ → List Piece}
    (C : ∀ k i, 1 ≤ k → k < 100 → i < 8 → tinyClear 18 k i (P k i) = true)
    (R : ∀ k i, 1 ≤ k → k < 100 → i < 8 → tinyRuns k i hard.contains deepF (P k i) = true) {a : BitVec 32}
    (a0 : 0 < a.toNat) (a1 : a.toNat < 0x26800000) (nt : a ∉ hard) :
    Nearest (Y v 0 (real a)) (fadd (tiny0 a).hi (tiny0 a).lo) := by
  obtain ⟨V, N, near⟩ : ∃ V, Nearest V (fadd (tiny0 a).hi (tiny0 a).lo) ∧ |V - Y v 0 (real a)| ≤ (((18:ℕ):ℝ)-1/2)/2^48*Y v 0 (real a) := by
    cases v
    · obtain ⟨V, N, e⟩ := tiny_plain a0 (by omega)
      rw [Y_plain]
      refine ⟨V, N, e.trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)⟩
      linarith [(tiny0_value a0 (by omega)).2.1]
    · obtain ⟨V, N, e⟩ := (tiny_scaled a0).1 (by omega)
      rw [Y_scaled]
      exact ⟨V, N, e.trans (le_of_eq (by norm_num))⟩
  obtain ⟨k, i, m, k0, k1, hi, lo, up, w, rfl⟩ := find_deep a0 a1
  have rw1 := deep_word k1 hi lo up w
  have D := C k i k0 k1 hi
  simp only [tinyClear, tinySlice, tinyLineI_eq, Bool.and_eq_true] at D
  have hc : i < cond false 816 520 := by rw [Bool.cond_false]; omega
  have pk : (0:ℝ) < 2^k := by positivity
  have l2 : 0 ≤ (k:ℝ)*log 2 := mul_nonneg (Nat.cast_nonneg k) (by linarith [Real.log_two_gt_d9])
  rw [rw1] at near ⊢
  obtain ⟨u, hu, ul, uh, h⟩ := sweep_line (g := deep k i) (f := fun j => Y v 0 (at' false i j/2^k)) (t := 0) (by norm_num) (by norm_num)
    D.1 D.2 (fun j h1 h2 => deep_line k1 hi h1 h2) (fun j h => by unfold deep; linarith [K0_pos (at_pos hc h)])
    (fun h1 h2 => by
      have := Y_anti (v := false) (n := 0) (by norm_num) (at_pos hc h1) (at_mono false i h2)
      rw [Y_plain, Y_plain] at this
      unfold deep; linarith)
    (fun h1 h2 => Y_anti (by norm_num) (div_pos (at_pos hc h1) pk) (div_le_div_of_nonneg_right (at_mono false i h2) pk.le))
    (fun j h1 h2 => by
      refine (deep_factor k0 k1 hi h1 h2).trans ?_
      have g18 := (deep_near k1 hi h1 h2).2
      have δ2 : (1:ℝ)/2^(49+k) ≤ 1/2^50 := by gcongr <;> [norm_num; omega]
      have : deep k i j*(1/2^(49+k)*(1+1/2^40)) ≤ deep k i j*(1/2^50*(1+1/2^40)) := by gcongr
      norm_num at *; linarith) (.inl rfl) lo up
  rcases h with skip | h
  · have r := R k i k0 k1 hi
    simp only [tinyRuns, tinyLineI_eq, List.all_eq_true] at r
    have p := r u hu m skip
    rw [forceWord_eq, show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, w,
      show hard.contains (BitVec.ofNat 32 (tinyCode k m)) = false by rw [← Bool.not_eq_true, List.contains_iff_mem]; exact nt,
      Bool.false_or, Bool.false_or, Bool.false_or] at p
    exact lineNear_nearest k0 k1 hi lo up.le (deepF_sound p)
  · simpa using h (V := V) near (by simpa using N)

theorem deep_entry (v : Bool) {k i m : ℕ} {a y : BitVec 32} (k0 : 1 ≤ k) (k1 : k < 100) (hi : i < 8) (h : tinyEntry k i m a y = true) :
    Nearest (Y v 0 (real a)) y := by
  simp only [tinyEntry, tinyLineI_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨lo, up⟩, w⟩, e⟩, l⟩ := h
  have e : BitVec.ofNat 32 (tinyCode k m) = a :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, e, Nat.mod_eq_of_lt a.isLt])
  rw [← e, deep_word k1 hi lo up w]
  exact lineNear_nearest k0 k1 hi lo up.le l

end AsIfReal.BesselK
