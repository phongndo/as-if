import AsIfReal.BesselJBlock
import AsIfReal.BesselJWave

/-!
The sweep of the kernel, in real numbers. `scaled` is the function with the amplitude of the C tables, divided
by the power of two in `1/√x`. Every input of a chunk that passes is far from the midpoints, or `deep` accepts it.
-/

namespace AsIfReal.BesselJ
open AsIf AsIf.Sweep AsIf.Trig AsIf.BesselJ AsIf.Packed Complex
open scoped Real

open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### Sums over the table -/

/-- `Σ κ_j*d_j*2^-80*w_j`, where `κ` alternates. -/
noncomputable def csum (κ κ' : ℂ) (w : ℕ → ℝ) : List ℤ → ℕ → ℂ
  | [], _ => 0
  | d::ds, j => κ*(d/2^80*w j : ℝ) + csum κ' κ w ds (j+1)

noncomputable def asum (w : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | d::ds, j => |(d:ℝ)|/2^80*w j + asum w ds (j+1)

def qsum (w : ℕ → ℚ) : List ℤ → ℕ → ℚ
  | [], _ => 0
  | d::ds, j => |(d:ℚ)|/2^80*w j + qsum w ds (j+1)

theorem csum_split (κ κ' : ℂ) (w : ℕ → ℝ) : ∀ (ds : List ℤ) (j : ℕ), csum κ κ' w ds j = κ*(evens w ds j : ℝ) + κ'*(odds w ds j : ℝ)
  | [], j => by simp [csum, evens, odds]
  | [d], j => by simp [csum, evens, odds]
  | d::d'::ds, j => by
    simp only [csum, evens, odds, csum_split κ κ' w ds (j+2)]; push_cast; ring

theorem csum_add (κ κ' : ℂ) (w w' : ℕ → ℝ) (ds : List ℤ) (j : ℕ) :
    csum κ κ' (fun j => w j + w' j) ds j = csum κ κ' w ds j + csum κ κ' w' ds j := by
  induction ds generalizing κ κ' j with
  | nil => simp [csum]
  | cons d ds ih => simp only [csum, ih]; push_cast; ring

theorem csum_smul (κ κ' : ℂ) (a : ℝ) (w : ℕ → ℝ) (ds : List ℤ) (j : ℕ) :
    csum κ κ' (fun j => a*w j) ds j = a*csum κ κ' w ds j := by
  induction ds generalizing κ κ' j with
  | nil => simp [csum]
  | cons d ds ih => simp only [csum, ih]; push_cast; ring

theorem csum_congr (κ κ' : ℂ) {w w' : ℕ → ℝ} (h : ∀ j, w j = w' j) (ds : List ℤ) (j : ℕ) : csum κ κ' w ds j = csum κ κ' w' ds j := by
  rw [show w = w' from funext h]

theorem csum_norm {κ κ' : ℂ} {r : ℝ} (hκ : ‖κ‖ = r) (hκ' : ‖κ'‖ = r) {w W : ℕ → ℝ} (h : ∀ j, |w j| ≤ W j) (ds : List ℤ) (j : ℕ) :
    ‖csum κ κ' w ds j‖ ≤ r*asum W ds j := by
  induction ds generalizing κ κ' j with
  | nil => simp [csum, asum]
  | cons d ds ih =>
    simp only [csum, asum]
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (ih hκ' hκ (j+1))
    rw [norm_mul, hκ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity)]
    have := h j
    have r0 : 0 ≤ r := by rw [← hκ]; exact norm_nonneg _
    gcongr

theorem asum_cast (w : ℕ → ℚ) (ds : List ℤ) (j : ℕ) : ((qsum w ds j : ℚ) : ℝ) = asum (fun j => (w j : ℝ)) ds j := by
  induction ds generalizing j with
  | nil => simp [qsum, asum]
  | cons d ds ih => simp only [qsum, asum, ← ih]; push_cast; ring

/-- `|binom(-j-1/2, 5)|`. -/
def bin5 (j : ℕ) : ℚ := (2*j+1)*(2*j+3)*(2*j+5)*(2*j+7)*(2*j+9)/3840

theorem bin5_eq (j : ℕ) : |bin ((j:ℝ)+1/2) 5| = (bin5 j : ℝ) := by
  have : bin ((j:ℝ)+1/2) 5 = -(bin5 j : ℝ) := by simp only [bin, bin5]; push_cast; ring
  rw [this, abs_neg, abs_of_nonneg]
  unfold bin5; positivity

/-- What the sweep needs from the table: the sizes of the sums of the Taylor coefficients, and of the remainder. -/
structure Sums (ds : List ℤ) : Prop where
  ok : TableOk ds
  size : ∀ k < 5, qsum (fun j => (five j).get k) ds 0 ≤ 2^(2*k+1)
  first : qsum (fun _ => 1) ds 0 ≤ 21/20
  rest : qsum (fun j => bin5 j*(1+1/2^8)^(j+6)) ds 0 ≤ 11/25

/-! ### The function of the sweep -/

noncomputable def kapP (first : Bool) : ℂ := cond first (1-I) (-1-I)
noncomputable def kapQ (first : Bool) : ℂ := cond first (1+I) (1-I)

theorem kap_norm (first : Bool) : ‖kapP first‖ = √2 ∧ ‖kapQ first‖ = √2 := by
  have n (a b : ℝ) (h : a^2+b^2 = 2) : ‖(a:ℂ)+b*I‖ = √2 := by rw [Complex.norm_add_mul_I, h]
  have h1 := n 1 (-1) (by norm_num)
  have h2 := n (-1) (-1) (by norm_num)
  have h3 := n 1 1 (by norm_num)
  push_cast at h1 h2 h3
  rw [show (1:ℂ)+-1*I = 1-I by ring] at h1
  rw [show (-1:ℂ)+-1*I = -1-I by ring] at h2
  rw [one_mul] at h3
  cases first
  · exact ⟨h2, h1⟩
  · exact ⟨h1, h3⟩

theorem lin_re (first : Bool) (p q x : ℝ) :
    lin first p q (Real.cos x) (Real.sin x) = ((kapP first*p + kapQ first*q)*rotor x).re := by
  rw [rotor_eq]
  cases first <;> simp [lin, kapP, kapQ, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- `m*2^(e-20)`. -/
noncomputable def arg (e m : ℕ) : ℝ := m*(2^e/2^20)

/-- 1 or 2: `arg e m` is `m*half e/2^23` times a power of 4. -/
def half (e : ℕ) : ℕ := 1 + (e+1)%2

/-- The function with the amplitude `ds`, without the power of two. -/
noncomputable def scaled (first : Bool) (ds : List ℤ) (e m : ℕ) : ℝ :=
  lin first (evens (fun j => (8/arg e m)^j) ds 0) (odds (fun j => (8/arg e m)^j) ds 0) (Real.cos (arg e m)) (Real.sin (arg e m)) /
    √(π*(m*half e/2^23))

theorem scaled_re (first : Bool) (ds : List ℤ) (e m : ℕ) : scaled first ds e m =
    (csum (kapP first) (kapQ first) (fun j => 1/√(π*(m*half e/2^23))*(8/arg e m)^j) ds 0*rotor (arg e m)).re := by
  rw [csum_smul, csum_split, scaled, lin_re, mul_assoc, Complex.re_ofReal_mul]; ring

/-! ### The Taylor polynomial of a block -/

/-- The exact coefficient `k` of a block. -/
noncomputable def coefE (first : Bool) (ds : List ℤ) (e m k : ℕ) : ℂ :=
  ((-1)^k*(1/√(π*(m*half e/2^23))*(2^12/m)^k) : ℝ)*csum (kapP first) (kapQ first) (fun j => (8/arg e m)^j*(five j).get k) ds 0*rotor (arg e m)

theorem half_pos (e : ℕ) : 1 ≤ half e ∧ half e ≤ 2 := by unfold half; omega

theorem root_le {e m : ℕ} (hm : 2^23 ≤ m) : 0 < 1/√(π*(m*half e/2^23)) ∧ √2*(1/√(π*(m*half e/2^23))) ≤ 4/5 := by
  have h1 : (2:ℝ)^23 ≤ m := by exact_mod_cast hm
  have h2 : (1:ℝ) ≤ half e := by exact_mod_cast (half_pos e).1
  have a : 1 ≤ (m*half e/2^23 : ℝ) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have b : 157/50 ≤ π*(m*half e/2^23) := by nlinarith [Real.pi_gt_d2]
  refine ⟨by positivity, ?_⟩
  rw [mul_one_div, ← Real.sqrt_div (by norm_num)]
  rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
  linarith

theorem arg_ge {e m : ℕ} (hm : 2^23 ≤ m) : 8 ≤ arg e m := by
  have h1 : (2:ℝ)^23 ≤ m := by exact_mod_cast hm
  have h2 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  unfold arg
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith

theorem taylor_block (first : Bool) {ds : List ℤ} (hd : Sums ds) {e m i : ℕ} (hm : 2^23+2^14 ≤ m) (hi : i < 2^15) :
    ‖csum (kapP first) (kapQ first) (fun j => 1/√(π*((m-2^14+i : ℕ)*half e/2^23))*(8/arg e (m-2^14+i))^j) ds 0*rotor (arg e (m-2^14+i)) -
      ∑ k ∈ Finset.range 5, coefE first ds e m k*point (2^e/2^20) k i‖ ≤ 4/5*(11/25)/2^45 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have o0 : (0:ℝ) < half e := by exact_mod_cast (half_pos e).1
  generalize hu : ((i:ℝ)-2^14)/m = u
  have mM : ((m-2^14+i : ℕ) : ℝ) = m*(1+u) := by
    rw [← hu, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  have u9 : |u| ≤ 1/2^9 := by
    have h1 : (2:ℝ)^23 ≤ m := by exact_mod_cast (show 2^23 ≤ m by omega)
    have h2 : (i:ℝ) ≤ 2^15 := by exact_mod_cast hi.le
    have h3 : (0:ℝ) ≤ i := Nat.cast_nonneg _
    rw [← hu, abs_div, abs_of_pos m0, div_le_div_iff₀ m0 (by positivity)]
    have : |(i:ℝ)-2^14| ≤ 2^14 := by rw [abs_le]; constructor <;> linarith [show (2:ℝ)^15 = 2^14+2^14 by norm_num]
    nlinarith
  have u1 : 0 < 1+u := by have := (abs_le.mp u9).1; linarith [show (1:ℝ)/2^9 < 1 by norm_num]
  have aM : arg e (m-2^14+i) = arg e m*(1+u) := by unfold arg; rw [mM]; ring
  have a0 : 0 < arg e m := lt_of_lt_of_le (by norm_num) (arg_ge (by omega))
  have S0 := root_le (e := e) (m := m) (by omega)
  -- the factor of the term `j`
  have fac (j : ℕ) : 1/√(π*((m-2^14+i : ℕ)*half e/2^23))*(8/arg e (m-2^14+i))^j =
      1/√(π*(m*half e/2^23))*((8/arg e m)^j*(1+u)^(-((j:ℝ)+1/2))) := by
    rw [aM, mM, show π*(m*(1+u)*half e/2^23) = π*(m*half e/2^23)*(1+u) by ring, Real.sqrt_mul (by positivity),
      Real.rpow_neg u1.le, Real.rpow_add u1, Real.rpow_natCast, ← Real.sqrt_eq_rpow, div_pow, mul_pow, div_pow]
    field_simp
  -- the terms of the polynomial
  have poly (j : ℕ) : tay ((j:ℝ)+1/2) 5 u = ∑ k ∈ Finset.range 5, (-1)^k*(2^12/m)^k*(((i:ℝ)-2^14)/2^14)^k*(five j).get k := by
    unfold tay
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [five_bin j (Finset.mem_range.mp hk), ← hu,
      show ((i:ℝ)-2^14)/m = -1*(2^12/m)*(((i:ℝ)-2^14)/2^14)*(-4) by field_simp; ring]
    rw [mul_pow, mul_pow, mul_pow]; ring
  have split : csum (kapP first) (kapQ first) (fun j => 1/√(π*((m-2^14+i : ℕ)*half e/2^23))*(8/arg e (m-2^14+i))^j) ds 0 =
      (1/√(π*(m*half e/2^23)) : ℝ)*(csum (kapP first) (kapQ first) (fun j => (8/arg e m)^j*((1+u)^(-((j:ℝ)+1/2)) - tay ((j:ℝ)+1/2) 5 u)) ds 0 +
        csum (kapP first) (kapQ first) (fun j => (8/arg e m)^j*tay ((j:ℝ)+1/2) 5 u) ds 0) := by
    rw [← csum_add, ← csum_smul]
    exact csum_congr _ _ (fun j => by rw [fac]; ring) _ _
  have sum : csum (kapP first) (kapQ first) (fun j => (8/arg e m)^j*tay ((j:ℝ)+1/2) 5 u) ds 0 =
      ∑ k ∈ Finset.range 5, (((-1)^k*(2^12/m)^k*(((i:ℝ)-2^14)/2^14)^k : ℝ) : ℂ)*
        csum (kapP first) (kapQ first) (fun j => (8/arg e m)^j*(five j).get k) ds 0 := by
    rw [csum_congr _ _ (w' := fun j => (-1)^0*(2^12/m)^0*(((i:ℝ)-2^14)/2^14)^0*((8/arg e m)^j*(five j).get 0) +
      ((-1)^1*(2^12/m)^1*(((i:ℝ)-2^14)/2^14)^1*((8/arg e m)^j*(five j).get 1) +
      ((-1)^2*(2^12/m)^2*(((i:ℝ)-2^14)/2^14)^2*((8/arg e m)^j*(five j).get 2) +
      ((-1)^3*(2^12/m)^3*(((i:ℝ)-2^14)/2^14)^3*((8/arg e m)^j*(five j).get 3) +
      (-1)^4*(2^12/m)^4*(((i:ℝ)-2^14)/2^14)^4*((8/arg e m)^j*(five j).get 4)))))
      (fun j => by rw [poly]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring)]
    rw [csum_add, csum_add, csum_add, csum_add, csum_smul, csum_smul, csum_smul, csum_smul, csum_smul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have turn : rotor (arg e (m-2^14+i)) = rotor (arg e m)*rotor (((i:ℝ)-2^14)*(2^e/2^20)) := by
    rw [← rotor_add]; congr 1
    unfold arg; rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have eq : csum (kapP first) (kapQ first) (fun j => 1/√(π*((m-2^14+i : ℕ)*half e/2^23))*(8/arg e (m-2^14+i))^j) ds 0*rotor (arg e (m-2^14+i)) -
      ∑ k ∈ Finset.range 5, coefE first ds e m k*point (2^e/2^20) k i =
      (1/√(π*(m*half e/2^23)) : ℝ)*csum (kapP first) (kapQ first) (fun j => (8/arg e m)^j*((1+u)^(-((j:ℝ)+1/2)) - tay ((j:ℝ)+1/2) 5 u)) ds 0*
        rotor (arg e (m-2^14+i)) := by
    rw [split, sum, turn]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coefE, point]
    push_cast; ring
  rw [eq, norm_mul, rotor_norm, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg S0.1.le]
  have cs := csum_norm (kap_norm first).1 (kap_norm first).2
    (w := fun j => (8/arg e m)^j*((1+u)^(-((j:ℝ)+1/2)) - tay ((j:ℝ)+1/2) 5 u))
    (W := fun j => 1/2^45*(bin5 j*(1+1/2^8)^(j+6) : ℝ)) (fun j => by
      have t := tay5 j u9
      rw [bin5_eq] at t
      have v1 : |(8/arg e m)^j| ≤ 1 := by
        rw [abs_pow, abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) ((div_le_one a0).mpr (arg_ge (by omega)))
      rw [abs_mul]
      calc _ ≤ 1*((bin5 j:ℝ)*(1/2^45)*(1+1/2^8)^(j+6)) := mul_le_mul v1 t (abs_nonneg _) (by norm_num)
        _ = _ := by ring) ds 0
  have sc : asum (fun j => 1/2^45*((bin5 j:ℝ)*(1+1/2^8)^(j+6))) ds 0 ≤ 1/2^45*(11/25) := by
    have hr := hd.rest
    have : ((qsum (fun j => bin5 j*(1+1/2^8)^(j+6)) ds 0 : ℚ) : ℝ) ≤ ((11/25 : ℚ) : ℝ) := by exact_mod_cast hr
    rw [asum_cast] at this
    push_cast at this
    have sm : ∀ (ds : List ℤ) (j : ℕ) (w : ℕ → ℝ) (a : ℝ), asum (fun j => a*w j) ds j = a*asum w ds j := by
      intro ds
      induction ds with
      | nil => intro j w a; simp [asum]
      | cons d ds ih => intro j w a; simp only [asum, ih]; ring
    rw [sm]; gcongr
  have r2 : (0:ℝ) ≤ √2 := Real.sqrt_nonneg _
  calc _ ≤ 1/√(π*(m*half e/2^23))*(√2*(1/2^45*(11/25))) := by gcongr; exact cs.trans (by gcongr)
    _ = (√2*(1/√(π*(m*half e/2^23))))*(1/2^45*(11/25)) := by ring
    _ ≤ 4/5*(1/2^45*(11/25)) := by gcongr; exact S0.2
    _ = _ := by ring

end AsIfReal.BesselJ
