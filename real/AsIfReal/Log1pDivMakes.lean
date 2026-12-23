import AsIfReal.Logit
import AsIf.MathCore.Log1pDivMain

/-! `log(1 + x)/x` as a maker, and the fields of an input of `as_if_log1p_div_xf_cr`. -/

namespace AsIfReal.Log1pDiv
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Softplus
open AsIf.Sigmoid1 (Near const scaleP addP ln2N)
open AsIf.Log1pDiv

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The function away from 0. -/
noncomputable def quot (x : ℝ) : ℝ := log (1 + x)/x

theorem quot_pos {x : ℝ} (x1 : -1 < x) (x0 : x ≠ 0) : 0 < quot x := by
  unfold quot
  rcases lt_or_gt_of_ne x0 with h | h
  · exact div_pos_of_neg_of_neg (log_neg (by linarith) (by linarith)) h
  · exact div_pos (log_pos (by linarith)) h

/-- From an error of `x*A` to one of `A`. -/
theorem quot_near {x A B : ℝ} (x0 : x ≠ 0) (h : |x*A - log (1 + x)| ≤ B*|x|) : |A - quot x| ≤ B := by
  rw [show A - quot x = (x*A - log (1 + x))/x by unfold quot; field_simp, abs_div, div_le_iff₀ (abs_pos.mpr x0)]
  exact h

/-! ### The makers -/

theorem small_makes (neg : Bool) (c n l : ℕ) :
    Makes (smallAt neg c n l) (fun X => 0 < X ∧ X < 1) (fun X => quot (((cond neg (-1) 1 : ℤ) : ℝ)*X)) := by
  intro R z f hR h y hy _
  unfold smallAt at h
  rw [forceInt_eq] at h
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = cond neg (-1) 1 := ⟨_, rfl⟩
  have s2 : (s:ℝ) = 1 ∨ (s:ℝ) = -1 := by cases neg <;> simp [hs]
  rw [← hs] at h ⊢
  rw [hold_eq] at h
  have t : Is y ⟨[((2^100 : ℕ) : ℤ) + s*(z*((2^20 : ℕ) : ℤ)), s*((2^100 : ℕ) : ℤ)], 0⟩ (1 + s*(z/2^80 + y)) := by
    unfold Is
    simp only [Sigmoid1.line]
    have e : (1 + (s:ℝ)*(z/2^80 + y))*2^100 - ((((2^100 : ℕ) : ℤ) + s*(z*((2^20 : ℕ) : ℤ)) : ℤ) + y*((s*((2^100 : ℕ) : ℤ) : ℤ) + y*0)) = 0 := by
      push_cast; ring
    rw [e]; simp
  obtain ⟨-, L, hL, h⟩ := log_is hy hR t h
  rw [hold_eq] at h
  have hu : Is y ⟨scaleP s L.p, L.e⟩ (s*log (1 + s*(z/2^80 + y))) := by
    unfold Is at hL ⊢
    dsimp only
    rw [line_scale, mul_assoc, ← mul_sub, abs_mul, show |(s:ℝ)| = 1 by rcases s2 with e | e <;> rw [e] <;> norm_num, one_mul]
    exact hL
  obtain ⟨X0, q, hq, h⟩ := div_is hy hu (argument_is z y) h
  refine ⟨q, 0, ?_, h⟩
  rw [zpow_zero, div_one]
  convert hq using 1
  unfold quot
  rcases s2 with e | e <;> rw [e] <;> field_simp

theorem wide_makes (e c n l : ℕ) : Makes (wideAt e c n l) (fun S => 0 < S) (fun S => quot (2^e*S)) := by
  intro R z f hR h y hy _
  unfold wideAt at h
  rw [hold_eq] at h
  have E : (0:ℝ) < 2^e := by positivity
  have t : Is y ⟨[((2^98/2^e : ℕ) : ℤ) + z*((2^18 : ℕ) : ℤ), ((2^98 : ℕ) : ℤ)], 1⟩ ((z/2^80 + y + 1/2^e)/4) := by
    unfold Is
    simp only [Sigmoid1.line]
    have f1 := floor_div (a := 2^98) (b := 2^e) (by positivity)
    have f2 : ((2^98/2^e : ℕ) : ℝ) ≤ ((2^98 : ℕ) : ℝ)/((2^e : ℕ) : ℝ) := Nat.cast_div_le
    generalize 2^98/2^e = q at f1 f2 ⊢
    have d : ((z:ℝ)/2^80 + y + 1/2^e)/4*2^100 - ((((q : ℕ) : ℤ) + z*((2^18 : ℕ) : ℤ) : ℤ) + y*((((2^98 : ℕ) : ℤ) : ℝ) + y*0)) =
        ((2^98 : ℕ) : ℝ)/((2^e : ℕ) : ℝ) - (q : ℝ) := by
      push_cast; ring
    rw [d, abs_of_nonneg (by linarith), Nat.cast_one]
    linarith
  obtain ⟨v0, L, hL, h⟩ := log_is hy hR t h
  rw [hold_eq] at h
  have hu : Is y ⟨addP L.p [((e+2 : ℕ) : ℤ)*ln2N], L.e + 2*(e+2)⟩ (log ((z/2^80 + y + 1/2^e)/4) + (e+2)*log 2) := by
    unfold Is at hL ⊢
    dsimp only
    rw [line_add]
    simp only [Sigmoid1.line, mul_zero, add_zero]
    have a := ln2N_near
    have b : |((e:ℝ)+2)*(log 2*2^100 - ln2N)| ≤ ((e:ℝ)+2)*2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have s := abs_add_le (log ((z/2^80 + y + 1/2^e)/4)*2^100 - line L.p y) (((e:ℝ)+2)*(log 2*2^100 - ln2N))
    have d : (log (((z:ℝ)/2^80 + y + 1/2^e)/4) + (e+2)*log 2)*2^100 - (line L.p y + ((((e+2 : ℕ) : ℤ)*(ln2N : ℤ) : ℤ) : ℝ)) =
        log ((z/2^80 + y + 1/2^e)/4)*2^100 - line L.p y + ((e:ℝ)+2)*(log 2*2^100 - ln2N) := by push_cast; ring
    rw [d]
    push_cast
    exact s.trans ((add_le_add hL b).trans (le_of_eq (by ring)))
  obtain ⟨S0, q, hq, h⟩ := div_is hy hu (argument_is z y) h
  refine ⟨q, _, ?_, h⟩
  convert hq using 1
  have v : log (1 + 2^e*((z:ℝ)/2^80 + y)) = log ((z/2^80 + y + 1/2^e)/4) + (e+2)*log 2 := by
    have : 1 + 2^e*((z:ℝ)/2^80 + y) = (z/2^80 + y + 1/2^e)/4*2^(e+2) := by rw [pow_add]; field_simp; ring
    rw [this, log_mul v0.ne' (by positivity), log_pow]; push_cast; ring
  beta_reduce
  unfold quot
  rw [v, zpow_neg, zpow_natCast]
  field_simp

/-- The input that belongs to the argument `X` of the maker. -/
noncomputable def place (E : ℕ) (neg : Bool) (X : ℝ) : ℝ := if 127 ≤ E then 2^(E-127)*X else ((cond neg (-1) 1 : ℤ) : ℝ)*X

theorem make_makes (E : ℕ) (neg : Bool) (c n l : ℕ) :
    Makes (makeAt E neg c n l) (fun X => 0 < X ∧ (E < 127 → X < 1)) (fun X => quot (place E neg X)) := by
  intro R z f hR h y hy d
  unfold makeAt at h
  by_cases c : 127 ≤ E
  · rw [Nat.ble_eq.mpr c, cond_t] at h
    have := wide_makes _ _ _ _ R z f hR h y hy d.1
    simpa only [place, ite_eq_left c] using this
  · rw [show Nat.ble 127 E = false by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact c, cond_f] at h
    have := small_makes _ _ _ _ R z f hR h y hy ⟨d.1, d.2 (by omega)⟩
    simpa only [place, ite_eq_right c] using this

/-! ### The fields of an input -/

/-- `x` has the sign bit `neg`, the exponent field `E` and the significand `m`. It is above -1. -/
structure Field (x : W) (E : ℕ) (neg : Bool) (m : ℕ) : Prop where
  code : x.toNat = cond neg (2^31) 0 + (E-1)*2^23 + m
  e1 : 102 ≤ E
  e2 : E ≤ 254
  m1 : 2^23 ≤ m
  m2 : m < 2^24
  side : neg = true → E ≤ 126

variable {x : W} {E m : ℕ} {neg : Bool}

theorem field_of (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) (side : x.toNat < 0xbf800000) :
    Field x (x.toNat % 2^31/2^23) (Nat.ble (2^31) x.toNat) (2^23 + x.toNat % 2^23) := by
  have lt := x.isLt
  have b : (cond (Nat.ble (2^31) x.toNat) (2^31) 0 : ℕ) = x.toNat/2^31*2^31 := by
    cases h : Nat.ble (2^31) x.toNat
    · rw [Bool.eq_false_iff, Ne, Nat.ble_eq] at h; rw [cond_f]; omega
    · rw [Nat.ble_eq] at h; rw [cond_t]; omega
  refine ⟨by rw [b]; omega, by omega, by omega, by omega, by omega, fun h => ?_⟩
  rw [Nat.ble_eq] at h; omega

theorem Field.lt (f : Field x E neg m) : x.toNat % 2^31 = (E-1)*2^23 + m := by
  have h := f.code; have := f.e1; have := f.e2; have := f.m1; have := f.m2
  cases neg
  · rw [cond_f] at h; omega
  · rw [cond_t] at h; omega

theorem Field.word (f : Field x E neg m) : x = wordOf E neg m := by
  apply BitVec.eq_of_toNat_eq
  have lt := x.isLt
  unfold wordOf
  rw [f.code] at lt ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

theorem Field.fin (f : Field x E neg m) : finite x := by
  have := f.lt; have := f.e1; have := f.e2; have := f.m1; have := f.m2
  unfold finite; rw [F_sign, F_inf]; omega

theorem Field.val (f : Field x E neg m) : val x = (cond neg (-1) 1 : ℤ)*((m:ℤ)*2^(E-1)) := by
  have h := f.lt; have := f.e1; have := f.e2; have := f.m1; have := f.m2; have c := f.code
  obtain ⟨a, b1, b2⟩ := val_code x
  rw [value_fields (by omega), show x.toNat % 2^31/2^23 - 1 = E - 1 by omega, show 2^23 + x.toNat % 2^31 % 2^23 = m by omega] at a
  have a' : ((m*2^(E-1) : ℕ) : ℤ) = (m:ℤ)*2^(E-1) := by push_cast; rfl
  rw [← a']
  generalize m*2^(E-1) = v at *
  cases neg
  · rw [cond_f] at c ⊢; have := b1 (by omega); omega
  · rw [cond_t] at c ⊢; have := b2 (by omega); omega

theorem Field.mag (f : Field x E neg m) : |real x| = (m:ℝ)*2^(E-1)/2^149 := by
  unfold real
  rw [f.val, abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]
  congr 1
  rw [Int.cast_mul, abs_mul]
  have : |((cond neg (-1) 1 : ℤ) : ℝ)| = 1 := by cases neg <;> simp
  rw [this, one_mul]
  push_cast
  exact abs_of_nonneg (by positivity)

theorem Field.arg (f : Field x E neg m) : real x = place E neg ((m:ℝ)/2^(unitOf E)) := by
  have := f.e1
  unfold place unitOf real
  rw [f.val]
  by_cases c : 127 ≤ E
  · have n : neg = false := by by_contra n; have := f.side (by simpa using n); omega
    rw [ite_eq_left c, Nat.ble_eq.mpr c, cond_t, n, cond_f]
    push_cast
    rw [show (2:ℝ)^149 = 2^126*2^23 by rw [← pow_add], show (2:ℝ)^(E-1) = 2^(E-127)*2^126 by rw [← pow_add]; congr 1; omega]
    field_simp
  · rw [ite_eq_right c, show Nat.ble 127 E = false by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact c, cond_f]
    push_cast
    rw [show (2:ℝ)^149 = 2^(E-1)*2^(150-E) by rw [← pow_add]; congr 1; omega]
    field_simp

/-- The size of the argument of the maker. -/
theorem Field.dom (f : Field x E neg m) : 0 < (m:ℝ)/2^(unitOf E) ∧ (E < 127 → (m:ℝ)/2^(unitOf E) < 1) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := f.m1; omega)
  refine ⟨by positivity, fun h => ?_⟩
  unfold unitOf
  rw [show Nat.ble 127 E = false by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega, cond_f, div_lt_one (by positivity)]
  have : (m:ℝ) < 2^24 := by exact_mod_cast f.m2
  exact this.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

theorem Field.pos (f : Field x E neg m) : 0 < quot (real x) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := f.m1; omega)
  have M := f.mag
  have x0 : 0 < |real x| := by rw [M]; positivity
  refine quot_pos ?_ (abs_pos.mp x0)
  by_cases c : 127 ≤ E
  · have n : neg = false := by by_contra n; have := f.side (by simpa using n); omega
    have := f.arg
    rw [this]; unfold place; rw [ite_eq_left c]
    have : 0 ≤ 2^(E-127)*((m:ℝ)/2^(unitOf E)) := by positivity
    linarith
  · have d := f.dom.2 (by omega)
    rw [f.arg]; unfold place; rw [ite_eq_right c]
    have p := f.dom.1
    cases neg <;> simp <;> linarith

end AsIfReal.Log1pDiv
