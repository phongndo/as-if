import AsIf.Math64.LnSide
import AsIfReal.Math64.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
`asif_m64_ln_side` says on which side of `z` the power `b^y` is, for `b = e` or a positive dyadic
number `b`. A returned answer is right for all arguments, and there is one unless `b^y = z`.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Math64 Real

set_option exponentiation.threshold 600

/-! The series -/

/-- A quotient of natural numbers, rounded down. -/
theorem floor_div (m : ℕ) {d : ℕ} (hd : 0 < d) :
    ((m/d : ℕ) : ℝ) ≤ m/d ∧ (m:ℝ)/d < (m/d : ℕ) + 1 := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨Nat.cast_div_le, ?_⟩
  have := Nat.div_add_mod m d
  have := Nat.mod_lt m hd
  have : m < (m/d + 1)*d := by rw [add_mul, mul_comm (m/d)]; omega
  rw [div_lt_iff₀ p]
  exact_mod_cast this

section Series
variable {F a b : ℕ}

/-- The steps of the loop stay within 3 units of the exact powers. -/
theorem lnPower_error (h3 : 3*a ≤ b) (hb : 0 < b) (j : ℕ) :
    (lnPower F (2^F*a/b*a/b) (2^F*(2*a)/b) j : ℝ) ≤ 2^F * (2*(a/b)) * ((a/b)^2)^j ∧
      2^F * (2*(a/b)) * ((a/b:ℝ)^2)^j ≤ lnPower F (2^F*a/b*a/b) (2^F*(2*a)/b) j + 3 := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have q0 : (0:ℝ) ≤ a/b := by positivity
  have q3 : (a/b:ℝ) ≤ 1/3 := by
    rw [div_le_iff₀ bp]
    have : (3*a : ℝ) ≤ b := by exact_mod_cast h3
    linarith
  have S0 : (0:ℝ) < 2^F := by positivity
  obtain ⟨x1, x2⟩ := floor_div (2^F*a) hb
  obtain ⟨w1, w2⟩ := floor_div (2^F*a/b*a) hb
  obtain ⟨t1, t2⟩ := floor_div (2^F*(2*a)) hb
  generalize 2^F*a/b = x at *
  generalize x*a/b = w at *
  generalize 2^F*(2*a)/b = t at *
  push_cast at x1 x2 w1 w2 t1 t2
  rw [mul_div_assoc] at x1 x2 w1 w2 t1 t2
  rw [mul_div_assoc] at t1 t2
  generalize (a/b : ℝ) = q at *
  have sq : q^2 ≤ 1/9 := by nlinarith
  have w1' : (w:ℝ) ≤ 2^F*q^2 := by nlinarith
  have w2' : 2^F*q^2 ≤ (w:ℝ) + 4/3 := by nlinarith
  induction j with
  | zero => simp only [lnPower, pow_zero, mul_one]; constructor <;> linarith
  | succ j ih =>
    obtain ⟨l, u⟩ := ih
    have pj : (q^2)^j ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have pj0 : 0 ≤ (q^2)^j := by positivity
    obtain ⟨n1, n2⟩ := floor_div (lnPower F w t j * w) (Nat.two_pow_pos F)
    rw [← lnPower] at n1 n2
    push_cast at n1 n2
    set T : ℝ := 2^F * (2*q) * (q^2)^j with hT
    have T1 : T ≤ 2^F * (2/3) := by
      rw [hT, mul_assoc]
      have : 2*q*(q^2)^j ≤ 2/3*1 := mul_le_mul (by linarith) pj pj0 (by norm_num)
      nlinarith
    have T0 : 0 ≤ T := by positivity
    have next : 2^F * (2*q) * (q^2)^(j+1) = T * (2^F*q^2) / 2^F := by
      rw [hT, pow_succ]; field_simp
    have low : (0:ℝ) ≤ lnPower F w t j := by positivity
    have w0 : (0:ℝ) ≤ w := by positivity
    rw [next]
    constructor
    · refine n1.trans ?_
      gcongr
    · have key : T * (2^F*q^2) ≤ lnPower F w t j * w + 2 * 2^F := by
        have a1 : T * (2^F*q^2) ≤ T * (w + 4/3) := by gcongr
        have a2 : T * w ≤ (lnPower F w t j + 3) * w := by gcongr
        have a3 : (w:ℝ) ≤ 2^F/9 := by nlinarith
        nlinarith
      calc T * (2^F*q^2) / 2^F ≤ (lnPower F w t j * w + 2 * 2^F) / 2^F := by gcongr
        _ = lnPower F w t j * w / 2^F + 2 := by field_simp
        _ ≤ _ := by linarith

/-- **The series.** With enough terms, the program's sum is at most `4*J+1` units too small. -/
theorem twoAtanh_error {J K : ℕ} (h3 : 3*a ≤ b) (hb : 0 < b) (hK : K*a^2 ≤ b^2)
    (hJ : 2^F ≤ K^J) :
    (twoAtanh F a b J : ℝ) ≤ 2^F * log ((b+a)/(b-a)) ∧
      2^F * log ((b+a)/(b-a)) ≤ twoAtanh F a b J + (4*J+1) := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have S0 : (0:ℝ) < 2^F := by positivity
  have err := lnPower_error (F := F) h3 hb
  have q0 : (0:ℝ) ≤ a/b := by positivity
  have q3 : (a/b:ℝ) ≤ 1/3 := by
    rw [div_le_iff₀ bp]
    have : (3*a : ℝ) ≤ b := by exact_mod_cast h3
    linarith
  have Kq : (K:ℝ) * (a/b)^2 ≤ 1 := by
    rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)]
    exact_mod_cast hK
  have value : log ((b+a)/(b-a)) = log (1+a/b) - log (1-a/b) := by
    rw [← log_div (by positivity) (by linarith)]
    congr 1
    field_simp
  rw [value, twoAtanh]
  generalize 2^F*a/b*a/b = w at *
  generalize 2^F*(2*a)/b = t at *
  generalize (a/b : ℝ) = q at *
  have sq : q^2 ≤ 1/9 := by nlinarith
  have series := hasSum_log_sub_log_of_abs_lt_one (x := q) (by rw [abs_of_nonneg q0]; linarith)
  set f : ℕ → ℝ := fun k => 2 * (1/(2*k+1)) * q^(2*k+1) with hf
  have f0 (k) : 0 ≤ f k := by positivity
  have exact (k : ℕ) : 2^F * f k = 2^F * (2*q) * (q^2)^k / (2*k+1) := by
    rw [hf]; dsimp only; rw [pow_succ, pow_mul]; ring
  -- The sum.
  have sum (j : ℕ) : (lnSum F w t j : ℝ) ≤ 2^F * ∑ k ∈ Finset.range j, f k ∧
      2^F * ∑ k ∈ Finset.range j, f k ≤ lnSum F w t j + 4*j := by
    induction j with
    | zero => simp [lnSum]
    | succ j ih =>
      obtain ⟨e1, e2⟩ := err j
      obtain ⟨d1, d2⟩ := floor_div (lnPower F w t j) (d := 2*j+1) (by omega)
      have p : (0:ℝ) < 2*j+1 := by positivity
      push_cast at d1 d2
      rw [Finset.sum_range_succ, mul_add, exact, lnSum]
      push_cast
      have u1 : (lnPower F w t j : ℝ)/(2*j+1) ≤ 2^F * (2*q) * (q^2)^j / (2*j+1) := by gcongr
      have u2 : 2^F * (2*q) * (q^2)^j / (2*j+1) ≤ (lnPower F w t j : ℝ)/(2*j+1) + 3 := by
        rw [div_add' _ _ _ p.ne']
        gcongr
        have : (0:ℝ) ≤ j := by positivity
        linarith
      constructor <;> linarith [ih.1, ih.2]
  obtain ⟨s1, s2⟩ := sum J
  -- The rest of the series.
  have tail := (hasSum_nat_add_iff' J).mpr series
  have t0 : 0 ≤ log (1+q) - log (1-q) - ∑ k ∈ Finset.range J, f k := tail.nonneg fun k => f0 _
  have geo := (hasSum_geometric_of_lt_one (r := q^2) (by positivity) (by linarith)).mul_left
    (2*q*(q^2)^J)
  have t1 : log (1+q) - log (1-q) - ∑ k ∈ Finset.range J, f k ≤ 2*q*(q^2)^J*(1-q^2)⁻¹ := by
    refine hasSum_le (fun k => ?_) tail geo
    have : 2*q*(q^2)^J*(q^2)^k = 2*1*q^(2*(k+J)+1) := by ring
    rw [this]
    have : (1:ℝ)/(2*(k+J : ℕ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ (k+J : ℕ) := by positivity
      linarith
    change 2 * (1/(2*((k+J : ℕ) : ℝ)+1)) * q^(2*(k+J)+1) ≤ _
    gcongr
  have small : 2^F * (q^2)^J ≤ 1 := by
    calc (2:ℝ)^F * (q^2)^J ≤ K^J * (q^2)^J := by
          gcongr
          exact_mod_cast hJ
      _ = (K*q^2)^J := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) Kq
  have inv : (1-q^2)⁻¹ ≤ 9/8 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have t2 : 2^F * (2*q*(q^2)^J*(1-q^2)⁻¹) ≤ 1 := by
    calc 2^F * (2*q*(q^2)^J*(1-q^2)⁻¹) = (2^F * (q^2)^J) * (2*q*(1-q^2)⁻¹) := by ring
      _ ≤ 1 * (2*(1/3)*(9/8)) := by
        have : (0:ℝ) ≤ (1-q^2)⁻¹ := inv_nonneg.mpr (by linarith)
        gcongr
      _ ≤ 1 := by norm_num
  have t3 := mul_le_mul_of_nonneg_left t1 S0.le
  have t4 := mul_nonneg S0.le t0
  rw [mul_sub] at t3 t4
  constructor <;> linarith

end Series

/-! The logarithms -/

variable {n : ℕ}

/-- `2^(64*(n-2))`: one, as the program writes it. -/
noncomputable def unit (n : ℕ) : ℝ := 2^(64*(n-2))

theorem unit_pos : 0 < unit n := by unfold unit; positivity

theorem lnRatio_error {c : ℕ} (hn : 7 ≤ n) (lo : 32 ≤ c) (hi : c ≤ 64) :
    (lnRatio n c : ℝ) ≤ unit n * log (c/32) ∧
      unit n * log (c/32) ≤ lnRatio n c + 85*n := by
  have fraction : (((c+32 : ℕ) : ℝ) + ((c-32 : ℕ) : ℝ))/(((c+32 : ℕ) : ℝ) - ((c-32 : ℕ) : ℝ)) =
      c/32 := by
    rw [Nat.cast_sub lo]; push_cast; ring
  have hc : 9 * (c-32)^2 ≤ (c+32)^2 := by
    have := Nat.pow_le_pow_left (show 3*(c-32) ≤ c+32 by omega) 2
    rwa [mul_pow] at this
  by_cases h : n = 7
  · subst h
    obtain ⟨c1, c2⟩ := table_check (c-32) (by omega)
    rw [show c-32+64 = c+32 by omega] at c1 c2
    obtain ⟨e1, e2⟩ := twoAtanh_error (F := 384) (a := c-32) (b := c+32) (J := 126) (K := 9)
      (by omega) (by omega) hc (by norm_num)
    rw [fraction] at e1 e2
    unfold unit lnRatio
    rw [ite_eq_left rfl]
    generalize big (ASIF_M64_LN.getD (c-32) default) = x at *
    generalize twoAtanh 384 (c-32) (c+32) 126 = y at *
    have c1 : (x:ℝ) * 2^64 ≤ y := by exact_mod_cast c1
    have c2 : (y:ℝ) + 505 ≤ (x+1) * 2^64 := by exact_mod_cast c2
    have p : (2:ℝ)^384 = 2^(64*(7-2)) * 2^64 := by norm_num
    rw [p, mul_right_comm] at e1 e2
    clear p hc fraction
    generalize (2:ℝ)^(64*(7-2)) * log ((c:ℝ)/32) = u at *
    norm_num at c1 c2 e1 e2 ⊢
    constructor <;> linarith
  · obtain ⟨e1, e2⟩ := twoAtanh_error (F := 64*(n-2)) (a := c-32) (b := c+32) (J := 21*(n-2))
      (K := 9) (by omega) (by omega) hc (by
        rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _)
    rw [fraction] at e1 e2
    unfold unit lnRatio
    rw [ite_eq_right h]
    refine ⟨e1, e2.trans ?_⟩
    have : 4*(21*(n-2))+1 ≤ 85*n := by omega
    have : ((4*(21*(n-2))+1 : ℕ) : ℝ) ≤ (85*n : ℕ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith

theorem lnMantissa_error {m : ℕ} (hn : 7 ≤ n) (lo : 2^57 ≤ m) (hi : m < 2^58) :
    (lnMantissa n m : ℝ) ≤ unit n * log (m/2^57) ∧
      unit n * log (m/2^57) ≤ lnMantissa n m + 107*n := by
  obtain ⟨r1, r2⟩ := lnRatio_error (c := m/2^52) hn (by omega) (by omega)
  unfold lnMantissa
  generalize hc : m/2^52 = c at *
  obtain ⟨a, ha⟩ : ∃ a, 2^5*m = 2^57*c + a := ⟨2^5*m - 2^57*c, by omega⟩
  have hb : 2^5*m + 2^57*c = 2*(2^57*c) + a := by omega
  have hA : 2^5*m - 2^57*c = a := by omega
  rw [hb, hA]
  obtain ⟨e1, e2⟩ := twoAtanh_error (F := 64*(n-2)) (a := a) (b := 2*(2^57*c) + a)
    (J := 16*(n-2)/3+1) (K := 64^2) (by omega) (by omega) (by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 2) (by
      rw [show 64^2 = 2^12 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega))
  have cp : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have mv : (2:ℝ)^5*m = 2^57*c + a := by exact_mod_cast ha
  have fraction : (((2*(2^57*c) + a : ℕ) : ℝ) + a)/(((2*(2^57*c) + a : ℕ) : ℝ) - a) =
      m/2^57/(c/32) := by
    rw [show ((2*(2^57*c) + a : ℕ) : ℝ) = 2*(2^57*c) + a by push_cast; ring,
      show (2:ℝ)*(2^57*c) + a + a = 2*(2^5*m) by rw [mv]; ring]
    field_simp
    ring
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [fraction, log_div (by positivity) (by positivity)] at e1 e2
  change _ ≤ unit n * _ at e1
  change unit n * _ ≤ _ at e2
  rw [mul_sub] at e1 e2
  have : 4*(16*(n-2)/3+1)+1 ≤ 22*n := by omega
  have : ((4*(16*(n-2)/3+1)+1 : ℕ) : ℝ) ≤ (22*n : ℕ) := by exact_mod_cast this
  push_cast at this e2 ⊢
  constructor <;> linarith

/-! The arguments -/

/-- The number `y = ± Y/2^s`. -/
noncomputable def dyadic (minus : W) (y : W64) (s : W) : ℝ := sgn minus * (y.toNat / 2^s.toNat)

/-- The number `m/2^57 * 2^e`. -/
noncomputable def scaled (m : W64) (e : W) : ℝ := m.toNat / 2^57 * 2^e.toInt

/-- The logarithm of the base, which is the number `e` for `m = 0`. -/
noncomputable def lnBase (m : W64) (e : W) : ℝ := if m = 0#64 then 1 else log (scaled m e)

theorem scaled_pos {m : W64} (h : Mantissa m) (e : W) : 0 < scaled m e := by
  have : (0:ℝ) < m.toNat := by exact_mod_cast (show 0 < m.toNat by have := h.1; omega)
  unfold scaled
  positivity

theorem log_scaled {m : W64} (h : Mantissa m) (e : W) :
    log (scaled m e) = log (m.toNat/2^57) + e.toInt * log 2 := by
  have : (0:ℝ) < m.toNat := by exact_mod_cast (show 0 < m.toNat by have := h.1; omega)
  rw [scaled, log_mul (by positivity) (by positivity), log_zpow]

/-- A product with a coefficient and a shift, rounded down. -/
theorem term_error {x c s : ℕ} {X e : ℝ} (lo : (x:ℝ) ≤ X) (hi : X ≤ x + e) :
    ((x*c/2^s : ℕ) : ℝ) ≤ X * (c/2^s) ∧ X * (c/2^s) ≤ (x*c/2^s : ℕ) + (e*c + 1) := by
  obtain ⟨d1, d2⟩ := floor_div (x*c) (Nat.two_pow_pos s)
  push_cast at d1 d2
  have p : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have e0 : 0 ≤ e := by linarith
  have c0 : (0:ℝ) ≤ c := by positivity
  have small : e * (c/2^s) ≤ e*c := by
    have : (c:ℝ)/2^s ≤ c := div_le_self c0 p
    gcongr
  have k0 : (0:ℝ) ≤ c/2^s := by positivity
  rw [mul_div_assoc] at d1 d2
  constructor
  · exact d1.trans (by gcongr)
  · have := mul_le_mul_of_nonneg_right hi k0
    linarith

/-- The integer of the program is the scaled difference of the logarithms, within `2^102*n`. -/
theorem lnTotal_error {minus : W} {y : W64} {s : W} {mb : W64} {eb : W} {mz : W64} {ez : W}
    (hn : 7 ≤ n) (hz : Mantissa mz) (hb : mb = 0#64 ∨ Mantissa mb) :
    |unit n * (dyadic minus y s * lnBase mb eb - log (scaled mz ez)) -
      lnTotal n minus y s mb eb mz ez| < 2^102 * n := by
  have n7 : (7:ℝ) ≤ n := by exact_mod_cast hn
  have two := lnRatio_error (c := 64) hn (by omega) (by omega)
  rw [show ((64:ℕ):ℝ)/32 = 2 by norm_num] at two
  have z := lnMantissa_error hn hz.1 hz.2
  have abs_le_int (e : W) : (e.toInt.natAbs : ℝ) ≤ 2^31 := by
    have : e.toInt.natAbs ≤ 2^31 := by
      have := e.isLt
      rw [BitVec.toInt_eq_toNat_cond]
      split <;> omega
    exact_mod_cast this
  have Y1 : (y.toNat : ℝ) ≤ 2^64 := by exact_mod_cast y.isLt.le
  have Y0 : (0:ℝ) ≤ y.toNat := by positivity
  -- The term with the exponent of z.
  have hez : |unit n * (ez.toInt * log 2) - ez.toInt * lnRatio n 64| ≤ 2^31 * (85*n) := by
    rw [show unit n * (ez.toInt * log 2) - ez.toInt * lnRatio n 64 =
      ez.toInt * (unit n * log 2 - lnRatio n 64) by ring, abs_mul]
    have : |(ez.toInt:ℝ)| ≤ 2^31 := by
      have := abs_le_int ez; rwa [Nat.cast_natAbs, Int.cast_abs] at this
    have : |unit n * log 2 - lnRatio n 64| ≤ 85*n := by
      rw [abs_of_nonneg (by linarith)]; linarith
    gcongr
  have hsgn : |(sgn minus : ℝ)| = 1 := by unfold sgn; split <;> simp
  rw [log_scaled hz]
  rw [abs_le] at hez
  -- The term with y.
  have near : |unit n * (y.toNat/2^s.toNat * lnBase mb eb) - lnProduct n y s mb eb| ≤
      107*n*2^64 + 1 + (85*n*2^31*2^64 + 1) := by
    unfold lnProduct lnBase
    by_cases h0 : mb = 0#64
    · rw [ite_eq_left h0, ite_eq_left h0]
      have := term_error (x := 2^(64*(n-2))) (c := y.toNat) (s := s.toNat) (X := unit n) (e := 0)
        (by unfold unit; push_cast; rfl) (by unfold unit; push_cast; simp)
      rw [mul_one, Int.cast_natCast, abs_of_nonneg (by linarith)]
      have : (0:ℝ) ≤ 107*n*2^64 + 85*n*2^31*2^64 := by positivity
      linarith
    · have hb := hb.resolve_left h0
      rw [ite_eq_right h0, ite_eq_right h0, log_scaled hb]
      have b := lnMantissa_error hn hb.1 hb.2
      have t1 := term_error (c := y.toNat) (s := s.toNat) b.1 b.2
      have E0 : (0:ℝ) ≤ eb.toInt.natAbs := by positivity
      have t2 := term_error (x := lnRatio n 64 * eb.toInt.natAbs) (c := y.toNat) (s := s.toNat)
        (X := unit n * log 2 * eb.toInt.natAbs) (e := 85*n*2^31)
        (by push_cast; gcongr; exact two.1) (by
          push_cast
          have := mul_le_mul_of_nonneg_right two.2 E0
          have : (85*n:ℝ) * eb.toInt.natAbs ≤ 85*n*2^31 := by gcongr; exact abs_le_int eb
          linarith)
      have sign : (eb.toInt : ℝ) = eb.toInt.sign * eb.toInt.natAbs := by
        have := congrArg (fun z : ℤ => (z:ℝ)) (Int.sign_mul_natAbs eb.toInt)
        push_cast at this
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact this.symm
      have s1 : |(eb.toInt.sign : ℝ)| ≤ 1 := by
        rcases Int.lt_trichotomy eb.toInt 0 with h | h | h
        · simp [Int.sign_eq_neg_one_of_neg h]
        · simp [h]
        · simp [Int.sign_eq_one_of_pos h]
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      generalize ((lnMantissa n mb.toNat * y.toNat / 2^s.toNat : ℕ) : ℝ) = A at *
      generalize ((lnRatio n 64 * eb.toInt.natAbs * y.toNat / 2^s.toNat : ℕ) : ℝ) = B at *
      rw [sign]
      have split : unit n * (y.toNat/2^s.toNat * (log (mb.toNat/2^57) +
          eb.toInt.sign * eb.toInt.natAbs * log 2)) - (A + eb.toInt.sign * B) =
          (unit n * log (mb.toNat/2^57) * (y.toNat/2^s.toNat) - A) + eb.toInt.sign *
          (unit n * log 2 * eb.toInt.natAbs * (y.toNat/2^s.toNat) - B) := by ring
      rw [split]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by linarith)]
        have : (107*n:ℝ) * y.toNat ≤ 107*n*2^64 := by gcongr
        linarith
      · rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) s1).trans ?_
        rw [abs_of_nonneg (by linarith)]
        have : (85*n*2^31:ℝ) * y.toNat ≤ 85*n*2^31*2^64 := by gcongr
        linarith
  rw [dyadic, lnTotal]
  generalize lnProduct n y s mb eb = X at *
  push_cast
  have split : unit n * (sgn minus * (y.toNat/2^s.toNat) * lnBase mb eb -
      (log (mz.toNat/2^57) + ez.toInt * log 2)) -
      (-(lnMantissa n mz.toNat : ℝ) - ez.toInt * lnRatio n 64 + sgn minus * X) =
      sgn minus * (unit n * (y.toNat/2^s.toNat * lnBase mb eb) - X) +
      (-(unit n * log (mz.toNat/2^57) - lnMantissa n mz.toNat) -
        (unit n * (ez.toInt * log 2) - ez.toInt * lnRatio n 64)) := by ring
  rw [split]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, hsgn, one_mul]
  have rest : |-(unit n * log (mz.toNat/2^57) - lnMantissa n mz.toNat) -
      (unit n * (ez.toInt * log 2) - ez.toInt * lnRatio n 64)| ≤ 107*n + 2^31*(85*n) := by
    rw [abs_le]
    constructor <;> linarith [hez.1, hez.2, z.1, z.2]
  norm_num at near rest ⊢
  linarith

/-- The error is below the margin of every size. -/
theorem error_lt_margin (hn : 7 ≤ n) : (2:ℝ)^102 * n ≤ 2^(64*(n/3)) := by
  have : 2^102 * n ≤ 2^(64*(n/3)) := by
    calc 2^102 * n ≤ 2^102 * 2^n := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(102+n) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast this

/-! The result -/

section Result
variable {minus : W} {y : W64} {s : W} {mb : W64} {eb : W} {mz : W64} {ez : W} {fuel : ℕ} {r : W}

set_option maxRecDepth 4000 in
/-- One try, against the real numbers. If it cannot decide, the numbers are close. -/
theorem ln_try_sound (hn : 7 ≤ n) (hz : Mantissa mz) (hb : mb = 0#64 ∨ Mantissa mb) :
    let side := asif_m64_ln_try minus y s mb eb mz ez n
    (side = 0#64 ∧ |dyadic minus y s * lnBase mb eb - log (scaled mz ez)| < (1/2)^n) ∨
      (side = 1#64 ∧ log (scaled mz ez) < dyadic minus y s * lnBase mb eb) ∨
      (side = 2#64 ∧ dyadic minus y s * lnBase mb eb < log (scaled mz ez)) := by
  intro side
  have e := lnTotal_error (minus := minus) (y := y) (s := s) (eb := eb) (ez := ez) hn hz hb
  have m := error_lt_margin hn
  have u := unit_pos (n := n)
  rw [abs_lt] at e
  rcases ln_try_spec (minus := minus) (y := y) (s := s) (eb := eb) (ez := ez) hn hz hb with
    ⟨h, a, b⟩ | ⟨h, a⟩ | ⟨h, a⟩
  · refine .inl ⟨h, ?_⟩
    have a : (lnTotal n minus y s mb eb mz ez : ℝ) ≤ 2^(64*(n/3)) := by exact_mod_cast a
    have b : -(lnTotal n minus y s mb eb mz ez : ℝ) ≤ 2^(64*(n/3)) := by exact_mod_cast b
    have : |unit n * (dyadic minus y s * lnBase mb eb - log (scaled mz ez))| <
        2 * 2^(64*(n/3)) := by
      rw [abs_lt]; constructor <;> linarith [e.1, e.2]
    rw [abs_mul, abs_of_pos u, mul_comm, ← lt_div_iff₀ u] at this
    refine this.trans_le ?_
    rw [div_le_iff₀ u, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), unit,
      ← pow_succ', ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · refine .inr (.inl ⟨h, ?_⟩)
    have a : (2:ℝ)^(64*(n/3)) ≤ lnTotal n minus y s mb eb mz ez := by exact_mod_cast a
    exact sub_pos.mp ((mul_pos_iff_of_pos_left u).mp (by linarith [e.1]))
  · refine .inr (.inr ⟨h, ?_⟩)
    have a : (2:ℝ)^(64*(n/3)) ≤ -lnTotal n minus y s mb eb mz ez := by exact_mod_cast a
    refine sub_neg.mp (neg_of_mul_neg_right (a := unit n) ?_ u.le)
    linarith [e.2]

/-- **The answer is right**, for every number of steps that gives one: 1 for `ln z < y * ln b` and 0
for `y * ln b < ln z`. -/
theorem ln_side_sound (hz : Mantissa mz) (hb : mb = 0#64 ∨ Mantissa mb)
    (h : asif_m64_ln_side fuel minus y s mb eb mz ez = some r) :
    (r = 1#32 ∧ log (scaled mz ez) < dyadic minus y s * lnBase mb eb) ∨
      (r = 0#32 ∧ dyadic minus y s * lnBase mb eb < log (scaled mz ez)) := by
  unfold asif_m64_ln_side at h
  refine searchM_sound (P := fun r => (r = 1#32 ∧ _) ∨ (r = 0#32 ∧ _))
    (fun n => by dsimp only; omega) (fun n hn r h => ?_) fuel 7 le_rfl h
  dsimp only at h
  rcases ln_try_sound (minus := minus) (y := y) (s := s) (eb := eb) (ez := ez) hn hz hb with
    ⟨t, -⟩ | ⟨t, p⟩ | ⟨t, p⟩ <;> rw [t] at h
  · cases h
  · exact .inl ⟨(Option.some.inj (Option.some.inj h)).symm, p⟩
  · exact .inr ⟨(Option.some.inj (Option.some.inj h)).symm, p⟩

/-- **There is an answer** unless `y * ln b = ln z`, and more steps do not change it. -/
theorem ln_side_total (hz : Mantissa mz) (hb : mb = 0#64 ∨ Mantissa mb)
    (ne : dyadic minus y s * lnBase mb eb ≠ log (scaled mz ez)) :
    ∃ N r, ∀ fuel ≥ N, asif_m64_ln_side fuel minus y s mb eb mz ez = some r := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr ne))
    (show (1/2:ℝ) < 1 by norm_num)
  have side (n) (hn : 7 ≤ n) := ln_try_sound (minus := minus) (y := y) (s := s) (eb := eb)
    (ez := ez) hn hz hb
  refine searchM_total (last := N) (fun n hn => by dsimp only; omega) (fun n hn => ?_)
    (fun n hn le => ?_)
  · dsimp only
    rcases side n hn with ⟨t, -⟩ | ⟨t, -⟩ | ⟨t, -⟩ <;> rw [t] <;> exact nofun
  · dsimp only
    rcases side n hn with ⟨-, c⟩ | ⟨t, -⟩ | ⟨t, -⟩
    · have : ((1:ℝ)/2)^n ≤ (1/2)^N := pow_le_pow_of_le_one (by norm_num) (by norm_num) le
      linarith
    · rw [t]; exact nofun
    · rw [t]; exact nofun

/-- **`b^y` against `z`**, for `b` and `z` positive dyadic numbers. -/
theorem ln_side_rpow (hz : Mantissa mz) (hb : Mantissa mb)
    (h : asif_m64_ln_side fuel minus y s mb eb mz ez = some r) :
    (r = 1#32 ∧ scaled mz ez < scaled mb eb ^ dyadic minus y s) ∨
      (r = 0#32 ∧ scaled mb eb ^ dyadic minus y s < scaled mz ez) := by
  have b0 : mb ≠ 0#64 := by rintro rfl; have := hb.1; simp at this
  have pb := scaled_pos hb eb
  have pz := scaled_pos hz ez
  have := ln_side_sound hz (.inr hb) h
  rwa [lnBase, ite_eq_right b0, ← log_rpow pb, log_lt_log_iff pz (rpow_pos_of_pos pb _),
    log_lt_log_iff (rpow_pos_of_pos pb _) pz] at this

/-- There is an answer unless `b^y = z`. -/
theorem ln_side_rpow_total (hz : Mantissa mz) (hb : Mantissa mb)
    (ne : scaled mb eb ^ dyadic minus y s ≠ scaled mz ez) :
    ∃ N r, ∀ fuel ≥ N, asif_m64_ln_side fuel minus y s mb eb mz ez = some r := by
  have b0 : mb ≠ 0#64 := by rintro rfl; have := hb.1; simp at this
  have pb := scaled_pos hb eb
  refine ln_side_total hz (.inr hb) fun e => ne ?_
  rw [lnBase, ite_eq_right b0, ← log_rpow pb] at e
  exact log_injOn_pos (rpow_pos_of_pos pb _) (scaled_pos hz ez) e

/-- **`e^y` against `z`**, with the argument 0 for the mantissa of `b`. -/
theorem ln_side_exp (hz : Mantissa mz)
    (h : asif_m64_ln_side fuel minus y s 0#64 eb mz ez = some r) :
    (r = 1#32 ∧ scaled mz ez < exp (dyadic minus y s)) ∨
      (r = 0#32 ∧ exp (dyadic minus y s) < scaled mz ez) := by
  have := ln_side_sound hz (.inl rfl) h
  rwa [lnBase, ite_eq_left rfl, mul_one, log_lt_iff_lt_exp (scaled_pos hz ez),
    lt_log_iff_exp_lt (scaled_pos hz ez)] at this

/-- There is an answer unless `e^y = z`. -/
theorem ln_side_exp_total (hz : Mantissa mz) (ne : exp (dyadic minus y s) ≠ scaled mz ez) :
    ∃ N r, ∀ fuel ≥ N, asif_m64_ln_side fuel minus y s 0#64 eb mz ez = some r := by
  refine ln_side_total hz (.inl rfl) fun e => ne ?_
  rw [lnBase, ite_eq_left rfl, mul_one] at e
  rw [e, exp_log (scaled_pos hz ez)]

end Result

/-- The arguments `2^57` and 1 stand for the number 2. -/
theorem mantissa_one : Mantissa (0x200000000000000#64) := by constructor <;> decide

theorem scaled_two : scaled 0x200000000000000#64 1#32 = 2 := by
  rw [scaled, show (0x200000000000000#64).toNat = 2^57 from rfl, show (1#32).toInt = 1 from rfl]
  norm_num

/-! The five functions. The equal numbers are known, and with any others the program ends. -/

theorem dyadic_eq (minus : W) (y : W64) (s : W) :
    dyadic minus y s = ((sgn minus * y.toNat : ℤ) : ℝ) * 2^(-(s.toNat : ℤ)) := by
  rw [dyadic, zpow_neg, zpow_natCast]
  push_cast
  ring

theorem scaled_eq (m : W64) (e : W) : scaled m e = ((m.toNat : ℤ) : ℝ) * 2^(e.toInt - 57) := by
  rw [scaled, zpow_sub₀ (by norm_num)]
  norm_num
  ring

section Ends
variable {minus : W} {y : W64} {s : W} {mb : W64} {eb : W} {mz : W64} {ez : W}

/-- `exp` and `log`: the program ends with the right answer, except for `y = 0` and `z = 1`. -/
theorem ln_side_exp_ends (hz : Mantissa mz) (h : y ≠ 0#64 ∨ scaled mz ez ≠ 1) :
    ∃ N, ∀ fuel ≥ N, asif_m64_ln_side fuel minus y s 0#64 eb mz ez =
      some (if scaled mz ez < exp (dyadic minus y s) then 1#32 else 0#32) := by
  have ne : exp (dyadic minus y s) ≠ scaled mz ez := by
    by_cases y0 : y = 0#64
    · have := h.resolve_left (not_not.mpr y0)
      rw [dyadic, y0]
      simpa using this.symm
    · rw [dyadic_eq, scaled_eq]
      refine exp_ne_dyadic _ _ (mul_ne_zero (by unfold sgn; split <;> decide) ?_)
      exact fun c => y0 (BitVec.eq_of_toNat_eq (by exact_mod_cast c))
  obtain ⟨N, r, hr⟩ := ln_side_exp_total (eb := eb) hz ne
  refine ⟨N, fun fuel le => ?_⟩
  rw [hr fuel le]
  rcases ln_side_exp hz (hr fuel le) with ⟨rfl, p⟩ | ⟨rfl, p⟩
  · rw [ite_eq_left p]
  · rw [ite_eq_right p.not_gt]

/-- Any power that is not equal to `z`. -/
theorem ln_side_rpow_ends (hz : Mantissa mz) (hb : Mantissa mb)
    (ne : scaled mb eb ^ dyadic minus y s ≠ scaled mz ez) :
    ∃ N, ∀ fuel ≥ N, asif_m64_ln_side fuel minus y s mb eb mz ez =
      some (if scaled mz ez < scaled mb eb ^ dyadic minus y s then 1#32 else 0#32) := by
  obtain ⟨N, r, hr⟩ := ln_side_rpow_total hz hb ne
  refine ⟨N, fun fuel le => ?_⟩
  rw [hr fuel le]
  rcases ln_side_rpow hz hb (hr fuel le) with ⟨rfl, p⟩ | ⟨rfl, p⟩
  · rw [ite_eq_left p]
  · rw [ite_eq_right p.not_gt]

/-- `exp2` and `log2`: the program ends with the right answer, except for an integer `y` and
`z = 2^y`. -/
theorem ln_side_two_ends (hz : Mantissa mz)
    (h : ∀ j : ℤ, dyadic minus y s = j → scaled mz ez ≠ 2^j) :
    ∃ N, ∀ fuel ≥ N, asif_m64_ln_side fuel minus y s 0x200000000000000#64 1#32 mz ez =
      some (if scaled mz ez < (2:ℝ) ^ dyadic minus y s then 1#32 else 0#32) := by
  rw [← scaled_two]
  refine ln_side_rpow_ends hz mantissa_one ?_
  rw [scaled_two]
  by_cases i : ∃ j : ℤ, dyadic minus y s = j
  · obtain ⟨j, hj⟩ := i
    rw [hj, rpow_intCast]
    exact (h j hj).symm
  · rw [dyadic_eq] at i ⊢
    rw [scaled_eq]
    exact two_rpow_ne_dyadic _ _ fun j c => i ⟨j, c⟩

/-- `powf`: the program ends with the right answer for a `z` with at most 26 significant bits, as a
midpoint has, except for the powers in the list `PowShort`. -/
theorem ln_side_powf_ends {a : ℕ} {b n : ℤ} {k : ℕ} (hz : Mantissa mz) (hb : Mantissa mb)
    (short : mz.toNat % 2^32 = 0) (ha : a % 2 = 1) (a24 : a < 2^24)
    (hx : scaled mb eb = a * 2^b) (hy : dyadic minus y s * 2^k = n) (hn : k = 0 ∨ n % 2 = 1)
    (no : ¬ PowShort a b n k) :
    ∃ N, ∀ fuel ≥ N, asif_m64_ln_side fuel minus y s mb eb mz ez =
      some (if scaled mz ez < scaled mb eb ^ dyadic minus y s then 1#32 else 0#32) := by
  refine ln_side_rpow_ends hz hb ?_
  have e : scaled mz ez = ((mz.toNat/2^32 : ℕ) : ℤ) * 2^(ez.toInt - 25) := by
    have : ((mz.toNat : ℤ) : ℝ) = ((mz.toNat/2^32 : ℕ) : ℤ) * 2^32 := by
      have : mz.toNat = mz.toNat/2^32 * 2^32 := by omega
      exact_mod_cast this
    rw [scaled_eq, this, show ez.toInt - 25 = 32 + (ez.toInt - 57) by ring,
      zpow_add₀ (by norm_num), mul_assoc]
    norm_num
  rw [e]
  refine rpow_ne_short ha a24 hx hy hn no _ _ ?_
  have := hz.2
  omega

end Ends

end AsIfReal.Math64
