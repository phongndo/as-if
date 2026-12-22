import AsIfReal.Rsqrt1p
import AsIf.MathCore.LorentzListed
import AsIf.MathCore.LorentzClear

/-! `1/sqrt(1-x^2)` on real numbers. -/

namespace AsIfReal.Lorentz
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Lorentz
open AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Rsqrt1p

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x a : W}

/-- `inverse_close` with the factor 1/2 of the square root. -/
theorem inverse_half {P Y Z E : ℝ} (P0 : 0 ≤ P) (Y0 : 0 < Y) (h : Y^2*Z = 1)
    (e : |P^2*Z - 1| ≤ E) : |P - Y| ≤ (E/2 + E^2/2) * Y := by
  have sq : (P/Y)^2 = P^2*Z := by
    rw [div_pow, div_eq_iff (by positivity), mul_assoc, mul_comm Z, h, mul_one]
  have A0 : 0 ≤ P/Y := div_nonneg P0 Y0.le
  rw [← sq, show (P/Y)^2 - 1 = (P/Y - 1)*(P/Y + 1) by ring, abs_mul,
    abs_of_pos (by linarith : 0 < P/Y + 1)] at e
  rw [show P - Y = (P/Y - 1)*Y by field_simp, abs_mul, abs_of_pos Y0]
  refine mul_le_mul_of_nonneg_right ?_ Y0.le
  generalize P/Y = A at *
  have d0 := abs_nonneg (A-1)
  have c : |A - 1| ≤ E := le_trans (le_mul_of_one_le_right d0 (by linarith)) e
  have l := (abs_le.mp c).1
  have m : |A-1| * (2-E) ≤ E := (mul_le_mul_of_nonneg_left (by linarith) d0).trans e
  have n : |A-1| * E ≤ E*E := mul_le_mul_of_nonneg_right c (d0.trans c)
  nlinarith

/-- The product of `1-a` and `1+a`. -/
theorem square_real (fa : finite a) (a0 : 0 ≤ real a) (a1 : real a ≤ 1 - 1/2^24) :
    Ok (square a) ∧ |dv (square a) - (1 - (real a)^2)| ≤ 601/100/2^48 * (1 - (real a)^2) := by
  obtain ⟨one, r1⟩ := real_one
  have fn : finite (fneg a) := finite_neg fa
  have rn : real (fneg a) = -real a := real_neg _
  have aa : |real a| = real a := abs_of_nonneg a0
  obtain ⟨o1, e1⟩ := two_real one fn (by rw [r1, rn, abs_neg, aa, abs_one]; norm_num; linarith)
  obtain ⟨o2, e2⟩ := two_real one fa (by rw [r1, aa, abs_one]; norm_num; linarith)
  rw [r1, rn, ← sub_eq_add_neg] at e1
  rw [r1] at e2
  unfold square
  generalize asif_df_2sum 0x3f800000#32 (fneg a) = p at *
  generalize asif_df_2sum 0x3f800000#32 a = q at *
  generalize real a = A at *
  have p0 : 1/2^24 ≤ dv p := by rw [e1]; linarith
  have q0 : 1 ≤ dv q := by rw [e2]; linarith
  have pp : 0 < dv p := lt_of_lt_of_le (by positivity) p0
  have qp : 0 < dv q := by linarith
  have hp := hi_pos o1 pp
  have hq := hi_pos o2 qp
  have b1 := ok_parts o1
  have b2 := ok_parts o2
  rw [abs_of_pos hp, abs_of_pos pp] at b1
  rw [abs_of_pos hq, abs_of_pos qp] at b2
  have Z : dv p * dv q = 1 - A^2 := by rw [e1, e2]; ring
  have Zlo : 1/2^24 ≤ 1 - A^2 := by
    rw [← Z]
    calc (1:ℝ)/2^24 = 1/2^24*1 := by ring
      _ ≤ _ := mul_le_mul p0 q0 (by norm_num) pp.le
  have Zhi : 1 - A^2 ≤ 1 := by linarith [sq_nonneg A]
  have u := mul_le_mul b1.1 b2.1 hq.le (mul_nonneg (by norm_num) pp.le)
  have l := mul_le_mul b1.2.1 b2.2.1 (mul_nonneg (by norm_num) qp.le) hp.le
  rw [show (1+1/2^23)*dv p*((1+1/2^23)*dv q) = (1+1/2^23)*(1+1/2^23)*(dv p*dv q) by ring, Z] at u
  rw [show (1-1/2^23)*dv p*((1-1/2^23)*dv q) = (1-1/2^23)*(1-1/2^23)*(dv p*dv q) by ring, Z] at l
  have M0 : 0 < real p.hi * real q.hi := mul_pos hp hq
  obtain ⟨o, e⟩ := df_mul_real o1.hi o1.lo o2.hi o2.lo
    (o1.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (o2.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (by rw [abs_of_pos M0]; norm_num at u Zhi ⊢; linarith)
    (by rw [abs_of_pos M0]; norm_num at l Zlo ⊢; linarith)
  rw [abs_of_pos M0, Z] at e
  refine ⟨o, e.trans ?_⟩
  norm_num at u Zlo ⊢; linarith

theorem main_real {Y : ℝ} (fx : finite x) (hi : |real x| ≤ 1 - 1/2^24) (Y0 : 0 < Y)
    (hY : Y^2 * (1 - (real x)^2) = 1) :
    Ok (main x) ∧ |dv (main x) - Y| ≤ 1375/100/2^48 * Y := by
  have ra := real_mag x
  have fa : finite (x &&& 0x7fffffff#32) := by
    refine Sqrt1pm1.finite_of ?_
    rw [mag_eq, Nat.mod_mod]
    unfold finite at fx; rwa [F_sign, F_inf] at fx
  have a0 := abs_nonneg (real x)
  obtain ⟨o, e⟩ := square_real fa (by rw [ra]; exact a0) (by rw [ra]; exact hi)
  rw [ra, sq_abs] at e
  unfold main
  generalize square (x &&& 0x7fffffff#32) = d at *
  have Zlo : 1/2^24 ≤ 1 - (real x)^2 := by
    rw [← sq_abs]; nlinarith
  have Zhi : 1 - (real x)^2 ≤ 1 := by linarith [sq_nonneg (real x)]
  generalize 1 - (real x)^2 = Z at *
  have e' := abs_le.mp e
  have D0 : 1/2^30 ≤ dv d := by norm_num at e' Zlo ⊢; linarith
  have D1 : dv d ≤ 2^58 := by norm_num at e' Zhi ⊢; linarith
  have Dp : 0 < dv d := lt_of_lt_of_le (by positivity) D0
  have V0 : 0 < 1/√(dv d) := by have := Real.sqrt_pos.mpr Dp; positivity
  have hV : (1/√(dv d))^2 * dv d = 1 := by rw [div_pow, Real.sq_sqrt Dp.le]; field_simp
  generalize 1/√(dv d) = V at *
  obtain ⟨o2, e2⟩ := df_rsqrt_real o D0 D1 V0 hV
  refine ⟨o2, ?_⟩
  have near := inverse_half (P := V) (E := 602/100/2^48) V0.le Y0 hY (by
    rw [show V^2*Z - 1 = -(V^2*(dv d - Z)) by rw [← hV]; ring, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg V)]
    have : |dv d - Z| ≤ 602/100/2^48*dv d := by norm_num at e e' ⊢; linarith
    refine (mul_le_mul_of_nonneg_left this (sq_nonneg V)).trans (le_of_eq ?_)
    rw [mul_left_comm, hV, mul_one])
  have n := abs_le.mp near
  have t := abs_sub_le (dv (asif_rsqrt_df_pos d)) V Y
  norm_num at t e2 near n ⊢; linarith

theorem curved {Y : ℝ} (h : 2^23 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000)
    (hY : Y^2 * (1 - (real x)^2) = 1) :
    Curved (curve (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23) Y := by
  have m := Sqrt1pm1.fields h
  rw [show x.toNat % 2^31 / 2^23 - 150 = 0 by omega] at m
  rw [← sq_abs (real x)] at hY
  generalize x.toNat % 2^31 / 2^23 = b at *
  generalize 2^23 + x.toNat % 2^23 = n at *
  unfold Curved curve Curve.S
  simp only [ite_true]
  have four : (4:ℝ)^(150-b) = 2^(150-b)*2^(150-b) := by rw [← mul_pow]; norm_num
  push_cast at m ⊢
  rw [four]
  rw [one_mul] at m
  rw [← m]
  linear_combination (2:ℝ)^(150-b)*2^(150-b) * hY

theorem exact_result (h : |real x| < 1) :
    0 < 1/√(1-(real x)^2) ∧ (1/√(1-(real x)^2))^2 * (1-(real x)^2) = 1 := by
  have p : 0 < 1 - (real x)^2 := by
    have := (sq_lt_one_iff_abs_lt_one (real x)).mpr h
    linarith
  have s := Real.sqrt_pos.mpr p
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt p.le]; field_simp

theorem middle_input (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000) :
    Nearest (1/√(1-(real x)^2)) (as_if_lorentz_gammaf_cr x) := by
  have fx := Sqrt1pm1.finite_of (x := x) (by omega)
  have size := (abs_between (x := x) (j := 0x3f7fffff) lo (by omega)).2
  rw [show value F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel, Nat.cast_sub (by norm_num)] at size
  have up : |real x| ≤ 1 - 1/2^24 := size.trans (le_of_eq (by norm_num))
  obtain ⟨Y0, hY⟩ := exact_result (x := x) (lt_of_le_of_lt up (by norm_num))
  generalize 1/√(1-(real x)^2) = Y at *
  have cur := curved (x := x) (by omega) hi hY
  by_cases h : x ∈ hardWords ∨
      ∃ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip
  · obtain ⟨s, p⟩ := point_word' lo hi h
    rw [show (as_if_lorentz_gammaf_cr x).toNat % 2^31 = (as_if_lorentz_gammaf_cr x).toNat by omega] at p
    exact nearest_point (Nat.pow_pos (by norm_num)) Y0 cur p
  push Not at h
  obtain ⟨u, hu, e, m0, m1⟩ := covered_run runs_cover (b := x.toNat % 2^31 / 2^23)
    (m := 2^23 + x.toNat % 2^23) (by omega) (by omega) (by omega) (by omega)
  rw [← e] at cur
  have far := curve_far (List.all_eq_true.mp runs_ok u hu) (by norm_num) (part_run hu) m0 m1
    (h.2 u hu e) Y0 cur
  rw [ordinary lo hi h.1]
  obtain ⟨o, near⟩ := main_real fx up Y0 hY
  exact sum_nearest o.hi o.lo Y0 near (by norm_num) (by norm_num) far

/-- The size of `x` against 1, from the word. -/
theorem code_one : (x.toNat % 2^31 < 0x3f800000 ↔ |real x| < 1) ∧
    (x.toNat % 2^31 = 0x3f800000 ↔ |real x| = 1) := by
  have v : value F.n 0x3f800000 = 2^149 := by decide +kernel
  have p : (0:ℝ) < 2^149 := by positivity
  rw [abs_code x, div_lt_one p, div_eq_one_iff_eq p.ne']
  constructor
  · rw [show (2:ℝ)^149 = ((2^149 : ℕ) : ℝ) by rw [Nat.cast_pow, Nat.cast_ofNat], Nat.cast_lt, ← v]
    refine ⟨value_strict, fun h => ?_⟩
    by_contra n
    have := value_le.mpr (not_lt.mp n)
    omega
  · rw [show (2:ℝ)^149 = ((2^149 : ℕ) : ℝ) by rw [Nat.cast_pow, Nat.cast_ofNat], Nat.cast_inj, ← v]
    exact ⟨fun h => by rw [h], fun h => Nat.le_antisymm (value_le.mp h.le) (value_le.mp h.ge)⟩

/-- **`as_if_lorentz_gammaf_cr` is correctly rounded.** For every finite input with `|x| < 1`, zeros
and subnormal numbers included, the result is the binary32 number nearest to the real number
`1/sqrt(1-x^2)`, ties to even. -/
theorem _root_.AsIfReal.lorentz_gammaf_correct (dom : |real x| < 1) :
    Nearest (1/√(1-(real x)^2)) (as_if_lorentz_gammaf_cr x) := by
  by_cases c : 0x39000000 ≤ x.toNat % 2^31
  · exact middle_input c (code_one.1.mpr dom)
  -- The result is 1.
  obtain ⟨one, r1⟩ := real_one
  have v := value_strict (not_le.mp c)
  rw [show value F.n 0x39000000 = 2^136 by decide +kernel] at v
  have v : (value F.n (x.toNat % 2^31) : ℝ) < 2^136 := by exact_mod_cast v
  have t : |real x| < 1/2^13 := by
    rw [abs_code x, div_lt_iff₀ (by positivity)]; exact lt_of_lt_of_eq v (by norm_num)
  have t2 : (real x)^2 ≤ 1/2^26 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) t.le 2).trans (by norm_num)
  have t0 := sq_nonneg (real x)
  obtain ⟨Y0, hY⟩ := exact_result dom
  rw [of_tiny (not_le.mp c)]
  generalize 1/√(1-(real x)^2) = Y at *
  generalize (real x)^2 = Z at *
  have up : Y < 1 + 1/2^25 := by
    by_contra n
    have : (1+1/2^25)^2 ≤ Y^2 := pow_le_pow_left₀ (by norm_num) (not_lt.mp n) 2
    have := mul_le_mul_of_nonneg_right this (by norm_num at t2 ⊢; linarith : 0 ≤ 1-Z)
    norm_num at this t2; linarith
  have low : 1 - 1/2^25 < Y := by
    by_contra n
    have : Y^2 ≤ (1-1/2^25)^2 := pow_le_pow_left₀ Y0.le (not_lt.mp n) 2
    have := mul_le_mul_of_nonneg_right this (by norm_num at t2 ⊢; linarith : 0 ≤ 1-Z)
    norm_num at this t2; linarith
  rcases rounds_close (y := Y) one (by
    rw [r1, abs_one, abs_lt]; constructor <;> linarith) with r | r
  · exact r.2
  · linarith [r.1]

/-- The remaining inputs: `1` and `-1` give `+inf`, larger magnitudes and the infinities the default
NaN, and a NaN gives a NaN. -/
theorem _root_.AsIfReal.lorentz_gammaf_special :
    (∀ x : W, |real x| = 1 → as_if_lorentz_gammaf_cr x = 0x7f800000#32) ∧
    (∀ x : W, finite x → 1 < |real x| → as_if_lorentz_gammaf_cr x = 0x7fc00000#32) ∧
    as_if_lorentz_gammaf_cr 0x7f800000#32 = 0x7fc00000#32 ∧
    as_if_lorentz_gammaf_cr 0xff800000#32 = 0x7fc00000#32 ∧
    ∀ x : W, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_lorentz_gammaf_cr x).toNat % 2^31 := by
  refine ⟨fun x h => ?_, fun x fx h => ?_, of_above (by decide) (by decide),
    of_above (by decide) (by decide), fun x h => by rw [of_nan h]; exact nan_add h⟩
  · have c := code_one.2.mpr h
    have lx := x.isLt
    rcases (by omega : x.toNat = 0x3f800000 ∨ x.toNat = 2^31 + 0x3f800000) with h | h
    · rw [show x = 0x3f800000#32 from BitVec.eq_of_toNat_eq h]; exact of_one.1
    · rw [show x = 0xbf800000#32 from BitVec.eq_of_toNat_eq h]; exact of_one.2
  · have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
    have n1 := mt code_one.1.mp (not_lt.mpr h.le)
    have n2 := mt code_one.2.mp h.ne'
    exact of_above (by omega) fin.le

end AsIfReal.Lorentz
