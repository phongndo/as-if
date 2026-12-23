import AsIfReal.BesselIWide
import AsIfReal.BesselITight

/-!
`e^(-x)*I_n x` below 8 for `i0ef` and `i1ef`: the errors of the code, and every input of the checks in
`AsIf/MathCore/BesselIWide.lean`.
-/

namespace AsIfReal.BesselI
open AsIf.Sweep (forceNat_eq)
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.Poly Softsign AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-- The number of the polynomial: 0 below 4, 1 below 6 and 2 below 8. -/
def segOf (a : BitVec 32) : ℕ := if a.toNat < 0x40800000 then 0 else if a.toNat < 0x40c00000 then 1 else 2

/-- The binade of an input, as in `binG`. -/
def binOf (a : BitVec 32) : ℕ := if a.toNat < 0x40c00000 then a.toNat/2^23 else 130

/-- The binade of an input, its scale and its number. -/
theorem bin_place {a : BitVec 32} (lo : 21*2^23 ≤ a.toNat) (hi : a.toNat < 0x41000000) : ∃ k g m, a.toNat/2^23 ≤ k ∧ k ≤ 130 ∧
    binG k = g ∧ (binS k = segOf a ∧ k = binOf a) ∧ binLo k ≤ m ∧ m < binHi k ∧ 2^23 ≤ m ∧ m < 2^24 ∧ 21 ≤ g ∧ (k < 127 → 24 ≤ g) ∧
    g + a.toNat/2^23 = 150 ∧ a.toNat = (149-g)*2^23 + m ∧ real a = m/2^g ∧ finite a := by
  obtain ⟨g, m, g1, g2, m1, m2, e, hg, hm, r, fa⟩ := code_parts (a := a) (by omega) (by omega)
  rcases Nat.lt_or_ge a.toNat 0x40800000 with h | h
  · have t : ∀ k < 129, binG k = 150-k ∧ binLo k = 2^23 ∧ binHi k = 2^24 ∧ binS k = 0 := by decide +kernel
    obtain ⟨t1, t2, t3, t4⟩ := t (a.toNat/2^23) (by omega)
    exact ⟨a.toNat/2^23, g, m, le_rfl, by omega, by rw [t1, hg], ⟨by rw [t4, segOf, ite_eq_left h], by rw [binOf, ite_eq_left (by omega)]⟩, by rw [t2]; exact m1,
      by rw [t3]; exact m2, m1, m2, by omega, by omega, by omega, e, r, fa⟩
  · have g21 : g = 21 := by omega
    subst g21
    rcases Nat.lt_or_ge a.toNat 0x40c00000 with h' | h'
    · exact ⟨129, 21, m, by omega, by norm_num, rfl, ⟨by rw [segOf, ite_eq_right (by omega), ite_eq_left h']; rfl,
          by rw [binOf, ite_eq_left h']; omega⟩, m1,
        (by omega : m < 3*2^22), m1, m2, le_rfl, by omega, by omega, e, r, fa⟩
    · exact ⟨130, 21, m, by omega, le_rfl, rfl, ⟨by rw [segOf, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl,
          by rw [binOf, ite_eq_right (by omega)]⟩,
        (by omega : 3*2^22 ≤ m), m2, m1, m2, le_rfl, by omega, by omega, e, r, fa⟩

/-- The errors of the code below 8. -/
noncomputable def smallErr (n k : ℕ) (x : ℝ) : ℝ := if n = 0 ∨ 129 ≤ k then (errOf n k : ℝ)/2^48 else errOf n k*x/2^48

theorem small_room {n k g m : ℕ} (g88 : g ≤ 88) (m2 : m < 2^24) :
    1/2^112 + smallErr n k ((m:ℝ)/2^g) ≤ (smallNeed n k g : ℝ)/2^(60+g) := by
  have P : (0:ℝ) < 2^g := by positivity
  unfold smallErr smallNeed
  generalize errOf n k = c
  by_cases h : n = 0 ∨ 129 ≤ k
  · have t : (Nat.beq n 0 || Nat.ble 129 k) = true := by rw [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]; exact h
    rw [ite_eq_left h, t, cond_t]
    have flat : (((c+1)*2^(12+g) : ℕ) : ℝ)/2^(60+g) = c/2^48 + 1/2^48 := by
      push_cast; rw [pow_add, pow_add]; field_simp
    rw [flat]
    linarith [show (1:ℝ)/2^112 ≤ 1/2^48 by norm_num]
  · have t : (Nat.beq n 0 || Nat.ble 129 k) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]; exact h
    rw [ite_eq_right h, t, cond_f]
    have m2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
    have tiny : (1:ℝ)/2^112 ≤ 1/2^24/2^g := by
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have top : (c:ℝ)*((m:ℝ)/2^g)/2^48 ≤ c/2^24/2^g := by
      calc (c:ℝ)*((m:ℝ)/2^g)/2^48 ≤ c*((2:ℝ)^24/2^g)/2^48 := by gcongr
        _ = _ := by field_simp
    calc _ ≤ 1/2^24/2^g + (c:ℝ)/2^24/2^g := add_le_add tiny top
      _ = _ := by push_cast; rw [pow_add]; field_simp; norm_num; ring

/-- **`e^(-x)*I_n x` below 8.** `P` lists the pieces of the binades from `K`, `tab` the inputs of the code's table, and `run` runs
the code. -/
theorem small_nearest {n K : ℕ} (hn : n < 2) (k62 : 62 ≤ K) {tab : List (BitVec 32)} {P : ℕ → List Piece}
    {run : ℕ → BitVec 32 → (BitVec 32 → Bool) → Bool} (C : ∀ k ∈ List.range' K (131-K), SmallClear n k (P k))
    (R : ∀ k ∈ List.range' K (131-K), smallRuns n k (P k) tab (run (binS k)) = true) {a y : BitVec 32}
    (lo : K*2^23 ≤ a.toNat) (hi : a.toNat < 0x41000000) (nt : a ∉ tab)
    (sound : ∀ {f : BitVec 32 → Bool}, run (segOf a) a f = true → f y = true)
    (value : ∃ V, Nearest V y ∧ |V - W n (real a)| ≤ smallErr n (binOf a) (real a)) : Nearest (W n (real a)) y := by
  obtain ⟨k, g, m, k1, k2, hg, ⟨hs, hk⟩, l1, l2, m1, m2, g21, g24, gk, e, r, -⟩ :=
    bin_place ((Nat.mul_le_mul_right (2^23) (by omega : 21 ≤ K)).trans lo) hi
  have mem : k ∈ List.range' K (131-K) := by rw [List.mem_range'_1]; omega
  obtain ⟨V, N, near⟩ := value
  rw [r] at near ⊢
  obtain ⟨u, hu, ul, uh, h⟩ := small_sweep hn hg g21 g24 (C k mem) l1 l2
  rcases h with skip | h
  · have p := R k mem
    simp only [smallRuns, hg, forceNat_eq, smallLineI_eq, List.all_eq_true] at p
    have p := p u hu m skip
    rw [forceWord_eq, BesselI.wordOf_eq e,
      show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
      Bool.false_or, Bool.or_eq_true, List.contains_iff_mem, hs] at p
    exact smallOk_nearest hn (sound (p.resolve_left nt)) (m2.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · refine h near ?_ N
    rw [← hk]
    exact small_room (by omega) m2

/-! ### The errors of the code -/

theorem exp_cuts {x : ℝ} : (1 ≤ x → exp (-x) ≤ 0.368) ∧ (4 ≤ x → exp (-x) ≤ 0.01832) ∧ (6 ≤ x → exp (-x) ≤ 0.00248) := by
  have e1 : (2.7182:ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  have at' (n : ℕ) (c : ℝ) (hc : 1 ≤ c*2.7182^n) (h : (n:ℝ) ≤ x) : exp (-x) ≤ c := by
    have p : (2.7182:ℝ)^n ≤ exp n := by
      calc (2.7182:ℝ)^n ≤ exp 1^n := by gcongr
        _ = exp n := by rw [← exp_natCast_mul, mul_one]
    have q : exp (n:ℝ) ≤ exp x := exp_le_exp.mpr h
    have c0 : 0 < c := pos_of_mul_pos_left (lt_of_lt_of_le one_pos hc) (by positivity)
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
    exact hc.trans (mul_le_mul_of_nonneg_left (p.trans q) c0.le)
  refine ⟨fun h => at' 1 _ (by norm_num) (by exact_mod_cast h), fun h => at' 4 _ (by norm_num) (by exact_mod_cast h),
    fun h => at' 6 _ (by norm_num) (by exact_mod_cast h)⟩

/-- `near_core` in terms of `W n`: `c` bounds `e^(-x)` and `q` bounds the result. -/
theorem near_scaled_value {n : ℕ} {v : DF} {a : BitVec 32} {A δ c q B : ℝ} {e : ℕ} (fa : finite a) (x0 : 0 < real a)
    (xe : real a ≤ 2^e) (e7 : e ≤ 7) (hv : Fit A v) (A0 : 1/2^40 ≤ A) (A1 : A ≤ 2^10) (size : A ≤ 499*besselI n (real a))
    (δA : δ ≤ 100*A) (near : |dv v - besselI n (real a)| ≤ δ/2^48) (hc : exp (-real a) ≤ c) (hq : W n (real a) ≤ q)
    (room : c*(1.001*δ+6.1*A) + (17+5*2^e)*q ≤ B) : ∃ V, Nearest V (nearOut v a) ∧ |V - W n (real a)| ≤ B/2^48 := by
  have a0 : 0 < A := lt_of_lt_of_le (by positivity) A0
  have δ0 : 0 ≤ δ/2^48 := (abs_nonneg _).trans near
  have δ1 : 0 ≤ δ := by by_contra h; exact absurd δ0 (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp h) (by positivity)))
  obtain ⟨V, N, h⟩ := near_core fa (by rw [abs_of_pos x0]; exact xe) e7 hv A0 A1 (by
    have h1 := (abs_le.mp near).1
    have h2 := (abs_le.mp hv.small).2
    have h3 : dv v = real v.hi + real v.lo := rfl
    have h4 : δ/2^48 ≤ 100*A/2^48 := by gcongr
    norm_num at *; linarith) (besselI_pos n x0) near
  refine ⟨V, N, h.trans ?_⟩
  gcongr
  calc exp (-real a)*(1.001*δ + 6.1*A + (17+5*2^e)*besselI n (real a)) =
      exp (-real a)*(1.001*δ + 6.1*A) + (17+5*2^e)*W n (real a) := by unfold W; ring
    _ ≤ c*(1.001*δ + 6.1*A) + (17+5*2^e)*q := by gcongr
    _ ≤ B := room

/-! ### Below 4 -/

/-- The span of an input below 4. -/
theorem span_at {a : BitVec 32} (lo : 61*2^23 ≤ a.toNat) (hi : a.toNat < 0x40800000) : ∃ k s, (k, s) ∈ spans ∧
    (s.a:ℝ) ≤ real a ∧ real a ≤ s.b ∧ errOf 0 (binOf a) = s.B0 ∧ errOf 1 (binOf a) = s.B1 := by
  obtain ⟨g, m, g1, g2, m1, m2, e, hg, hm, r, fa⟩ := code_parts (a := a) (by omega) (by omega)
  have part {p q : ℕ} (h : 3 ≤ g) (h1 : p*2^(g-3) ≤ m) (h2 : m ≤ q*2^(g-3)) : (p:ℝ)/8 ≤ real a ∧ real a ≤ (q:ℝ)/8 := by
    have two : (2:ℝ)^g = 2^(g-3)*8 := by
      rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add, Nat.sub_add_cancel h]
    have h1 : (p:ℝ)*2^(g-3) ≤ m := by exact_mod_cast h1
    have h2 : (m:ℝ) ≤ q*2^(g-3) := by exact_mod_cast h2
    have P : (0:ℝ) < 2^(g-3) := by positivity
    rw [r, two]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have bin : binOf a = 150-g := by rw [binOf, ite_eq_left (by omega)]; omega
  rw [bin]
  rcases Nat.lt_or_ge 26 g with h | h
  · have z : 150-g ≤ 123 := by omega
    have e0 (n : ℕ) : errOf n (150-g) = errOf n 123 := by unfold errOf; rw [show 150-g-123 = 0 by omega]
    have big : 2^24 ≤ 2^(g-3) := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨h1, h2⟩ := part (p := 0) (q := 1) (by omega) (by omega) (by omega)
    refine ⟨_, _, List.mem_of_getElem? (i := 0) rfl, ?_, ?_, e0 0, e0 1⟩
    · push_cast at h1 ⊢; linarith
    · push_cast at h2 ⊢; linarith
  have g22 : 22 ≤ g := by omega
  have use (i p q : ℕ) {k : ℕ} {s : Span} (hs : spans[i]? = some (k, s)) (h1 : p*2^(g-3) ≤ m) (h2 : m ≤ q*2^(g-3))
      (t1 : s.a = (p:ℚ)/8) (t2 : s.b = (q:ℚ)/8) (b0 : errOf 0 (150-g) = s.B0) (b1 : errOf 1 (150-g) = s.B1) : ∃ k s, (k, s) ∈ spans ∧
      (s.a:ℝ) ≤ real a ∧ real a ≤ s.b ∧ errOf 0 (150-g) = s.B0 ∧ errOf 1 (150-g) = s.B1 := by
    obtain ⟨h1, h2⟩ := part (by omega) h1 h2
    exact ⟨k, s, List.mem_of_getElem? hs, by rw [t1]; push_cast; exact h1, by rw [t2]; push_cast; exact h2, b0, b1⟩
  interval_cases g
  · rcases Nat.lt_or_ge m (6*2^21) with c | c
    · rcases Nat.lt_or_ge m (5*2^21) with c' | c'
      · exact use 7 16 20 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
      · exact use 8 20 24 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
    · rcases Nat.lt_or_ge m (7*2^21) with c' | c'
      · exact use 9 24 28 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
      · exact use 10 28 32 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · rcases Nat.lt_or_ge m (3*2^22) with c | c
    · exact use 5 8 12 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
    · exact use 6 12 16 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · rcases Nat.lt_or_ge m (3*2^22) with c | c
    · exact use 3 4 6 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
    · exact use 4 6 8 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact use 2 2 4 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact use 1 1 2 rfl (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)

/-- What is left of the bound of a span after the product with `e^(-x)`. -/
theorem span_room {a : ℚ} {S B : ℝ} (h : S ≤ B*exp a) : exp (-(a:ℝ))*S ≤ B := by
  have := mul_le_mul_of_nonneg_left h (exp_pos (-(a:ℝ))).le
  rwa [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this

/-- The product with `x`. -/
theorem span_product {r : DF} {a : BitVec 32} {A D f : ℝ} (fa : finite a) (x0 : 1/2^27 ≤ real a) (x4 : real a ≤ 4) (A0 : 1/2^10 ≤ A)
    (A1 : A ≤ 2^7) (F : Fit A r) (v : |dv r - f| ≤ D/2^48) : Fit (A*real a*(1+1/2^19)) (asif_df_mul_f r a) ∧
      |dv (asif_df_mul_f r a) - real a*f| ≤ (D+202/100*A)*real a/2^48 := by
  have p0 : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have a0 : 0 < A := lt_of_lt_of_le (by positivity) A0
  obtain ⟨G, w⟩ := mulf_fit F fa (abs_of_pos p0).le
    (by calc (1:ℝ)/2^60 ≤ 1/2^10*(1/2^27) := by norm_num
          _ ≤ A*real a := by gcongr)
    (by calc A*real a ≤ 2^7*4 := by gcongr
          _ ≤ 2^60 := by norm_num)
  refine ⟨G, ?_⟩
  have t := abs_add_le (dv (asif_df_mul_f r a) - dv r*real a) ((dv r - f)*real a)
  rw [show dv (asif_df_mul_f r a) - dv r*real a + (dv r - f)*real a = dv (asif_df_mul_f r a) - real a*f by ring, abs_mul (dv r - f),
    abs_of_pos p0] at t
  have u : |dv r - f| *real a ≤ D/2^48*real a := by gcongr
  have : 0 < A*real a := mul_pos a0 p0
  rw [show (D+202/100*A)*real a/2^48 = D/2^48*real a + 202/100/2^48*(A*real a) by ring]
  norm_num [-abs_nonneg] at *; linarith

end AsIfReal.BesselI
