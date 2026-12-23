import AsIfReal.BesselISmall
import AsIfReal.I0
import AsIfReal.Exp
import AsIf.MathCore.I0eAll

/-!
**The C function `as_if_i0ef_cr` rounds `e^(-|x|)*I_0 x` correctly for every binary32 input.**
`besselI` is defined in `BesselI.lean` by its power series.
-/

namespace AsIfReal.I0e
open Real
open AsIf AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselI AsIf.I0e Softsign
open AsIf.MathCore hiding W
open AsIfReal.BesselI hiding F
open AsIfReal.Erf (Fit)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 20000

/-- The value that the code rounds below 8. -/
theorem near_value {a : BitVec 32} (lo : 101*2^23 ≤ a.toNat) (hi : a.toNat < 0x41000000) :
    I0e.main a = nearOut (AsIf.I0.nearPart (segOf a) a) a ∧
    ∃ V, Nearest V (nearOut (AsIf.I0.nearPart (segOf a) a) a) ∧ |V - W 0 (real a)| ≤ smallErr 0 (binOf a) (real a) := by
  obtain ⟨g, m, g1, g2, m1, m2, e, hg, hm, r, fa⟩ := code_parts (a := a) (by omega) (by omega)
  have m1R : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m2R : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have c8 : flt a 0x41000000#32 = true := by
    rw [flt_nat (by omega) (by decide), decide_eq_true_eq]; exact hi
  have c4 : flt a 0x40800000#32 = decide (a.toNat < 0x40800000) := flt_nat (by omega) (by decide)
  have c6 : flt a 0x40c00000#32 = decide (a.toNat < 0x40c00000) := flt_nat (by omega) (by decide)
  unfold I0e.main AsIf.I0.nearSum smallErr
  rw [c8, cond_t, c4, c6]
  have x0 : 1/2^40 ≤ real a := by
    rw [r]
    calc (1:ℝ)/2^40 ≤ 2^23/2^49 := by norm_num
      _ ≤ (m:ℝ)/2^g := by gcongr <;> [norm_num; omega]
  have p0 : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have one := I0.I0_pos p0.le
  rcases Nat.lt_or_ge a.toNat 0x40800000 with h | h
  · obtain ⟨k, s, mem, h1, h2, b0, -⟩ := span_at (by omega) h
    have rng := List.all_eq_true.mp spans_range _ mem
    simp only [Span.range, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at rng
    obtain ⟨⟨-, se⟩, e7⟩ := rng
    have se : (s.b:ℝ) ≤ 2^s.e := by exact_mod_cast se
    obtain ⟨⟨A, D, V, F, v, top, big, δA, A0, A1, room⟩, -⟩ := span_values mem fa x0 h1 h2
    rw [show segOf a = 0 by rw [segOf, ite_eq_left h], decide_eq_true h, cond_t, ite_eq_left (show (0:ℕ) = 0 ∨ 129 ≤ binOf a from .inl rfl), b0]
    refine ⟨rfl, near_scaled_value (e := s.e) (c := exp (-(s.a:ℝ))) (q := exp (-(s.a:ℝ))*V) (n := 0) fa p0 (h2.trans se) e7 F
      (le_trans (by norm_num) A0) (A1.trans (by norm_num))
      (big.trans (by linarith)) (δA.trans (by linarith)) v (exp_le_exp.mpr (neg_le_neg h1)) ?_ ?_⟩
    · exact mul_le_mul (exp_le_exp.mpr (neg_le_neg h1)) top (zero_le_one.trans one) (exp_pos _).le
    · have := span_room room
      norm_num at *; linarith
  · have g21 : g = 21 := by omega
    subst g21
    rw [decide_eq_false (by omega), cond_f]
    obtain ⟨-, q4, q6, -⟩ := corners
    rcases Nat.lt_or_ge a.toNat 0x40c00000 with h' | h'
    · have m3 : (m:ℝ) ≤ 3*2^22 := by exact_mod_cast (by omega : m ≤ 3*2^22)
      have l4 : 4 ≤ real a := by rw [r, le_div_iff₀ (by positivity)]; linarith
      have u6 : real a ≤ 6 := by rw [r, div_le_iff₀ (by positivity)]; linarith
      obtain ⟨⟨F, v⟩, -⟩ := mid_value m1 m2 e l4 u6
      rw [show segOf a = 1 by rw [segOf, ite_eq_right (by omega), ite_eq_left h'], decide_eq_true h', cond_t, ite_eq_left (show (0:ℕ) = 0 ∨ 129 ≤ binOf a from .inl rfl),
        show errOf 0 (binOf a) = 34 by rw [binOf, ite_eq_left h', show a.toNat/2^23 = 129 by omega]; rfl]
      exact ⟨rfl, near_scaled_value (e := 3) (n := 0) fa p0 (u6.trans (by norm_num)) (by norm_num) F (by norm_num) (by norm_num)
        (by linarith) (by norm_num) v (exp_cuts.2.1 l4) ((W0_anti l4).trans q4) (by norm_num)⟩
    · have m3 : 3*2^22 ≤ (m:ℝ) := by exact_mod_cast (by omega : 3*2^22 ≤ m)
      have l6 : 6 ≤ real a := by rw [r, le_div_iff₀ (by positivity)]; linarith
      have u8 : real a ≤ 8 := by rw [r, div_le_iff₀ (by positivity)]; linarith
      obtain ⟨⟨F, v⟩, -⟩ := high_value m1 m2 e l6 u8
      rw [show segOf a = 2 by rw [segOf, ite_eq_right (by omega), ite_eq_right (by omega)], decide_eq_false (by omega), cond_f, ite_eq_left (show (0:ℕ) = 0 ∨ 129 ≤ binOf a from .inl rfl),
        show errOf 0 (binOf a) = 29 by rw [binOf, ite_eq_right (by omega)]; rfl]
      exact ⟨rfl, near_scaled_value (e := 3) (n := 0) fa p0 (u8.trans (by norm_num)) (by norm_num) F (by norm_num) (by norm_num)
        (by linarith) (by norm_num) v (exp_cuts.2.2 l6) ((W0_anti l6).trans q6) (by norm_num)⟩

/-- The checks of the cells and of the listed inputs, one cell at a time. -/
theorem cell_checks : (∀ i < 392, WideClear 0 i (widePieces i)) ∧ (∀ i < 392, wideRuns 0 i (widePieces i) AsIf.I0e.hardWords = true) ∧
    ∀ i < 392, 376 ≤ i → tailRuns 0 i (widePieces i) = true :=
  ⟨fun i h => wide_clears (i/8) (List.mem_range.mpr (by omega)) i rfl, fun i h => wide_runs (i/8) (List.mem_range.mpr (by omega)) i rfl,
    fun i h h' => tail_runs (i/8) (by rw [List.mem_range'_1]; omega) i rfl⟩

/-- Every magnitude. -/
theorem magnitude {x : BitVec 32} (f : x.toNat % 2^31 < 0x7f800000) :
    Nearest (W 0 (real (AsIf.Atan.mag x))) (as_if_i0ef_cr x) := by
  have m := AsIf.Atan.mag_toNat x
  have small : (AsIf.Atan.mag x).toNat < 2^31 := by omega
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x32800000 with t | t
  · -- `1 - 2^-26 < e^(-x)*I_0 x ≤ 1`
    rw [eq_one t]
    have r := Atan.real_of_code (a := AsIf.Atan.mag x) small
    have v : value F.n (AsIf.Atan.mag x).toNat ≤ value F.n 0x32800000 := value_le.mpr (by omega)
    have v0 : value F.n 0x32800000 = 2^123 := by decide +kernel
    rw [v0] at v
    have v : (value F.n (AsIf.Atan.mag x).toNat : ℝ) ≤ 2^123 := by exact_mod_cast v
    have x1 : real (AsIf.Atan.mag x) ≤ 1/2^26 := by
      rw [r, div_le_iff₀ (by positivity)]; exact v.trans (by norm_num)
    have x0 : 0 ≤ real (AsIf.Atan.mag x) := by rw [r]; positivity
    generalize real (AsIf.Atan.mag x) = y at *
    have h1 := I0.I0_pos x0
    have h2 : W 0 y ≤ 1 := W_zero.1 ▸ W0_anti x0
    have h3 := add_one_le_exp (-y)
    have h4 : exp (-y)*1 ≤ W 0 y := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    exact nearest_one (by norm_num at *; linarith) (by norm_num at *; linarith)
  obtain ⟨C, R, T⟩ := cell_checks
  by_cases sp : isSpecial 0 (AsIf.Atan.mag x) = true
  · obtain ⟨s1, s2⟩ := (isSpecial_iff 0 _).mp sp
    rw [ite_eq_left rfl, m] at s1
    have nt : AsIf.Atan.mag x ∉ AsIf.I0e.hardWords := by
      intro h
      obtain ⟨l, hl, e⟩ := List.mem_map.mp h
      have b := (lookup_hit l hl).2.2
      rw [e] at b
      exact absurd sp (by rw [Bool.not_eq_true]; exact b)
    have n := wide_nearest (n := 0) (by norm_num) C R T specials_ok.1 (a := AsIf.Atan.mag x) (by omega) (by omega) nt
    rw [sp, cond_t] at n
    rwa [eq_closest s1 f ((isClosest_iff _).mpr s2)]
  rcases eq_main t f (by
    by_contra c
    push Not at c
    refine sp ((isSpecial_iff 0 _).mpr ⟨by rw [ite_eq_left rfl, m]; exact c.1, (isClosest_iff _).mp ?_⟩)
    simpa using c.2) with ⟨l, hl, e, r⟩ | ⟨n, r⟩
  · rw [r, e]; exact scaledEntry_nearest (by norm_num) (List.all_eq_true.mp table_ok _ hl)
  · rw [r]
    rcases Nat.lt_or_ge (x.toNat % 2^31) 0x41000000 with c | c
    · obtain ⟨e, v⟩ := near_value (a := AsIf.Atan.mag x) (by omega) (by omega)
      rw [e]
      exact small_nearest (K := 101) (by norm_num) (by norm_num) small_clears small_runs (by omega) (by omega) n (fun h => nearF_sound h) v
    · have q := wide_nearest (n := 0) (by norm_num) C R T specials_ok.1 (a := AsIf.Atan.mag x) (by omega) (by omega) n
      rw [show isSpecial 0 (AsIf.Atan.mag x) = false by rwa [Bool.not_eq_true] at sp, cond_f] at q
      rwa [show I0e.main (AsIf.Atan.mag x) = wideOut (wideP 0 (AsIf.Atan.mag x)) (AsIf.Atan.mag x) by
        unfold I0e.main
        rw [flt_nat (by omega) (by decide), decide_eq_false (by change ¬ (AsIf.Atan.mag x).toNat < 0x41000000; omega), cond_f]]

end AsIfReal.I0e

namespace AsIfReal
open Real AsIf AsIf.MathCore AsIf.EFT.Lane

/-- **`as_if_i0ef_cr` is correctly rounded.** For every finite `x`, zeros and subnormal numbers included, the result
is the binary32 number nearest to `e^(-|x|)*I_0 x`, ties to even. -/
theorem i0ef_correct {x : BitVec 32} (fx : finite x) : Nearest (exp (-|real x|)*besselI 0 (real x)) (as_if_i0ef_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have h := I0e.magnitude f
  have r : real (AsIf.Atan.mag x) = |real x| := Hypot1.real_mag x
  rw [r] at h
  unfold BesselI.W at h
  rcases abs_choice (real x) with c | c
  · rw [c] at h ⊢; exact h
  · rwa [show besselI 0 |real x| = besselI 0 (real x) by rw [c, BesselI.besselI_zero, pow_zero, one_mul]] at h

/-- Both infinities give `+0`, both zeros give 1, and a NaN gives the default NaN. -/
theorem i0ef_special : as_if_i0ef_cr 0x7f800000#32 = 0#32 ∧ as_if_i0ef_cr 0xff800000#32 = 0#32 ∧
    as_if_i0ef_cr 0#32 = 0x3f800000#32 ∧ as_if_i0ef_cr 0x80000000#32 = 0x3f800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_i0ef_cr x = 0x7fc00000#32 := by
  refine ⟨AsIf.I0e.eq_inf (by decide), AsIf.I0e.eq_inf (by decide), AsIf.I0e.eq_one (by decide), AsIf.I0e.eq_one (by decide), fun x h => ?_⟩
  rw [AsIf.I0e.eq_nan h]
  have nan : Fused.read AsIf.EFT.Lane.F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

end AsIfReal
