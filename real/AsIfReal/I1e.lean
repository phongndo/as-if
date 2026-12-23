import AsIfReal.BesselITiny
import AsIfReal.I1
import AsIf.MathCore.I1eAll

/-!
**The C function `as_if_i1ef_cr` rounds `e^(-|x|)*I_1 x` correctly for every binary32 input.**
`besselI` is defined in `BesselI.lean` by its power series.
-/

namespace AsIfReal.I1e
open Real
open AsIf AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselI AsIf.I1e Softsign
open AsIf.MathCore hiding W
open AsIfReal.BesselI hiding F
open AsIfReal.Erf (Fit)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 20000

theorem half_le {x : ℝ} (h : 0 ≤ x) : x/2 ≤ besselI 1 x := by
  rw [besselI_eq, pow_one]
  have := F_ge 1 (z := x^2/4) (by positivity)
  rw [Nat.factorial_one, Nat.cast_one, div_one] at this
  exact le_mul_of_one_le_right (by positivity) this

/-- The value that the code rounds below 8. -/
theorem near_value {a : BitVec 32} (lo : 100*2^23 ≤ a.toNat) (hi : a.toNat < 0x41000000) :
    I1e.main a = nearOut (AsIf.I1.nearPart (segOf a) a) a ∧
    ∃ V, Nearest V (nearOut (AsIf.I1.nearPart (segOf a) a) a) ∧ |V - W 1 (real a)| ≤ smallErr 1 (binOf a) (real a) := by
  obtain ⟨g, m, g1, g2, m1, m2, e, hg, hm, r, fa⟩ := code_parts (a := a) (by omega) (by omega)
  have m1R : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m2R : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have c8 : flt a 0x41000000#32 = true := by
    rw [flt_nat (by omega) (by decide), decide_eq_true_eq]; exact hi
  have c4 : flt a 0x40800000#32 = decide (a.toNat < 0x40800000) := flt_nat (by omega) (by decide)
  have c6 : flt a 0x40c00000#32 = decide (a.toNat < 0x40c00000) := flt_nat (by omega) (by decide)
  unfold I1e.main AsIf.I1.nearSum smallErr
  rw [c8, cond_t, c4, c6]
  have x0 : 1/2^27 ≤ real a := by
    rw [r]
    calc (1:ℝ)/2^27 = 2^23/2^50 := by norm_num
      _ ≤ (m:ℝ)/2^g := by gcongr <;> [norm_num; omega]
  have p0 : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have one := half_le p0.le
  rcases Nat.lt_or_ge a.toNat 0x40800000 with h | h
  · obtain ⟨k, s, mem, h1, h2, -, b1⟩ := span_at (by omega) h
    have rng := List.all_eq_true.mp spans_range _ mem
    simp only [Span.range, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at rng
    obtain ⟨⟨⟨-, s4⟩, se⟩, e7⟩ := rng
    have se : (s.b:ℝ) ≤ 2^s.e := by exact_mod_cast se
    have s4 : (s.b:ℝ) ≤ 4 := by exact_mod_cast s4
    have k129 : ¬ ((1:ℕ) = 0 ∨ 129 ≤ binOf a) := by rw [binOf, ite_eq_left (by omega)]; omega
    obtain ⟨-, A, D, V, F, v, top, big, δA, A0, A1, room⟩ := span_values mem fa ((by norm_num : (1:ℝ)/2^40 ≤ 1/2^27).trans x0) h1 h2
    rw [show segOf a = 0 by rw [segOf, ite_eq_left h], decide_eq_true h, cond_t, ite_eq_right k129, b1]
    refine ⟨rfl, ?_⟩
    have room := span_room room
    have E := exp_le_exp.mpr (neg_le_neg h1)
    have E0 := exp_pos (-(s.a:ℝ))
    have A' : 0 < A := lt_of_lt_of_le (by positivity) A0
    obtain ⟨G, w⟩ := span_product fa x0 (h2.trans s4) A0 A1 F v
    rw [show (s.B1:ℝ)*real a/2^48 = (s.B1*real a)/2^48 by ring]
    have I : besselI 1 (real a) = real a*(BesselI.F 1 (real a^2/4)/2) := by rw [besselI_eq, pow_one]; ring
    have w : |dv (I1.nearPart 0 a) - besselI 1 (real a)| ≤ (D + 202/100*A)*real a/2^48 := by rw [I]; exact w
    refine near_scaled_value (e := s.e) (c := exp (-(s.a:ℝ))) (q := exp (-(s.a:ℝ))*(real a*V)) (n := 1) fa p0 (h2.trans se) e7 G
      ?_ ?_ ?_ ?_ w E ?_ ?_
    · calc (1:ℝ)/2^40 ≤ 1/2^10*(1/2^27)*1 := by norm_num
        _ ≤ A*real a*(1+1/2^19) := by gcongr; norm_num
    · calc A*real a*(1+1/2^19) ≤ 2^7*4*(1+1/2^19) := by gcongr; exact h2.trans s4
        _ ≤ 2^10 := by norm_num
    · rw [I]
      have := mul_le_mul_of_nonneg_right big p0.le
      generalize BesselI.F 1 (real a^2/4)/2 = f at *
      have : 0 < A*real a := mul_pos A' p0
      norm_num at *; linarith
    · have := mul_le_mul_of_nonneg_right δA p0.le
      have : 0 < A*real a := mul_pos A' p0
      norm_num at *; linarith
    · unfold W
      rw [I]
      exact mul_le_mul E (mul_le_mul_of_nonneg_left top p0.le) (by rw [← I]; linarith) E0.le
    · have t := mul_le_mul_of_nonneg_right room p0.le
      have : 0 < exp (-(s.a:ℝ))*(A*real a) := mul_pos E0 (mul_pos A' p0)
      norm_num at *; linarith
  · have g21 : g = 21 := by omega
    subst g21
    rw [decide_eq_false (by omega), cond_f]
    obtain ⟨-, -, -, q4, q6⟩ := corners
    rcases Nat.lt_or_ge a.toNat 0x40c00000 with h' | h'
    · have m3 : (m:ℝ) ≤ 3*2^22 := by exact_mod_cast (by omega : m ≤ 3*2^22)
      have l4 : 4 ≤ real a := by rw [r, le_div_iff₀ (by positivity)]; linarith
      have u6 : real a ≤ 6 := by rw [r, div_le_iff₀ (by positivity)]; linarith
      obtain ⟨-, F, v⟩ := mid_value m1 m2 e l4 u6
      rw [show segOf a = 1 by rw [segOf, ite_eq_right (by omega), ite_eq_left h'], decide_eq_true h', cond_t,
        ite_eq_left (show (1:ℕ) = 0 ∨ 129 ≤ binOf a from .inr (by rw [binOf, ite_eq_left h']; omega)),
        show errOf 1 (binOf a) = 31 by rw [binOf, ite_eq_left h', show a.toNat/2^23 = 129 by omega]; rfl]
      exact ⟨rfl, near_scaled_value (e := 3) (n := 1) fa p0 (u6.trans (by norm_num)) (by norm_num) F (by norm_num) (by norm_num)
        (by linarith) (by norm_num) v (exp_cuts.2.1 l4)
        ((W1_anti4 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr l4) l4).trans q4) (by norm_num)⟩
    · have m3 : 3*2^22 ≤ (m:ℝ) := by exact_mod_cast (by omega : 3*2^22 ≤ m)
      have l6 : 6 ≤ real a := by rw [r, le_div_iff₀ (by positivity)]; linarith
      have u8 : real a ≤ 8 := by rw [r, div_le_iff₀ (by positivity)]; linarith
      obtain ⟨-, F, v⟩ := high_value m1 m2 e l6 u8
      rw [show segOf a = 2 by rw [segOf, ite_eq_right (by omega), ite_eq_right (by omega)], decide_eq_false (by omega), cond_f,
        ite_eq_left (show (1:ℕ) = 0 ∨ 129 ≤ binOf a from .inr (by rw [binOf, ite_eq_right (by omega)]; norm_num)),
        show errOf 1 (binOf a) = 27 by rw [binOf, ite_eq_right (by omega)]; rfl]
      exact ⟨rfl, near_scaled_value (e := 3) (n := 1) fa p0 (u8.trans (by norm_num)) (by norm_num) F (by norm_num) (by norm_num)
        (by linarith) (by norm_num) v (exp_cuts.2.2 l6)
        ((W1_anti4 (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) l6).trans q6) (by norm_num)⟩

/-- The checks of the cells and of the listed inputs, one cell at a time. -/
theorem cell_checks : (∀ i < 392, WideClear 1 i (widePieces i)) ∧ (∀ i < 392, wideRuns 1 i (widePieces i) AsIf.I1e.hardWords = true) ∧
    ∀ i < 392, 376 ≤ i → tailRuns 1 i (widePieces i) = true :=
  ⟨fun i h => wide_clears (i/8) (List.mem_range.mpr (by omega)) i rfl, fun i h => wide_runs (i/8) (List.mem_range.mpr (by omega)) i rfl,
    fun i h h' => tail_runs (i/8) (by rw [List.mem_range'_1]; omega) i rfl⟩

/-! ### Small arguments -/

theorem W1_tiny {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1/2^12) : x/2*(1-x) ≤ W 1 x ∧ W 1 x < x/2 := by
  obtain ⟨b1, b2⟩ := I1.half_near h0 h1
  have e0 := exp_pos (-x)
  have e1 := add_one_le_exp (-x)
  have e2 : exp (-x)*(1+x) ≤ 1 := by
    calc exp (-x)*(1+x) ≤ exp (-x)*exp x := by gcongr; linarith [add_one_le_exp x]
      _ = 1 := by rw [← exp_add]; simp
  unfold BesselI.W
  constructor
  · calc x/2*(1-x) ≤ x/2*exp (-x) := by gcongr; linarith
      _ ≤ besselI 1 x*exp (-x) := by gcongr
      _ = _ := mul_comm _ _
  · have sq : x^2/6 < x := by
      rw [pow_two]
      have : x*x ≤ x*(1/2^12) := by gcongr
      norm_num at *; linarith
    calc exp (-x)*besselI 1 x ≤ exp (-x)*(x/2*(1+x^2/6)) := by gcongr
      _ < exp (-x)*(x/2*(1+x)) := by gcongr
      _ = x/2*(exp (-x)*(1+x)) := by ring
      _ ≤ x/2*1 := by gcongr
      _ = x/2 := mul_one _

/-- The smallest numbers are halved, and ties go to zero. -/
theorem tiny_nearest {x y : BitVec 32} (lo : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x1000000)
    (hy : y.toNat = x.toNat % 2^31/2) : Nearest (W 1 (real (AsIf.Atan.mag x))) y := by
  have m := AsIf.Atan.mag_toNat x
  have r := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  rw [m, value_low (by omega)] at r
  generalize x.toNat % 2^31 = k at *
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have k2 : (k:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : k ≤ 2^24)
  generalize real (AsIf.Atan.mag x) = t at *
  have t0 : 0 < t := by rw [r]; positivity
  have t1 : t ≤ 1/2^125 := by rw [r, div_le_iff₀ (by positivity)]; exact k2.trans (le_of_eq (by norm_num))
  obtain ⟨b1, b2⟩ := W1_tiny t0 (t1.trans (by norm_num))
  have half : t/2*2^150 = k := by rw [r]; field_simp
  have g1 := mul_le_mul_of_nonneg_right b1 (show (0:ℝ) ≤ 2^150 by positivity)
  have g2 := mul_lt_mul_of_pos_right b2 (show (0:ℝ) < 2^150 by positivity)
  rw [half] at g2
  rw [show t/2*(1-t)*2^150 = t/2*2^150*(1-t) by ring, half] at g1
  have small : (k:ℝ)*t ≤ 1/2 := by
    calc (k:ℝ)*t ≤ 2^24*(1/2^125) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨c, hc⟩ : ∃ c, c = k/2 := ⟨_, rfl⟩
  have c1 : 2*(c:ℝ) ≤ k := by exact_mod_cast (by omega : 2*c ≤ k)
  have c2 : (k:ℝ) ≤ 2*c+1 := by exact_mod_cast (by omega : k ≤ 2*c+1)
  exact Sqrt1pm1.nearest_unit (c := c) (by omega) (by omega) (by linarith) (by linarith)

/-- The result of the code up to `2^-27`. -/
theorem half_nearest {a : BitVec 32} (lo : 0x1000000 ≤ a.toNat) (hi : a.toNat < 0x32000000) : Nearest (W 1 (real a)) (I1e.main a) := by
  obtain ⟨o, f, r, x0, x1⟩ := tiny_out (a := a) (by omega) hi
  have c8 : flt a 0x41000000#32 = true := by
    rw [flt_nat (by omega) (by decide), decide_eq_true_eq]; change a.toNat < 0x41000000; omega
  have c4 : flt a 0x40800000#32 = true := by
    rw [flt_nat (by omega) (by decide), decide_eq_true_eq]; change a.toNat < 0x40800000; omega
  have e : I1e.main a = BitVec.ofNat 32 (a.toNat - 2^23) := by
    unfold I1e.main AsIf.I1.nearSum
    rw [c8, cond_t, c4, cond_t, o]
  rw [e]
  obtain ⟨b1, b2⟩ := W1_tiny x0 (x1.trans (by norm_num))
  have near : |W 1 (real a) - real (BitVec.ofNat 32 (a.toNat - 2^23))| < 1/2^25 * |real (BitVec.ofNat 32 (a.toNat - 2^23))| := by
    rw [r, abs_of_pos (show 0 < real a/2 by linarith), abs_sub_comm, abs_of_pos (by linarith)]
    have : real a/2*real a ≤ real a/2*(1/2^27) := by gcongr
    norm_num at *; linarith
  rcases Hypot1.rounds_close f near with n | n
  · exact n.2
  · exact absurd n.1 (not_lt.mpr (W_pos 1 x0).le)

/-! ### The final theorem -/

/-- The result for `|x|`, and its sign. -/
theorem parts {x : BitVec 32} (f : x.toNat % 2^31 < 0x7f800000) (z : x.toNat % 2^31 ≠ 0) :
    ∃ y, Nearest (W 1 (real (AsIf.Atan.mag x))) y ∧ as_if_i1ef_cr x = AsIf.Atan.sign x ||| y := by
  have m := AsIf.Atan.mag_toNat x
  have small : (AsIf.Atan.mag x).toNat < 2^31 := by omega
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x1000000 with t | t
  · obtain ⟨y, hy, e⟩ := eq_tiny z t
    exact ⟨y, tiny_nearest z t hy, e⟩
  obtain ⟨C, R, T⟩ := cell_checks
  by_cases sp : isSpecial 1 (AsIf.Atan.mag x) = true
  · obtain ⟨s1, s2⟩ := (isSpecial_iff 1 _).mp sp
    rw [ite_eq_right (by norm_num), m] at s1
    have nt : AsIf.Atan.mag x ∉ AsIf.I1e.hardWords := by
      intro h
      obtain ⟨l, hl, e⟩ := List.mem_map.mp h
      have b := (lookup_hit l hl 0#32).2.2
      rw [e] at b
      exact absurd sp (by rw [Bool.not_eq_true]; exact b)
    have n := wide_nearest (n := 1) (by norm_num) C R T specials_ok.2 (a := AsIf.Atan.mag x) (by omega) (by omega) nt
    rw [sp, cond_t] at n
    exact ⟨_, n, eq_closest s1 f ((isClosest_iff _).mpr s2)⟩
  rcases eq_main t f (by
    by_contra c
    push Not at c
    refine sp ((isSpecial_iff 1 _).mpr ⟨by rw [ite_eq_right (by norm_num), m]; exact c.1, (isClosest_iff _).mp ?_⟩)
    simpa using c.2) with ⟨l, hl, e, r⟩ | ⟨n, r⟩
  · refine ⟨_, ?_, r⟩
    rw [e]; exact scaledEntry_nearest (by norm_num) (List.all_eq_true.mp table_ok _ hl)
  · refine ⟨_, ?_, r⟩
    rcases Nat.lt_or_ge (x.toNat % 2^31) 0x32000000 with c | c
    · exact half_nearest (by omega) (by omega)
    rcases Nat.lt_or_ge (x.toNat % 2^31) 0x41000000 with c' | c'
    · obtain ⟨e, v⟩ := near_value (a := AsIf.Atan.mag x) (by omega) (by omega)
      rw [e]
      exact small_nearest (K := 100) (by norm_num) (by norm_num) small_clears small_runs (by omega) (by omega) n (fun h => nearF_sound h) v
    · have q := wide_nearest (n := 1) (by norm_num) C R T specials_ok.2 (a := AsIf.Atan.mag x) (by omega) (by omega) n
      rw [show isSpecial 1 (AsIf.Atan.mag x) = false by rwa [Bool.not_eq_true] at sp, cond_f] at q
      rwa [show I1e.main (AsIf.Atan.mag x) = wideOut (wideP 1 (AsIf.Atan.mag x)) (AsIf.Atan.mag x) by
        unfold I1e.main
        rw [flt_nat (by omega) (by decide), decide_eq_false (by change ¬ (AsIf.Atan.mag x).toNat < 0x41000000; omega), cond_f]]

end AsIfReal.I1e

namespace AsIfReal
open Real AsIf AsIf.MathCore AsIf.EFT.Lane
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- **`as_if_i1ef_cr` is correctly rounded.** For every finite `x`, subnormal numbers included, the result is the
binary32 number nearest to `e^(-|x|)*I_1 x`, ties to even. A zero is returned with its sign. -/
theorem i1ef_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_i1ef_cr x = x) ∨ Rounds (exp (-|real x|)*besselI 1 (real x)) (as_if_i1ef_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by rw [m]; exact Nat.mod_lt _ (by norm_num))
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := real_sign x
  by_cases z : x.toNat % 2^31 = 0
  · refine .inl ⟨?_, AsIf.I1e.eq_zero z⟩
    rw [m, z, show Grid.value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div] at rm
    rw [sg, rm]; simp
  right
  obtain ⟨y, n, e⟩ := I1e.parts f z
  have p : 0 < real (AsIf.Atan.mag x) := by
    have c : ¬ Grid.value F.n (AsIf.Atan.mag x).toNat ≤ Grid.value F.n 0 := fun c =>
      z (by rw [← m]; exact Nat.le_zero.mp (AsIf.EFT.Lane.value_le.mp c))
    have : 0 < Grid.value F.n (AsIf.Atan.mag x).toNat := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le c)
    rw [rm]; positivity
  have wp : 0 < BesselI.W 1 (real (AsIf.Atan.mag x)) := BesselI.W_pos (x := real (AsIf.Atan.mag x)) 1 p
  have r := rounds_flip wp n (AsIf.Sincos.neg? x)
  rw [e, show AsIf.Atan.sign x = AsIf.Sincos.signWord (AsIf.Sincos.neg? x) from AsIf.Sincos.sign_word x,
    AsIf.Sincos.or_sign (by have := n.1; omega), sg]
  unfold BesselI.W at r
  split at r <;> rename_i c
  · rwa [ite_eq_left c, abs_neg, abs_of_pos p, BesselI.besselI_zero, pow_one, neg_one_mul, mul_neg]
  · rwa [ite_eq_right c, abs_of_pos p]

/-- An infinity gives a zero with its sign, a zero is returned, and a NaN gives the default NaN. -/
theorem i1ef_special : as_if_i1ef_cr 0x7f800000#32 = 0#32 ∧ as_if_i1ef_cr 0xff800000#32 = 0x80000000#32 ∧
    as_if_i1ef_cr 0#32 = 0#32 ∧ as_if_i1ef_cr 0x80000000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_i1ef_cr x = 0x7fc00000#32 := by
  refine ⟨(AsIf.I1e.eq_inf (by decide)).trans (by decide), (AsIf.I1e.eq_inf (by decide)).trans (by decide),
    AsIf.I1e.eq_zero (by decide), AsIf.I1e.eq_zero (by decide), fun x h => ?_⟩
  rw [AsIf.I1e.eq_nan h]
  have nan : Fused.read AsIf.EFT.Lane.F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

end AsIfReal
