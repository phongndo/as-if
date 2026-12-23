import AsIfReal.SigmoidDeriv
import AsIf.MathCore.TanhDerivBranch
import AsIf.MathCore.TanhDerivTable

/-!
**The C function `as_if_tanh_derivf_cr` rounds the derivative of `tanh` correctly for every binary32 input.**

`tanh'(x) = 4*sigmoid'(2x)`, and the C function computes it so. Where `sigmoid'(2x)` has a normal result, the theorem for
`as_if_sigmoid_derivf_cr` carries over by two exponent steps. Below that its own spans decide.
-/

namespace AsIfReal.TanhDeriv
open AsIf AsIf.Hyp AsIf.Quot AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Quot
open AsIf.TanhDeriv AsIfReal.SigmoidDeriv
open AsIf.SigmoidDeriv (power)
open AsIf.Exp (LN taylor wordOf gapOf)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-! The function. -/

theorem tanh_has (x : ℝ) : HasDerivAt Real.tanh (4*bell (2*x)) x := by
  have c := cosh_pos x
  have d : HasDerivAt Real.tanh ((cosh x*cosh x - sinh x*sinh x)/cosh x^2) x := by
    have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) c.ne'
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    exact tanh_eq_sinh_div_cosh y
  convert d using 1
  have s := cosh_sq x
  have t := cosh_two_mul x
  have b : exp (2*x) + exp (-(2*x)) = 2*cosh (2*x) := by rw [cosh_eq]; ring
  unfold bell
  rw [b, t, show cosh x*cosh x - sinh x*sinh x = 1 by nlinarith, show 2*(cosh x^2 + sinh x^2) + 2 = 4*cosh x^2 by
    rw [s]; ring]
  field_simp

theorem deriv_eq (x : ℝ) : deriv Real.tanh x = 4*bell (2*x) := (tanh_has x).deriv

/-! Two exponent steps. -/

theorem mid_up {j : ℕ} (h : 2^23 ≤ j) : mid (j + 2^24) = 4*mid j := by
  have v {i : ℕ} (h : 2^23 ≤ i) : value F.n (i + 2^24) = 4*value F.n i := by
    rw [value_fields (by omega), value_fields h, show (i + 2^24) % 2^23 = i % 2^23 by omega,
      show (i + 2^24)/2^23 - 1 = (i/2^23 - 1) + 2 by omega, pow_add]
    ring
  unfold mid
  rw [show j + 2^24 + 1 = (j + 1) + 2^24 by ring, v h, v (by omega)]
  ring

/-- The words of the values between `2^-126` and `1/4`. -/
theorem normal_word {v : ℝ} {y : W} (N : Nearest v y) (lo : 17/16/2^126 < v) (hi : v ≤ 1/4) :
    2^23 < y.toNat ∧ y.toNat ≤ 0x3e800000 := by
  constructor
  · refine (N.2 (2^23) (by norm_num)).mpr (.inl (lt_of_le_of_lt ?_ lo))
    unfold cut
    rw [show mid (2^23) = 2^24 + 1 by decide +kernel, div_le_iff₀ (by positivity)]
    norm_num
  · by_contra n
    have c : (1:ℝ)/4 < cut 0x3e800000 := by
      unfold cut
      rw [show mid 0x3e800000 = 2^148+2^124 by decide +kernel, lt_div_iff₀ (by positivity)]
      norm_num
    rcases (N.2 0x3e800000 (by norm_num)).mp (by omega) with h | h
    · linarith
    · linarith [h.1]

/-- Rounding commutes with a factor 4 for normal results. -/
theorem four_times {v : ℝ} {y : W} (N : Nearest v y) (y1 : 2^23 < y.toNat) (y2 : y.toNat ≤ 0x3e800000) :
    Nearest (4*v) (y + 0x01000000#32) := by
  have order {a b : ℕ} (h : a ≤ b) : cut a ≤ cut b := by
    have : (mid a : ℝ) ≤ mid b := by exact_mod_cast mid_mono h
    unfold cut; gcongr
  have w : (y + 0x01000000#32).toNat = y.toNat + 2^24 := by
    rw [BitVec.toNat_add, show (0x01000000#32 : W).toNat = 2^24 by rfl]; omega
  refine ⟨by omega, fun i hi' => ?_⟩
  rw [w]
  by_cases c : 2^23 + 2^24 ≤ i
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2^24 := ⟨i - 2^24, by omega⟩
    have e : cut (j + 2^24) = 4*cut j := by
      unfold cut
      rw [mid_up (by omega)]; push_cast; ring
    rw [e, show (j + 2^24) % 2 = j % 2 by omega]
    have n := N.2 j (by omega)
    constructor
    · intro h
      rcases n.mp (by omega) with a | a
      · left; linarith
      · right; exact ⟨by linarith [a.1], a.2⟩
    · intro h
      have := n.mpr (by
        rcases h with a | a
        · left; linarith
        · right; exact ⟨by linarith [a.1], a.2⟩)
      omega
  · refine iff_of_true (by omega) (.inl ?_)
    refine (order (show i ≤ 2^23 + 2^24 by omega)).trans_lt ?_
    have e : cut (2^23 + 2^24) = 4*cut (2^23) := by unfold cut; rw [mid_up le_rfl]; push_cast; ring
    rw [e]
    rcases (N.2 (2^23) (by norm_num)).mp y1 with a | a
    · linarith
    · exact absurd a.2 (by norm_num)

/-! Ranges. -/

theorem rooms : 0.762/2^48 + ((17 + 5*2^7)*factor 17 + 26.16)/2^48 ≤ (1:ℝ)/2^32 ∧
    0.762/2^48 + 1.01/2^46 + ((17 + 5*2^7)*factor 17 + 26.16)/2^48 < (0.999*rate/2^50 : ℝ) := by
  norm_num [factor, rate]

theorem quarter (x : ℝ) : bell x ≤ 1/4 := by
  have a := add_one_le_exp x
  have b := add_one_le_exp (-x)
  unfold bell
  rw [div_le_iff₀ (by linarith)]; linarith

/-- The doubled argument as a real number. -/
theorem real_double {a : W} (h1 : 0x00800000 ≤ a.toNat) (h2 : a.toNat < 0x7f000000) :
    real (a + 0x00800000#32) = 2*real a := by
  unfold real
  rw [(doubled h1 h2).2.1]; push_cast; ring

/-- **The ordinary results.** `b` is the word of the doubled argument. -/
theorem ordinary_rounds {b : W} (fb : finite b) (low : b.toNat < 2^31) (h1 : 0x39000000 ≤ b.toNat)
    (h2 : b.toNat < 0x42d2b77d) (soft : b.toNat < 0x42ae8000 → b ∉ AsIf.SigmoidDeriv.hardWords) :
    Nearest (4*bell (real b)) (power 2#32 b) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := b) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt low] at hg hs
  have g17 : 17 ≤ g := by omega
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := SinhOver.inputs hX (by omega) (by omega)
  have x128 := SinhOver.below_128 g17 X2
  have S : ((TanhDeriv.start : ℤ) : ℝ)/2^17*2^17 = TanhDeriv.start := by field_simp
  by_cases c : b.toNat < 0x42ae8000
  · -- `sigmoid'` is normal.
    obtain ⟨N, V, NV, N4⟩ := SigmoidDeriv.ordinary_rounds fb low h1 (by omega) (soft c)
    have p := (positive_real (X := ((TanhDeriv.start : ℤ) : ℝ)/2^17) start_high S (by
      unfold TanhDeriv.start; push_cast; norm_num [abs_le])).2
    have at' := (means 0 17 TanhDeriv.start _ (by unfold TanhDeriv.start; push_cast; norm_num) S _ _).1 p
    dsimp only at at'
    rw [pow_zero, one_mul] at at'
    have le : real b ≤ ((TanhDeriv.start : ℤ) : ℝ)/2^17 := by
      have small : value AsIf.EFT.Lane.F.n b.toNat ≤ 0xae8000*2^132 := by
        rw [show 0xae8000*2^132 = value AsIf.EFT.Lane.F.n 0x42ae8000 by decide +kernel]; exact value_le.mpr c.le
      have v := val_code b
      rw [Nat.mod_eq_of_lt low] at v
      have v2 := v.2.1 low
      unfold real TanhDeriv.start
      rw [div_le_iff₀ (by positivity)]
      have : ((val b : ℤ) : ℝ) ≤ ((0xae8000*2^132 : ℤ) : ℝ) := by exact_mod_cast (by omega : val b ≤ 0xae8000*2^132)
      refine this.trans (le_of_eq ?_)
      push_cast; norm_num
    have big : 17/16/2^126 < bell (real b) := by
      refine lt_of_lt_of_le (lt_of_le_of_lt (le_of_eq ?_) at') (bell_anti X0.le le)
      push_cast; norm_num
    obtain ⟨y1, y2⟩ := normal_word N big (quarter _)
    -- The computed value rounds to the same word.
    rw [N4.unique (four_times NV y1 y2)]
    exact four_times N y1 y2
  · have g17' : g = 17 := by omega
    subst g17'
    obtain ⟨m0, m1, hm, top⟩ := factor_ok X0.le X2
    obtain ⟨V, N, hV⟩ := power_value fb (by omega) (e := 7) (by omega) (size_bound e (by omega) (by omega)) X0 x128
      m0 m1 hm top
    obtain ⟨r1, r2⟩ := rooms
    have N2 := N 2#32 (by decide) (by decide)
    rw [show (2#32 : W).toInt.toNat = 2 by decide] at N2
    have four : (2:ℝ)^2 = 4 := by norm_num
    have hV' : |2^2*V - 2^2*bell (real b)| ≤ ((17 + 5*2^7)*factor 17 + 26.16)/2^48*(2^2*bell (real b)) := by
      rw [← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2^2 by norm_num), mul_left_comm]
      gcongr
    rw [← four]
    change Nearest ((fun X => 2^2*bell X) (real b)) _
    obtain ⟨r, mem, rg, lo, hi⟩ := find_span (s := s) (by unfold TanhDeriv.start; omega) (by unfold limit; omega)
    obtain ⟨swept, points, ok⟩ := all_spans r mem
    have fit := List.all_eq_true.mp spans_fit r mem
    simp only [spanFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
    obtain ⟨⟨⟨⟨-, e1⟩, e2⟩, l0⟩, h24⟩ := fit
    simp only [Quot.Span.ok, Bool.and_eq_true] at ok
    obtain ⟨⟨sound, o1⟩, o2⟩ := ok
    have hX' : real b*2^r.g = s := by rw [rg]; exact hX
    have w' : wordOf r.g s = b := by rw [rg]; exact w
    obtain ⟨b1, b2⟩ := SigmoidDeriv.binade (j := 2) (by omega) hX' l0 h24 lo hi o1 o2
    refine Quot.span_nearest (means 2) (den_ne 2) X0 x128 hX' (by omega) (by omega) swept points sound lo hi w'
      (by simp) (fun p h => fast_sound h) (by have := bell_pos (real b); positivity) b1 b2 (SigmoidDeriv.cell_near 2 x128)
      hV' r1 ?_ N2
    rw [e1, e2]; exact r2

/-- The result 0, for a doubled argument from `105.35` on. -/
theorem high_value {b : W} (h : 0x42d2b77d ≤ b.toNat) (h' : b.toNat < 2^31) : 4*bell (real b) ≤ 1/2^150*(1 - 1/2^20) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 0xd2b77d*2^132 ≤ val b := by
    have c := (val_code b).1
    have d := (val_code b).2.1 h'
    have : value F.n 0x42d2b77d ≤ value F.n (b.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42d2b77d = 0xd2b77d*2^132 by decide +kernel, ← c] at this
    omega
  have X : ((limit : ℤ) : ℝ)/2^17 ≤ real b := by
    unfold real limit
    rw [le_div_iff₀ T]
    have : ((0xd2b77d*2^132 : ℤ) : ℝ) ≤ (val b : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have X0 : 0 < ((limit : ℤ) : ℝ)/2^17 := by unfold limit; push_cast; positivity
  refine (show _ ≤ 4*bell (((limit : ℤ) : ℝ)/2^17) by gcongr; exact bell_anti X0.le X).trans ?_
  have p := (positive_real (X := ((limit : ℤ) : ℝ)/2^17) limit_low (by field_simp) (by
    rw [abs_of_pos X0]; unfold limit; push_cast; norm_num)).2
  rw [Quot.mix_neg] at p
  have := (means 2 17 limit _ X0 (by field_simp) (2^20 - 1) 170).2 (by linarith)
  dsimp only at this
  rw [show (2:ℝ)^2 = 4 by norm_num] at this
  refine this.le.trans (le_of_eq ?_)
  push_cast; norm_num

theorem high_rounds {b : W} (h : 0x42d2b77d ≤ b.toNat) (h' : b.toNat < 2^31) : Nearest (4*bell (real b)) 0#32 := by
  have := high_value h h'
  exact nearest_zero (by norm_num at this ⊢; linarith)

/-- Between the underflow of the function and the branch for it, the arithmetic underflows. -/
theorem tail_zero {b : W} (fb : finite b) (h : 0x42d2b77d ≤ b.toNat) (h' : b.toNat < 0x42d40000) :
    power 2#32 b = 0#32 := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := b) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show b.toNat < 2^31 by omega)] at hg hs
  have g17 : g = 17 := by omega
  subst g17
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := SinhOver.inputs hX (by omega) (by omega)
  obtain ⟨m0, m1, hm, top⟩ := factor_ok X0.le X2
  obtain ⟨V, N, hV⟩ := power_value fb (by omega) (e := 7) (by omega) (size_bound e (by omega) (by omega)) X0
    (X2.trans (by norm_num)) m0 m1 hm top
  have N2 := N 2#32 (by decide) (by decide)
  rw [show (2#32 : W).toInt.toNat = 2 by decide, show (2:ℝ)^2 = 4 by norm_num] at N2
  refine N2.unique (nearest_zero ?_)
  have small := high_value h (by omega)
  have F0 := bell_pos (real b)
  have c : ((17:ℝ) + 5*2^7)*factor 17 + 26.16 ≤ 700 := by norm_num [factor]
  have := (abs_le.mp hV).2
  have d : (((17:ℝ) + 5*2^7)*factor 17 + 26.16)/2^48*bell (real b) ≤ 700/2^48*bell (real b) := by gcongr
  norm_num at this d small ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) : Nearest (4*bell (2*|real x|)) (as_if_tanh_derivf_cr x) := by
  have m := hard_mag h
  have ok := List.all_eq_true.mp entries_ok _ m
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨ok, even⟩ := ok
  have same : as_if_tanh_derivf_cr x = as_if_tanh_derivf_cr (x &&& 0x7fffffff#32) := by
    have e := mag_eq x
    have lt := x.isLt
    by_cases s : x.toNat < 2^31
    · exact congrArg _ (BitVec.eq_of_toNat_eq (by rw [e]; omega))
    · rw [← even]; refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_add, e, show (0x80000000#32).toNat = 2^31 by rfl]; omega
  rw [same, ← mag_real]
  generalize x &&& 0x7fffffff#32 = a at *
  unfold hardOk at ok
  extract_lets g s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e, g18, hg⟩, b⟩ := ok
  have hX := word_real hg e
  obtain ⟨X0, -, X2⟩ := SinhOver.inputs hX (by omega) (by omega)
  have hX' : 2*real a*2^(g-1) = s := by
    have p : (2:ℝ)^g = 2^(g-1)*2 := by rw [← pow_succ]; congr 1; omega
    rw [← hX, p]; ring
  have le : 2*real a ≤ 128 := by
    refine SinhOver.below_128 (g := g-1) (by omega) ?_
    calc 2*real a ≤ 2*(2^24/2^g) := by gcongr
      _ = 2^24/2^(g-1) := by
        have p : (2:ℝ)^g = 2^(g-1)*2 := by rw [← pow_succ]; congr 1; omega
        rw [p]; field_simp
  have := AsIfReal.Quot.nearest_of_right (means 2) (by positivity) hX' le b
  rwa [show (2:ℝ)^2 = 4 by norm_num] at this

/-- `|x| < 2^-13`. -/
theorem tiny_rounds {x : W} (h : x.toNat % 2^31 < 0x39000000) : Nearest (4*bell (2*real x)) 0x3f800000#32 := by
  obtain ⟨lo, hi⟩ := near_quarter (X := 2*real x) (by
    have := SigmoidDeriv.tiny_size h
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    norm_num at this ⊢; linarith)
  exact nearest_one (by norm_num at lo ⊢; linarith) (by norm_num at hi ⊢; linarith)

end AsIfReal.TanhDeriv

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.TanhDeriv AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.TanhDeriv
open AsIfReal.SigmoidDeriv (bell bell_abs)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-- **`as_if_tanh_derivf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the result is
the binary32 number nearest to the derivative of `tanh`, ties to even, with gradual underflow. -/
theorem tanh_derivf_correct {x : BitVec 32} (fx : finite x) :
    Nearest (deriv Real.tanh (real x)) (as_if_tanh_derivf_cr x) := by
  have f := Exp.fields fx
  have fa := mag_finite fx
  have ra := mag_real x
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  rw [TanhDeriv.deriv_eq, of_number (by omega)]
  by_cases tiny : x.toNat % 2^31 < 0x39000000
  · rw [of_tiny (by omega)]; exact tiny_rounds tiny
  rw [← bell_abs, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  -- The word of `2|x|`.
  by_cases top : 0x42540000 ≤ x.toNat % 2^31
  · rw [of_high (by omega) (by omega), ← ra]
    by_cases huge : (x &&& 0x7fffffff#32).toNat < 0x7f000000
    · have w := (doubled (a := x &&& 0x7fffffff#32) (by omega) huge).1
      rw [← real_double (by omega) huge]
      exact high_rounds (by omega) (by omega)
    · -- Here `2|x|` overflows, but the function decreases.
      have big : (2:ℝ)^10 ≤ real (x &&& 0x7fffffff#32) := by
        have T : (0:ℝ) < 2^149 := by positivity
        have c := val_code (x &&& 0x7fffffff#32)
        rw [Nat.mod_eq_of_lt (by omega)] at c
        have d := c.2.1 (by omega)
        have e : value F.n 0x44800000 ≤ value F.n (x &&& 0x7fffffff#32).toNat := value_le.mpr (by omega)
        rw [show value F.n 0x44800000 = 2^159 by decide +kernel] at e
        unfold real
        rw [le_div_iff₀ T]
        have : ((2^159 : ℤ) : ℝ) ≤ (val (x &&& 0x7fffffff#32) : ℝ) := by exact_mod_cast (by omega : (2^159 : ℤ) ≤ val (x &&& 0x7fffffff#32))
        refine le_trans (le_of_eq ?_) this
        push_cast; norm_num
      have base := high_value (b := 0x42d40000#32) (by decide) (by decide)
      have r106 : real 0x42d40000#32 = 106 := by
        unfold real; rw [show val 0x42d40000#32 = 106*2^149 by decide +kernel]; push_cast; norm_num
      rw [r106] at base
      have := SigmoidDeriv.bell_anti (x := 106) (y := 2*real (x &&& 0x7fffffff#32)) (by norm_num) (by norm_num at big ⊢; linarith)
      exact nearest_zero (by norm_num at base this ⊢; linarith)
  by_cases hard : x ∈ hardWords
  · rw [← of_number (by omega)]; exact hard_rounds hard
  obtain ⟨w, -, -⟩ := doubled (a := x &&& 0x7fffffff#32) (by omega) (by omega)
  have fb : finite ((x &&& 0x7fffffff#32) + 0x00800000#32) := by unfold finite; rw [F_sign, F_inf]; omega
  rw [AsIf.TanhDeriv.ordinary (by omega) (by omega) hard, ← ra, ← real_double (by omega) (by omega),
    AsIf.TanhDeriv.outcome_eq (by omega) (by omega)]
  by_cases high : 0x42d2b77d ≤ ((x &&& 0x7fffffff#32) + 0x00800000#32).toNat
  · rw [tail_zero fb high (by omega)]
    exact high_rounds high (by omega)
  · refine TanhDeriv.ordinary_rounds fb (by omega) (by omega) (by omega) fun small h => hard ?_
    -- A hard case of `sigmoid'` here is one of `tanh'`.
    have m := AsIf.SigmoidDeriv.hard_mag h
    have idem : ((x &&& 0x7fffffff#32) + 0x00800000#32) &&& 0x7fffffff#32 = (x &&& 0x7fffffff#32) + 0x00800000#32 :=
      BitVec.eq_of_toNat_eq (by rw [mag_eq]; omega)
    rw [idem] at m
    have d := List.all_eq_true.mp hard_double _ m
    rw [Bool.or_eq_true, decide_eq_true_eq, BitVec.add_sub_cancel] at d
    have m := List.contains_iff_mem.mp (d.resolve_right (by omega))
    exact hard_both (List.mem_of_mem_take m)

/-- The remaining inputs: both infinities give `+0`, and a NaN gives a NaN. -/
theorem tanh_derivf_special : as_if_tanh_derivf_cr 0x7f800000#32 = 0#32 ∧
    as_if_tanh_derivf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_tanh_derivf_cr x).toNat % 2^31 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · rw [of_number (by decide), show (0x7f800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  · rw [of_number (by decide), show (0xff800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  rw [AsIf.TanhDeriv.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
