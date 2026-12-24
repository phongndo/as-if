import AsIf.Math64.Source.Atanh
import AsIfReal.Math64.ArcCore
import AsIfReal.Math64.LogDd

/-!
**`as_if_atanh_cr` rounds correctly** for every binary64 word: `atanh_correct` for the numbers
between -1 and 1 that are not 0, `atanh_zeros` and `atanh_special` for the others.
-/

namespace AsIfReal.Math64.Atanh
open AsIf AsIf.Math64 AsIf.Float64 Real LogCore SineSign DdRound ArcCore

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! ## Bounds of the function -/

theorem artanh_odd (t : ℝ) : artanh (-t) = -artanh t := by
  unfold artanh
  rw [show (1 + -t)/(1 - -t) = ((1 + t)/(1 - t))⁻¹ by rw [inv_div, sub_neg_eq_add, sub_eq_add_neg],
    sqrt_inv, log_inv]

theorem half_log {X : ℝ} (X0 : 0 < X) (X1 : X < 1) : log ((1+X)/(1-X)) = 2*artanh X := by
  rw [artanh_eq_half_log ⟨by linarith, X1.le⟩]; ring

/-- `artanh x` is above `x`. -/
theorem above {X : ℝ} (X0 : 0 < X) (X1 : X < 1) : X ≤ artanh X := by
  have h := sum_range_le_artanh X0.le X1 1
  simpa using h

/-- `x + x^3/3`, with all larger terms in the constant. -/
theorem small_bound {X : ℝ} (X0 : 0 < X) (X1 : X ≤ 1/2^27) :
    artanh X ≤ X * (1 + 9/10/2^54) := by
  have one : X < 1 := X1.trans_lt (by norm_num)
  have h := artanh_le_sum_range_add X0.le one 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have sq : X*X ≤ 1/2^54 := by
    calc X*X ≤ 1/2^27*(1/2^27) := by gcongr
      _ = _ := by norm_num
  have q : X^3 ≤ X * (1/2^54) := by
    calc X^3 = X*(X*X) := by ring
      _ ≤ _ := by gcongr
  have d : X^5/(1 - X^2) ≤ X * (1/2^54) * (1/2^50) := by
    have s2 : X^2 ≤ 1/2 := by rw [show X^2 = X*X by ring]; exact sq.trans (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    calc X^5 = X^3*(X*X) := by ring
      _ ≤ X * (1/2^54) * (1/2^54) := by gcongr
      _ ≤ X * (1/2^54) * (1/2^50) * (1/2) := by
        rw [mul_assoc (X * (1/2^54))]; gcongr; norm_num
      _ ≤ _ := by gcongr; linarith
  norm_num at h q d ⊢
  linarith

/-! ## The approximation -/

variable {u : W64}

/-- The number before 1. -/
theorem below_one (u1 : u.toNat < 0x3ff0000000000000) : real64 u ≤ 1 - 1/2^54 := by
  have one := LogRound.real64_one
  rw [real64_pos (by decide), show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl]
    at one
  have l := point_le (f := .binary64) (show u.toNat + 1 ≤ 0x3ff0000000000000 by omega)
  have g := half_gap (f := .binary64) (2*u.toNat)
  rw [half_even, half_odd, show 4*Format.binary64.n = 2^54 from rfl, Nat.cast_pow,
    Nat.cast_ofNat, cut_eq, ← real64_pos (by omega)] at g
  rw [one] at l
  generalize point .binary64 (u.toNat + 1) = P at *
  norm_num at g ⊢
  linarith

theorem half_word : finite 0x3fe0000000000000#64 ∧ real64 0x3fe0000000000000#64 = 2^(-1:ℤ) :=
  real64_power (b := 1022) rfl (by norm_num) (by norm_num)

/-- Half of a logarithm. The first product is exact. -/
theorem halves {y : Sdd} {V : ℝ} (h : Approx (1/2^53) (17/16/2^65) y (2*V)) (V1 : 1/2^27 ≤ V)
    (V2 : V ≤ 1000) (a : |realDD y - 2*V| ≤ 17/16/2^72) :
    let z : Sdd := ⟨dmul y.hi 0x3fe0000000000000#64, dmul y.lo 0x3fe0000000000000#64⟩
    Low (1/2^52) z ∧ |realDD z - V| ≤ 9/10/2^64 * V ∧ |realDD z - V| ≤ 9/10/2^72 := by
  have V0 : 0 < V := lt_of_lt_of_le (by norm_num) V1
  obtain ⟨H0, H1, H2, l⟩ := words h (by linarith) (by norm_num) (by norm_num)
  obtain ⟨⟨fh, fl⟩, -⟩ := h.low
  obtain ⟨f5, e5⟩ := half_word
  have near := h.near
  rw [abs_of_pos (by linarith : 0 < 2*V)] at near
  have half (v : ℝ) : v * 2^(-1:ℤ) = v/2 := by norm_num; ring
  have big : (2:ℝ)^20 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, e1⟩ := dmul_pow fh f5 e5 (by
      rw [half, abs_of_pos (by linarith)]
      refine le_trans ?_ big
      norm_num at H2 ⊢
      linarith) (.inl (by
      rw [half, abs_of_pos (by linarith)]
      calc (2:ℝ)^(-1022:ℤ) ≤ 2^(-28:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := by norm_num at H1 V1 ⊢; linarith))
  obtain ⟨g2, e2⟩ := dmul_pow_error fl f5 e5 (by
      rw [half, abs_div, abs_two]
      refine le_trans ?_ big
      norm_num at H2 l ⊢
      linarith)
  rw [half] at e1 e2
  have t := e2.trans (tiny_le (k := 200) (by norm_num))
  intro z
  have z1 : real64 z.hi = real64 y.hi/2 := e1
  have zv : |realDD z - V| ≤ |realDD y - 2*V|/2 + 1/2^200 := by
    have : realDD z - V = (realDD y - 2*V)/2 + (real64 z.lo - real64 y.lo/2) := by
      unfold realDD; rw [z1]; ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) t)
    rw [abs_div, abs_two]
  refine ⟨⟨⟨g1, g2⟩, ?_⟩, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (real64 z.lo) (real64 y.lo/2)
    rw [abs_div, abs_two] at this
    have t : |real64 z.lo - real64 y.lo/2| ≤ 1/2^200 := t
    rw [z1, abs_of_pos (half_pos H0)]
    norm_num at *
    linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- `asif_m64_atanh_core` from `2^-27` to 1. -/
theorem core_spec (u1 : u.toNat < 0x3ff0000000000000) (lo : 1/2^27 ≤ real64 u) :
    Low (1/2^52) (asif_m64_atanh_core u) ∧
      |realDD (asif_m64_atanh_core u) - artanh (real64 u)| ≤ 9/10/2^64 * artanh (real64 u) ∧
      |realDD (asif_m64_atanh_core u) - artanh (real64 u)| ≤ 9/10/2^72 ∧
      artanh (real64 u) ≤ 1000 := by
  have hi := below_one u1
  have fu : finite u := by show u.toNat % 2^63 < 0x7ff0000000000000; omega
  obtain ⟨X, hX⟩ : ∃ X, X = real64 u := ⟨_, rfl⟩
  have wide (n : ℕ) (hn : 100 ≤ n) : (2:ℝ)^100 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  have narrow (n : ℕ) (hn : 100 ≤ n) : (1:ℝ)/2^n ≤ 1/2^100 :=
    one_div_le_one_div_of_le (by positivity) (wide n hn)
  have fone : finite 0x3ff0000000000000#64 := by unfold finite; decide +kernel
  have one := LogRound.real64_one
  rw [← hX] at lo hi ⊢
  have X0 : 0 < X := lt_of_lt_of_le (by norm_num) lo
  have X1 : X < 1 := hi.trans_lt (by norm_num)
  have mid {v : ℝ} (h1 : 1/2^100 ≤ v) (h : v ≤ 2^100) : Mid v := by
    unfold Mid
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) h1)]
    exact ⟨(narrow _ (by norm_num)).trans h1, h.trans (wide _ (by norm_num))⟩
  have room : (1:ℝ) ≤ 2^1020 := one_le_pow₀ (by norm_num)
  have r1 : |real64 0x3ff0000000000000#64| ≤ 2^1020 := by rw [one, abs_one]; exact room
  have sum {w : W64} (fw : finite w) (h : |real64 w| ≤ 1) :
      Approx (1/2^53) 0 (asif_m64_fast_two_sum 0x3ff0000000000000#64 w) (1 + real64 w) := by
    have order : |real64 w| ≤ |real64 0x3ff0000000000000#64| ∨ real64 0x3ff0000000000000#64 = 0 :=
      .inl (by rwa [one, abs_one])
    have s := Approx.of_low (fast_two_sum_low fone fw r1 (h.trans room) order)
    rwa [(fast_two_sum fone fw r1 (h.trans room) order).2.2.1, one] at s
  have a := sum fu (by rw [← hX, abs_of_pos X0]; exact X1.le)
  have b := sum (w := dneg u) (finite_dneg.mpr fu) (by
    rw [real64_dneg, ← hX, abs_neg, abs_of_pos X0]; exact X1.le)
  rw [← hX] at a
  rw [real64_dneg, ← hX, ← sub_eq_add_neg] at b
  have p : 0 < 1 - X := by linarith
  have q := a.div b (μ := 1/2^51) (E := 12/2^106)
    (mid (by norm_num; linarith) (by norm_num; linarith))
    (mid (by norm_num at hi ⊢; linarith) (by norm_num; linarith)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Q1 : 1 ≤ (1+X)/(1-X) := by rw [le_div_iff₀ p]; linarith
  have Q2 : (1+X)/(1-X) ≤ 2^55 := by
    rw [div_le_iff₀ p]
    norm_num at hi ⊢
    linarith
  have V1 := above X0 X1
  have value := half_log X0 X1
  have V2 : artanh X ≤ 1000 := by
    have h := log_le_log (by linarith) Q2
    have pow : log ((2:ℝ)^55) = 55 * log 2 := by rw [Real.log_pow]; norm_num
    obtain ⟨-, l2⟩ := log_two_bounds
    rw [value, pow] at h
    linarith
  have l := log_dd_spec q (by norm_num) (by norm_num)
    ((narrow _ (by norm_num)).trans (le_trans (by norm_num) Q1))
    (Q2.trans ((by norm_num : (2:ℝ)^55 ≤ 2^100).trans (wide _ (by norm_num))))
    (by rw [value, abs_of_pos (by linarith)]; norm_num at lo ⊢; linarith)
  rw [value] at l
  obtain ⟨z1, z2, z3⟩ := halves l.1 (lo.trans V1) V2 l.2
  exact ⟨z1, z2, z3, V2⟩

/-- The approximation of the program, and the size of the result. -/
theorem approx (u1 : u.toNat < 0x3ff0000000000000) (lo : 1/2^27 ≤ real64 u) :
    Right (artanh (real64 u)) (asif_m64_dd_near (asif_m64_atanh_core u)
      (cond (BitVec.ult u 0x3fd0000000000000#64) 64#32 70#32)) ∧ artanh (real64 u) ≤ 1000 := by
  have X0 : 0 < real64 u := lt_of_lt_of_le (by norm_num) lo
  have V1 := above X0 ((below_one u1).trans_lt (by norm_num))
  obtain ⟨l, r, a, V2⟩ := core_spec u1 lo
  have t := test_power (w := 0x3fd0000000000000#64) (b := 1021) rfl (by norm_num) (by norm_num)
    (v := u) (by omega)
  rw [show (2:ℝ)^(((1021:ℕ):ℤ) - 1023) = 1/4 by norm_num] at t
  have tiny : (1:ℝ)/2^899 ≤ 1/2^27 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨guess l r (fun h => a.trans ?_) (tiny.trans (lo.trans V1)) V2, V2⟩
  rw [h] at t
  have := not_lt.mp (mt t.mpr (by decide))
  norm_num
  linarith

/-! ## The program -/

theorem kind_four (X0 : 0 < real64 u) (X1 : real64 u < 1) (t : ℝ) :
    real64 u < hyper 4#32 t ↔ artanh (real64 u) < t := by
  have h := artanh_lt_artanh_iff (x := real64 u) (y := tanh t) ⟨by linarith, X1⟩
    ⟨neg_one_lt_tanh t, tanh_lt_one t⟩
  rw [artanh_tanh] at h
  rw [hyper_tanh, h]

variable {x : W64}

theorem small_test (x : W64) : BitVec.ult (dabs x) 0x3e40000000000000#64 = true ↔
    |real64 x| < 1/2^27 := by
  rw [test_power (b := 996) rfl (by norm_num) (by norm_num) (dabs_small x), real64_dabs,
    show (2:ℝ)^(((996:ℕ):ℤ) - 1023) = 1/2^27 by norm_num]

/-- The numbers of the program are those between -1 and 1. -/
theorem inside_test (x : W64) : BitVec.ule 0x3ff0000000000000#64 (dabs x) = false ↔
    |real64 x| < 1 := by
  rw [← real64_dabs, ← LogRound.real64_one, ← test_word (dabs_small x) (by decide),
    BitVec.ult_iff_lt, BitVec.lt_def, Bool.eq_false_iff, Ne, BitVec.ule_iff_toNat_le, not_le]

theorem program_small (fuel : ℕ) (h : |real64 x| < 1/2^27) : as_if_atanh_cr fuel x = some x := by
  unfold as_if_atanh_cr
  dsimp only
  rw [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl,
    (inside_test x).mpr (h.trans (by norm_num)), (small_test x).mpr h, Bool.cond_false,
    Bool.cond_true]

theorem program_large (fuel : ℕ) (one : |real64 x| < 1) (h : ¬ |real64 x| < 1/2^27) {r : Sguess}
    (hr : asif_m64_dd_near (asif_m64_atanh_core (dabs x))
      (cond (BitVec.ult (dabs x) 0x3fd0000000000000#64) 64#32 70#32) = r) :
    as_if_atanh_cr fuel x = cond (r.sure != 0#32) (some ((x ^^^ dabs x) ||| r.c))
      (match asif_m64_arc_near fuel 4#32 (dabs x) r.c with
        | none => none
        | some c => some ((x ^^^ dabs x) ||| c)) := by
  unfold as_if_atanh_cr
  dsimp only
  rw [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, (inside_test x).mpr one,
    Bool.eq_false_iff.mpr (mt (small_test x).mp h), Bool.cond_false, Bool.cond_false, hr]
  rfl

/-- **`as_if_atanh_cr` returns the rounding of `artanh x`** for every `x` between -1 and 1 but the
zeros, for every large enough number of steps. -/
theorem _root_.AsIfReal.Math64.atanh_correct (fx : finite x) (nz : real64 x ≠ 0)
    (one : |real64 x| < 1) :
    ∃ n y, Rounds64 (artanh (real64 x)) y ∧ ∀ fuel ≥ n, as_if_atanh_cr fuel x = some y := by
  have X0 : 0 < |real64 x| := abs_pos.mpr nz
  by_cases s : |real64 x| < 1/2^27
  · have a := above X0 one
    exact ⟨0, x, keep artanh_odd fx nz ⟨(mul_le_of_le_one_right X0.le (by norm_num)).trans a,
      small_bound X0 s.le⟩, fun fuel _ => program_small fuel s⟩
  · have lo : 0 < (dabs x).toNat := by rw [dabs_toNat]; exact (magnitude_range fx nz).1
    have hi : (dabs x).toNat < 0x3ff0000000000000 := by
      have := (inside_test x).mpr one
      rw [Bool.eq_false_iff, Ne, BitVec.ule_iff_toNat_le, not_le] at this
      exact this
    have e := real64_dabs x
    obtain ⟨right, V1⟩ := approx hi (by rw [e]; exact not_lt.mp s)
    obtain ⟨n, y, near, run⟩ := finish (kind := 4#32) (fun c => (x ^^^ dabs x) ||| c) lo
      (by omega) right V1 (by rw [hyper_tanh, tanh_artanh (by rw [e]; exact ⟨by linarith, one⟩)])
      (fun t _ => kind_four (by rw [e]; exact X0) (by rw [e]; exact one) t)
    rw [e] at near
    exact ⟨n, _, odd_rounds artanh_odd (artanh_pos ⟨X0, one⟩) near,
      fun fuel hf => (program_large fuel one s rfl).trans (run fuel hf)⟩

/-- A zero gives itself: `atanh 0 = 0` and `atanh(-0) = -0`. -/
theorem _root_.AsIfReal.Math64.atanh_zeros (fuel : ℕ) (h : real64 x = 0) :
    as_if_atanh_cr fuel x = some x :=
  program_small fuel (by rw [h]; norm_num)

/-- 1 gives `+∞` and -1 gives `-∞`. All others, the numbers outside of `[-1, 1]`, the infinities and
the NaNs, give the NaN of the model. -/
theorem _root_.AsIfReal.Math64.atanh_special (fuel : ℕ) (h : ¬ (finite x ∧ |real64 x| < 1)) :
    as_if_atanh_cr fuel x = some (if x = 0x3ff0000000000000#64 then 0x7ff0000000000000#64
      else if x = 0xbff0000000000000#64 then 0xfff0000000000000#64
      else 0x7ff8000000000000#64) := by
  have t : BitVec.ule 0x3ff0000000000000#64 (dabs x) = true := by
    cases c : BitVec.ule 0x3ff0000000000000#64 (dabs x)
    · refine absurd ⟨?_, (inside_test x).mp c⟩ h
      rw [Bool.eq_false_iff, Ne, BitVec.ule_iff_toNat_le, not_le, dabs_toNat] at c
      exact lt_trans c (by decide)
    · rfl
  unfold as_if_atanh_cr
  dsimp only
  rw [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, t, Bool.cond_true]
  congr 1
  split_ifs with a b
  · rw [a]; rfl
  · rw [b]; rfl
  · have ne : dabs x ≠ 0x3ff0000000000000#64 := by
      intro e
      have e := congrArg BitVec.toNat e
      rw [dabs_toNat, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl] at e
      have xl := x.isLt
      rcases Nat.lt_or_ge x.toNat (2^63) with p | n
      · exact a (BitVec.eq_of_toNat_eq (by
          rw [show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl]; omega))
      · exact b (BitVec.eq_of_toNat_eq (by
          rw [show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl]; omega))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl

end AsIfReal.Math64.Atanh
