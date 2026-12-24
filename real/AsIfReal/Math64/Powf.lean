import AsIfReal.Math64.PowfFast
import AsIfReal.Math64.Round32

/-!
**Correct rounding of `powf`**, `kernels/math64/powf.h`, for all 2⁶⁴ pairs of words:

* `powf_correct`: a finite `x > 0` and a finite `y`.
* `powf_negative`: a finite `x < 0` and an integer `y`.
* `powf_special`: every other pair.

The program has a loop without a bound for pairs next to a midpoint. The theorems say that it ends.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

namespace Powf
open AsIf.Math64.Powf PowfFast

/-- Results from `2^128` on. -/
theorem nearest_inf {v : ℝ} (h : 2^128 ≤ v) : Nearest .binary32 v 0x7f800000 := by
  refine ⟨le_rfl, fun i hi => iff_of_true hi (.inl ?_)⟩
  have := cut_lt_point (f := .binary32) (show i < 0x7f800000 from hi)
  rw [point32_inf] at this
  exact this.trans_le h

/-- Results below half of the least number. -/
theorem nearest_zero {v : ℝ} (h : v < 1/2^150) : Nearest .binary32 v 0 := by
  have c : cut .binary32 0 = 1/2^150 := by
    unfold cut
    rw [show value Format.binary32.n 0 + value Format.binary32.n (0+1) = 1 by decide +kernel,
      show Format.binary32.q + 1 = 150 from rfl, Nat.cast_one]
  refine ⟨Nat.zero_le _, fun i _ => iff_of_false (Nat.not_lt_zero _) ?_⟩
  have := cut_le (f := .binary32) (Nat.zero_le i)
  rw [c] at this
  rintro (g | g) <;> linarith [g]

/-- The bounds for the exponent. -/
theorem borders : (2:ℝ)^128 ≤ exp 88.9 ∧ exp (-103.99) < 1/2^150 := by
  have l := (abs_le.mp ExpTable.ln2_near)
  unfold ExpTable.ln2 at l
  norm_num at l
  constructor
  · rw [← exp_log (show (0:ℝ) < 2^128 by positivity), log_pow]
    refine exp_le_exp.mpr ?_
    norm_num
    linarith [l.1, l.2]
  · rw [← exp_log (show (0:ℝ) < 1/2^150 by positivity), one_div, log_inv, log_pow]
    refine exp_lt_exp.mpr ?_
    norm_num
    linarith [l.1, l.2]

/-- The constants of the two comparisons and of the rounding test. -/
theorem constants : (finite 0x4056400000000000#64 ∧ real64 0x4056400000000000#64 = 89) ∧
    (finite (dneg 0x405a000000000000#64) ∧ real64 (dneg 0x405a000000000000#64) = -104) ∧
    (finite 0x3feffffffffff800#64 ∧ real64 0x3feffffffffff800#64 = 1 - 1/2^42) ∧
    (finite 0x3ff0000000000400#64 ∧ real64 0x3ff0000000000400#64 = 1 + 1/2^42) := by
  refine ⟨⟨by unfold finite; decide, ?_⟩, ⟨finite_dneg.mpr (by unfold finite; decide), ?_⟩,
    ⟨by unfold finite; decide, ?_⟩, ⟨by unfold finite; decide, ?_⟩⟩
  · rw [ExpCore.const (m := 89) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]; norm_num
  · rw [real64_dneg, ExpCore.const (m := 104) (k := 1074) (n := 0) (by decide +kernel)
      (by norm_num)]
    norm_num
  · rw [ExpCore.const (m := 2^42-1) (k := 1032) (n := 42) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [ExpCore.const (m := 2^42+1) (k := 1032) (n := 42) (by decide +kernel) (by norm_num)]
    norm_num

/-- **The main path**, for `a = |x|`. -/
theorem core_spec {a y : W} (sign : W) (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7f800000)
    (ne : real a ≠ 1) (fy : EFT.Lane.finite y) (y0 : y.toNat % 2^31 ≠ 0) :
    ∃ r, Nearest32 (real a ^ real y) r ∧
      ∃ N, ∀ fuel ≥ N, core fuel sign a y = some (sign ||| r) := by
  have p := (f2d_code a0 a1).1
  obtain ⟨ft, et⟩ := exponent_near a0 a1 ne fy
  obtain ⟨-, L2⟩ := log_range a0 a1 ne
  obtain ⟨⟨fA, eA⟩, ⟨fB, eB⟩, ⟨fC, eC⟩, ⟨fD, eD⟩⟩ := constants
  obtain ⟨hi, lo⟩ := borders
  have v := rpow_def_of_pos p (real y)
  unfold AsIf.Math64.Powf.core
  rw [widen32_eq a0 a1]
  dsimp only at ft et ⊢
  have ab := abs_mul (log (real a)) (real y)
  generalize dmul (f2d y) (asif_m64_ln (asif_m64_normalize (f2d a))).hi = t at *
  obtain ⟨E, hE⟩ : ∃ E, E = log (real a) * real y := ⟨_, rfl⟩
  rw [← hE] at et v ab
  have T : (1:ℝ)/2^300 ≤ 1/2^60 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have et := et.trans (add_le_add_right T _)
  by_cases c1 : dlt 0x4056400000000000#64 t = true
  · have g := (dlt_iff fA ft).mp c1
    rw [eA] at g
    refine ⟨0x7f800000#32, nearest_inf (hi.trans ?_), 0, fun fuel _ => by rw [c1, Bool.cond_true]⟩
    rw [v]
    refine exp_le_exp.mpr ?_
    have h := (abs_le.mp et).2
    norm_num at h g ⊢
    rcases abs_cases E with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h <;> linarith
  have n1 : real64 t ≤ 89 := by
    have := mt (dlt_iff fA ft).mpr c1
    rw [eA] at this
    exact not_lt.mp this
  rw [Bool.not_eq_true] at c1
  by_cases c2 : dlt t (dneg 0x405a000000000000#64) = true
  · have g := (dlt_iff ft fB).mp c2
    rw [eB] at g
    refine ⟨0#32, nearest_zero (lt_of_le_of_lt ?_ lo), 0, fun fuel _ => by
      rw [c1, c2, Bool.cond_false, Bool.cond_true, BitVec.or_zero]⟩
    rw [v]
    refine exp_le_exp.mpr ?_
    have h := (abs_le.mp et).1
    norm_num at h g ⊢
    rcases abs_cases E with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h <;> linarith
  have n2 : -104 ≤ real64 t := by
    have := mt (dlt_iff ft fB).mpr c2
    rw [eB] at this
    exact not_lt.mp this
  rw [Bool.not_eq_true] at c2
  have E1 : |E| ≤ 104.01 := by
    have h := abs_le.mp et
    norm_num at h ⊢
    rcases abs_cases E with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h ⊢ <;> linarith [h.1, h.2]
  have near : |real64 t - E| ≤ 105/2^51 := by
    refine et.trans ((add_le_add_left (div_le_div_of_nonneg_right E1 (by positivity)) _).trans ?_)
    norm_num
  obtain ⟨fd, d0, ed⟩ := exp_near_spec ft (abs_le.mpr ⟨n2, by linarith⟩)
  have V0 := exp_pos E
  have err : |real64 (asif_m64_exp_near t) - exp E| ≤ 1/2^43 * exp E := by
    have m := exp_close near (by norm_num)
    have s := ExpCore.size_near m (abs_of_pos V0).le
    rw [abs_of_pos (exp_pos _)] at s
    refine (ExpCore.near_trans ed m).trans ?_
    calc _ ≤ 1/2^44 * (exp E + (105/2^51 + (105/2^51)^2) * exp E) +
          (105/2^51 + (105/2^51)^2) * exp E := by gcongr
      _ = (1/2^44 * (1 + (105/2^51 + (105/2^51)^2)) + (105/2^51 + (105/2^51)^2)) * exp E := by ring
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨same, other⟩ := round32_cases (k := 42) fd d0 V0 err (by norm_num) (by norm_num) fC fD
    eC eD
  rw [← v] at same other
  generalize d2f (dmul (asif_m64_exp_near t) 0x3feffffffffff800#64) = c at *
  generalize d2f (dmul (asif_m64_exp_near t) 0x3ff0000000000400#64) = h at *
  simp only [c1, c2, Bool.cond_false]
  by_cases e : c = h
  · subst e
    refine ⟨c, same rfl, 0, fun fuel _ => by rw [beq_self_eq_true, Bool.cond_true]⟩
  · obtain ⟨-, m1, m2, m3⟩ := other fun q => e (BitVec.eq_of_toNat_eq q)
    have ys : y.toNat % 2^31 < 0x5f800000 := by
      by_contra q
      have h := point_le (f := .binary32) (not_lt.mp q)
      have k : value Format.binary32.n 0x5f800000 = 2^213 := by decide +kernel
      have w : point .binary32 0x5f800000 = 2^64 := by
        unfold point
        rw [k, show Format.binary32.q = 149 from rfl, Nat.cast_pow, Nat.cast_ofNat,
          div_eq_iff (by positivity), ← pow_add]
      rw [w, ← (real_size fy).1] at h
      have : 1/2^25 * 2^64 ≤ |E| := by rw [ab]; gcongr
      norm_num at this E1
      linarith
    obtain ⟨r, hr, N, hN⟩ := PowfNear.near_spec m1 a0 a1 ne y0 ys m2.le m3.le
    refine ⟨r, hr, N, fun fuel hf => ?_⟩
    rw [beq_false_of_ne e, Bool.cond_false, hN fuel hf]

/-! Parity. -/

/-- The parity of a finite `y ≠ 0`, as the program computes it. -/
theorem parity_real {y : W} (fy : EFT.Lane.finite y) (y0 : y.toNat % 2^31 ≠ 0) :
    (parity y = 0#32 ∧ ∀ n : ℤ, real y ≠ n) ∨
    (parity y = 1#32 ∧ ∃ n : ℤ, real y = n ∧ n % 2 = 1) ∨
    (parity y = 2#32 ∧ ∃ n : ℤ, real y = n ∧ n % 2 = 0) := by
  have fy' : y.toNat % 2^31 < 0x7f800000 := fy
  have low := AsIf.Math64.Fmodf.and_low y
  have s := PowfNear.real_sign y
  have g : sgn (y >>> 31) = 1 ∨ sgn (y >>> 31) = -1 := by
    unfold sgn; split
    · exact .inl rfl
    · exact .inr rfl
  have D : (0:ℝ) < 2^149 := by positivity
  have h := parity_spec (u := y &&& 0x7fffffff#32) (by omega) (by omega)
  unfold point at s
  change (parity y = _ ∧ _) ∨ (parity y = _ ∧ _) ∨ (parity y = _ ∧ _) at h
  rw [show Format.binary32.q = 149 from rfl] at s
  have s : real y = sgn (y >>> 31) *
    ((value EFT.Lane.F.n (y &&& 0x7fffffff#32).toNat : ℝ) / 2^149) := s
  generalize value EFT.Lane.F.n (y &&& 0x7fffffff#32).toNat = V at *
  have whole (z : V % 2^149 = 0) : real y = ((sgn (y >>> 31) * (V / 2^149 : ℕ) : ℤ) : ℝ) := by
    have e : (V:ℝ) = (V / 2^149 : ℕ) * 2^149 := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero z)).symm
    rw [s, e, mul_div_cancel_right₀ _ D.ne', Int.cast_mul, Int.cast_natCast]
  rcases h with ⟨h, z⟩ | ⟨h, z, o⟩ | ⟨h, z, o⟩
  · refine .inl ⟨h, fun n e => z ?_⟩
    have q : (V:ℝ) = ((sgn (y >>> 31) * n : ℤ) : ℝ) * 2^149 := by
      rw [s] at e
      push_cast
      rw [← e]
      rcases g with g | g <;> rw [g] <;> push_cast <;> field_simp
    have q : (V:ℤ) = sgn (y >>> 31) * n * 2^149 := by exact_mod_cast q
    omega
  · refine .inr (.inl ⟨h, _, whole z, ?_⟩)
    rcases g with g | g <;> rw [g] <;> omega
  · refine .inr (.inr ⟨h, _, whole z, ?_⟩)
    rcases g with g | g <;> rw [g] <;> omega

/-- An infinite `y` counts as even. -/
theorem parity_inf {y : W} (h : y.toNat % 2^31 = 0x7f800000) : parity y = 2#32 := by
  unfold parity
  rw [(low_eq (k := 0x7f800000) (by decide)).mpr h]
  decide

/-- The sign of a nonzero finite word. -/
theorem sign_real {x : W} (x0 : x.toNat % 2^31 ≠ 0) : real x < 0 ↔ 2^31 ≤ x.toNat := by
  have s := PowfNear.real_sign x
  rw [AsIf.Math64.Fmodf.and_low] at s
  have q : 0 < point .binary32 (x.toNat % 2^31) :=
    (point_nonneg (f := .binary32) 0).trans_lt (point_lt (by omega))
  have t := top_bit x
  by_cases c : 2^31 ≤ x.toNat
  · rw [decide_eq_true c, Bool.cond_true] at t
    rw [t, sgn, ite_eq_right (by decide), Int.cast_neg, Int.cast_one, neg_one_mul] at s
    exact iff_of_true (by rw [s]; linarith) c
  · rw [decide_eq_false c, Bool.cond_false] at t
    rw [t, sgn, ite_eq_left rfl, Int.cast_one, one_mul] at s
    exact iff_of_false (by rw [s]; linarith) c

theorem zero_real {x : W} : real x = 0 ↔ x.toNat % 2^31 = 0 := by
  have s := PowfNear.real_sign x
  rw [AsIf.Math64.Fmodf.and_low] at s
  constructor
  · intro h
    by_contra c
    have q : 0 < point .binary32 (x.toNat % 2^31) :=
      (point_nonneg (f := .binary32) 0).trans_lt (point_lt (by omega))
    rw [h] at s
    unfold sgn at s
    split at s
    · rw [Int.cast_one, one_mul] at s; linarith
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at s; linarith
  · intro h
    rw [s, h]
    unfold point
    simp [value]

theorem one_real : real 0x3f800000#32 = 1 := by
  rw [show (0x3f800000#32) = BitVec.ofNat 32 0x3f800000 from rfl, real_word (by norm_num),
    show value EFT.Lane.F.n 0x3f800000 = 2^149 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity)]

/-- One word has the value 1. -/
theorem real_ne_one {a : W} (h : a.toNat < 2^31) (ne : a.toNat ≠ 0x3f800000) : real a ≠ 1 := by
  intro e
  rw [← one_real] at e
  have w := real_word h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
  have o := real_word (show 0x3f800000 < 2^31 by norm_num)
  rw [w, show (0x3f800000#32) = BitVec.ofNat 32 0x3f800000 from rfl, o,
    div_left_inj₀ (by positivity)] at e
  exact ne (EFT.Lane.value_inj (by exact_mod_cast e))

theorem nearest_one : Nearest32 1 0x3f800000#32 := by
  have h := nearest_point (f := .binary32) (m := 0x3f800000) (by decide)
  have e : point .binary32 0x3f800000 = 1 := by
    unfold point
    rw [show value Format.binary32.n 0x3f800000 = 2^149 by decide +kernel,
      show Format.binary32.q = 149 from rfl, Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity)]
  rw [e] at h
  exact h

end Powf

open AsIf.Math64.Powf Powf

/-- **`powf` is correctly rounded** for every finite `x > 0` and every finite `y`: the program ends
with the nearest binary32 number to the real power `x^y`, ties to even, also for subnormal results.
It is `+∞` when the power is at or above the midpoint that follows the largest number. -/
theorem powf_correct {x y : W} (hx : EFT.Lane.finite x) (hy : EFT.Lane.finite y)
    (x0 : 0 < real x) :
    ∃ r, Nearest32 (real x ^ real y) r ∧ ∃ N, ∀ fuel ≥ N, as_if_powf_cr fuel x y = some r := by
  have hx' : x.toNat % 2^31 < 0x7f800000 := hx
  have z : x.toNat % 2^31 ≠ 0 := fun h => by rw [zero_real.mpr h] at x0; exact lt_irrefl _ x0
  have s : x.toNat < 2^31 := by
    by_contra c
    linarith [(sign_real z).mpr (not_lt.mp c)]
  by_cases y0 : y.toNat % 2^31 = 0
  · rw [zero_real.mpr y0, rpow_zero]
    exact ⟨_, nearest_one, 0, fun _ _ => zero_right y0⟩
  by_cases x1 : x = 0x3f800000#32
  · rw [x1, one_real, one_rpow]
    exact ⟨_, nearest_one, 0, fun _ _ => one_left⟩
  have m : x.toNat ≠ 0x3f800000 := fun h => x1 (BitVec.eq_of_toNat_eq h)
  have low : x &&& 0x7fffffff#32 = x := by
    apply BitVec.eq_of_toNat_eq; rw [AsIf.Math64.Fmodf.and_low]; omega
  have w : signWord x y = 0#32 := by
    unfold signWord
    rw [and_high, decide_eq_false (by omega), Bool.cond_false]
    cases parity y == 1#32 <;> rfl
  obtain ⟨r, hr, N, hN⟩ := core_spec 0#32 (by omega) (by omega) (real_ne_one s m) hy y0
  refine ⟨r, hr, N, fun fuel hf => ?_⟩
  rw [main_path y0 z hx' hy (by omega) (.inl s), w, low, hN fuel hf, BitVec.zero_or]

/-- **`powf` with a negative `x`** and an integer `y`, both finite: the sign is that of the exact
power, and the magnitude is the nearest one. An odd `y` gives `-0` on underflow and `-∞` on
overflow. -/
theorem powf_negative {x y : W} {n : ℤ} (hx : EFT.Lane.finite x) (hy : EFT.Lane.finite y)
    (x0 : real x < 0) (hn : real y = n) :
    ∃ r, Rounds32 (real x ^ n) r ∧ ∃ N, ∀ fuel ≥ N, as_if_powf_cr fuel x y = some r := by
  have hx' : x.toNat % 2^31 < 0x7f800000 := hx
  have hy' : y.toNat % 2^31 < 0x7f800000 := hy
  have z : x.toNat % 2^31 ≠ 0 := fun h => by rw [zero_real.mpr h] at x0; exact lt_irrefl _ x0
  have s := (sign_real z).mp x0
  by_cases y0 : y.toNat % 2^31 = 0
  · rw [zero_real.mpr y0] at hn
    have : n = 0 := by exact_mod_cast hn.symm
    rw [this, zpow_zero]
    exact ⟨_, .inl ⟨one_pos, nearest_one⟩, 0, fun _ _ => zero_right y0⟩
  -- The number without its sign.
  have low := AsIf.Math64.Fmodf.and_low x
  have neg : real x = -real (x &&& 0x7fffffff#32) := by
    have a := PowfNear.real_sign x
    have b := PowfNear.real_sign (x &&& 0x7fffffff#32)
    have t : (x &&& 0x7fffffff#32) &&& 0x7fffffff#32 = x &&& 0x7fffffff#32 := by
      rw [BitVec.and_assoc, BitVec.and_self]
    rw [top_bit, decide_eq_true s, Bool.cond_true, sgn, ite_eq_right (by decide), Int.cast_neg,
      Int.cast_one, neg_one_mul] at a
    rw [top_bit, decide_eq_false (by omega), Bool.cond_false, sgn, ite_eq_left rfl, Int.cast_one,
      one_mul, t] at b
    rw [a, b]
  have x1 : x ≠ 0x3f800000#32 := by
    intro e; rw [e] at s; exact absurd s (by decide)
  -- The result for each parity, from the magnitude.
  have finish {V : ℝ} {m : W} (V0 : 0 < V) (hm : Nearest32 V m)
      (hV : real (x &&& 0x7fffffff#32) ^ n = V) (hp : parity y ≠ 0#32) :
      Rounds32 (real x ^ n) (signWord x y ||| m) := by
    have m1 : m.toNat < 2^31 := lt_of_le_of_lt hm.1 (by decide)
    rw [neg]
    unfold signWord
    rw [and_high, decide_eq_true s, Bool.cond_true]
    rcases parity_real hy y0 with ⟨h, -⟩ | ⟨h, k, e, o⟩ | ⟨h, k, e, o⟩
    · exact absurd h hp
    · have : k = n := by rw [hn] at e; exact_mod_cast e.symm
      subst this
      rw [h, beq_self_eq_true, Bool.cond_true, (Int.odd_iff.mpr o).neg_zpow, hV]
      refine .inr ⟨by linarith, ?_, ?_⟩
      · rw [or_high m1]; exact Nat.le_add_right _ _
      · rw [or_high m1, neg_neg, show Format.binary32.sign = 2^31 from rfl, Nat.add_sub_cancel_left]
        exact hm
    · have : k = n := by rw [hn] at e; exact_mod_cast e.symm
      subst this
      rw [h, show ((2#32 : W) == 1#32) = false by decide, Bool.cond_false, BitVec.zero_or,
        (Int.even_iff.mpr o).neg_zpow, hV]
      exact .inl ⟨V0, hm⟩
  have hp : parity y ≠ 0#32 := by
    rcases parity_real hy y0 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd hn (h n)
    · rw [h]; decide
    · rw [h]; decide
  by_cases m : x.toNat % 2^31 = 0x3f800000
  · refine ⟨_, finish one_pos nearest_one ?_ hp, 0, fun _ _ => minus_one y0 hy'.le x1 m hp⟩
    rw [(low_eq (k := 0x3f800000) (by decide)).mpr m]
    rw [show BitVec.ofNat 32 0x3f800000 = 0x3f800000#32 from rfl, one_real, one_zpow]
  · have a0 : 0 < (x &&& 0x7fffffff#32).toNat := by omega
    have a1 : (x &&& 0x7fffffff#32).toNat < 0x7f800000 := by omega
    obtain ⟨r, hr, N, hN⟩ := core_spec (signWord x y) a0 a1
      (real_ne_one (by omega) (by rw [low]; exact m)) hy y0
    rw [hn, rpow_intCast] at hr
    have p := zpow_pos (PowfFast.f2d_code a0 a1).1 n
    refine ⟨_, finish p hr rfl hp, N, fun fuel hf => ?_⟩
    rw [main_path y0 z hx' hy' m (.inr hp), hN fuel hf]

/-- `y` is a finite odd integer. -/
def IsOdd (y : W) : Prop := EFT.Lane.finite y ∧ ∃ n : ℤ, real y = n ∧ n % 2 = 1

open Classical in
/-- **`powf` for all pairs that are not in `powf_correct` or `powf_negative`**, in the order of the
cases:

* `x^0 = 1` and `1^y = 1`, also for a NaN.
* Any other pair with a NaN gives the NaN `0x7fc00000`.
* A finite `x < 0` and a finite `y` that is not an integer give this NaN too.
* `(-1)^y = 1` for an infinite `y`.
* What is left has `x = ±0`, `x = ±∞` or `y = ±∞`. The magnitude is `∞` if `|x| > 1` and `y > 0`,
  or if `|x| < 1` and `y < 0`, and else 0. The result is negative if `x` has a sign bit and `y` is
  an odd integer. -/
theorem powf_special {x y : W} (fuel : ℕ) (h : ¬ (EFT.Lane.finite x ∧ EFT.Lane.finite y ∧
      (0 < real x ∨ real x < 0 ∧ ∃ n : ℤ, real y = n))) :
    as_if_powf_cr fuel x y = some (
      if y.toNat % 2^31 = 0 ∨ x = 0x3f800000#32 then 0x3f800000#32
      else if 0x7f800000 < x.toNat % 2^31 ∨ 0x7f800000 < y.toNat % 2^31 then 0x7fc00000#32
      else if EFT.Lane.finite x ∧ real x < 0 ∧ EFT.Lane.finite y then 0x7fc00000#32
      else if x.toNat % 2^31 = 0x3f800000 then 0x3f800000#32
      else (if 2^31 ≤ x.toNat ∧ IsOdd y then 0x80000000#32 else 0#32) |||
        (if 0x3f800000 < x.toNat % 2^31 ↔ y.toNat < 2^31 then 0x7f800000#32 else 0#32)) := by
  by_cases c1 : y.toNat % 2^31 = 0 ∨ x = 0x3f800000#32
  · rw [ite_eq_left c1]
    rcases c1 with c | c
    · exact zero_right c
    · rw [c]; exact one_left
  rw [ite_eq_right c1]
  obtain ⟨y0, x1⟩ := not_or.mp c1
  by_cases c2 : 0x7f800000 < x.toNat % 2^31 ∨ 0x7f800000 < y.toNat % 2^31
  · rw [ite_eq_left c2]
    exact nan y0 x1 c2
  rw [ite_eq_right c2]
  obtain ⟨x2, y2⟩ := not_or.mp c2
  have x2 := not_lt.mp x2
  have y2 := not_lt.mp y2
  by_cases c3 : EFT.Lane.finite x ∧ real x < 0 ∧ EFT.Lane.finite y
  · rw [ite_eq_left c3]
    obtain ⟨fx, sx, fy⟩ := c3
    have z : x.toNat % 2^31 ≠ 0 := fun h => by rw [zero_real.mpr h] at sx; exact lt_irrefl _ sx
    have hp : parity y = 0#32 := by
      rcases parity_real fy y0 with ⟨p, -⟩ | ⟨-, n, e, -⟩ | ⟨-, n, e, -⟩
      · exact p
      · exact absurd ⟨fx, fy, .inr ⟨sx, n, e⟩⟩ h
      · exact absurd ⟨fx, fy, .inr ⟨sx, n, e⟩⟩ h
    exact no_power y0 z fx fy ((sign_real z).mp sx) hp
  rw [ite_eq_right c3]
  -- An infinite `y` counts as even, and the program finds the odd integers.
  have odd : (parity y == 1#32) = decide (IsOdd y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    by_cases fy : EFT.Lane.finite y
    · rcases parity_real fy y0 with ⟨p, no⟩ | ⟨p, n, e, o⟩ | ⟨p, n, e, o⟩
      · refine iff_of_false (by rw [p]; decide) ?_
        rintro ⟨-, n, e, -⟩
        exact no n e
      · exact iff_of_true p ⟨fy, n, e, o⟩
      · refine iff_of_false (by rw [p]; decide) ?_
        rintro ⟨-, k, e', o'⟩
        have : k = n := by rw [e] at e'; exact_mod_cast e'.symm
        omega
    · have : y.toNat % 2^31 = 0x7f800000 := le_antisymm y2 (not_lt.mp fy)
      exact iff_of_false (by rw [parity_inf this]; decide) fun q => fy q.1
  by_cases c4 : x.toNat % 2^31 = 0x3f800000
  · rw [ite_eq_left c4]
    have fx : EFT.Lane.finite x := by
      have : x.toNat % 2^31 < 0x7f800000 := by omega
      exact this
    have s : 2^31 ≤ x.toNat := by
      by_contra q
      refine x1 (BitVec.eq_of_toNat_eq ?_)
      rw [show (0x3f800000#32).toNat = 0x3f800000 by rfl]; omega
    have fy : ¬ EFT.Lane.finite y := fun fy => c3 ⟨fx, (sign_real (by omega)).mpr s, fy⟩
    have p := parity_inf (le_antisymm y2 (not_lt.mp fy))
    rw [minus_one y0 y2 x1 c4 (by rw [p]; decide)]
    unfold signWord
    rw [p, show ((2#32 : W) == 1#32) = false by decide, Bool.cond_false, BitVec.zero_or]
  rw [ite_eq_right c4]
  have rest : x.toNat % 2^31 = 0 ∨ x.toNat % 2^31 = 0x7f800000 ∨ y.toNat % 2^31 = 0x7f800000 := by
    by_contra q
    obtain ⟨q1, q⟩ := not_or.mp q
    obtain ⟨q2, q3⟩ := not_or.mp q
    have fx : EFT.Lane.finite x := lt_of_le_of_ne x2 q2
    have fy : EFT.Lane.finite y := lt_of_le_of_ne y2 q3
    have n0 : real x ≠ 0 := mt zero_real.mp q1
    have n1 : ¬ real x < 0 := fun q => c3 ⟨fx, q, fy⟩
    exact h ⟨fx, fy, .inl (lt_of_le_of_ne (not_lt.mp n1) n0.symm)⟩
  rw [zero_or_inf y0 x1 x2 y2 (.inl c4) rest]
  have w : signWord x y = if 2^31 ≤ x.toNat ∧ IsOdd y then 0x80000000#32 else 0#32 := by
    unfold signWord
    rw [odd, and_high]
    by_cases b : IsOdd y
    · rw [decide_eq_true b, Bool.cond_true]
      by_cases a : 2^31 ≤ x.toNat
      · rw [decide_eq_true a, ite_eq_left ⟨a, b⟩, Bool.cond_true]
      · rw [decide_eq_false a, ite_eq_right fun q => a q.1, Bool.cond_false]
    · rw [decide_eq_false b, Bool.cond_false, ite_eq_right fun q => b q.2]
  rw [w]

end AsIfReal.Math64
