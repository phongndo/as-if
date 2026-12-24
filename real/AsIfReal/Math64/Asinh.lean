import AsIf.Math64.Cbrt
import AsIf.Math64.Source.Asinh
import AsIfReal.Math64.ArcCore
import AsIfReal.Math64.LogDd

/-!
**`as_if_asinh_cr` rounds correctly** for every binary64 word: `asinh_correct` for the finite
numbers that are not 0, `asinh_zeros` and `asinh_special` for the others.
-/

namespace AsIfReal.Math64.Asinh
open AsIf AsIf.Math64 AsIf.Float64 Real LogCore SineSign DdRound ArcCore

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! ## Bounds of the function -/

/-- `x - x^3/6`, with all smaller terms in the constant. -/
theorem small_bounds {X : ℝ} (X0 : 0 < X) (X1 : X ≤ 1/2^26) :
    X * (1 - 9/10/2^54) ≤ arsinh X ∧ arsinh X ≤ X := by
  obtain ⟨t, ht⟩ : ∃ t, t = arsinh X := ⟨_, rfl⟩
  have e : sinh t = X := by rw [ht, sinh_arsinh]
  have t0 : 0 < t := by rw [ht]; exact arsinh_pos_iff.mpr X0
  have t1 : t ≤ X := by rw [← e]; exact self_le_sinh_iff.mpr t0.le
  rw [← ht]
  refine ⟨?_, t1⟩
  have t2 : t ≤ 1/2^26 := t1.trans X1
  have b1 := abs_le.mp (exp_bound (x := t) (by rw [abs_of_pos t0]; linarith) (n := 5) (by norm_num))
  have b2 := abs_le.mp (exp_bound (x := -t) (by rw [abs_neg, abs_of_pos t0]; linarith) (n := 5)
    (by norm_num))
  rw [abs_neg] at b2
  rw [abs_of_pos t0] at b1 b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b1 b2
  rw [sinh_eq] at e
  have q : t^3 ≤ X * (1/2^52) := by
    calc t^3 = t*(t*t) := by ring
      _ ≤ X*(1/2^26*(1/2^26)) := by gcongr
      _ = _ := by norm_num
  have f : t^5 ≤ X * (1/2^52) * (1/2^52) := by
    calc t^5 = t^3*(t*t) := by ring
      _ ≤ X * (1/2^52) * (1/2^26*(1/2^26)) := by gcongr
      _ = _ := by norm_num
  norm_num at b1 b2 q f ⊢
  linarith

/-- The number whose logarithm is `arsinh`. -/
theorem sum_bounds {X : ℝ} (X0 : 0 < X) :
    1 + X ≤ X + √(1 + X^2) ∧ 2*X ≤ X + √(1 + X^2) ∧ X + √(1 + X^2) ≤ 2*X + 1/(2*X) ∧
      X + √(1 + X^2) ≤ 1 + 2*X := by
  have a : 1 ≤ √(1 + X^2) := by
    rw [le_sqrt (by norm_num) (by positivity)]; linarith [sq_nonneg X]
  have b : X ≤ √(1 + X^2) := by
    rw [le_sqrt X0.le (by positivity)]; linarith
  have c : √(1 + X^2) ≤ X + 1/(2*X) := by
    rw [sqrt_le_left (by positivity)]
    have : (X + 1/(2*X))^2 = X^2 + 1 + (1/(2*X))^2 := by field_simp; ring
    linarith [sq_nonneg (1/(2*X))]
  have d : √(1 + X^2) ≤ 1 + X := by
    rw [sqrt_le_left (by positivity)]
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem low_bound {X : ℝ} (X0 : 0 < X) : X/(1+X) ≤ arsinh X := by
  have S := (sum_bounds X0).1
  have p : 0 < 1 + X := by linarith
  have a := one_sub_inv_le_log_of_pos p
  have b := log_le_log p S
  rw [show 1 - (1+X)⁻¹ = X/(1+X) by field_simp; ring] at a
  exact a.trans b

/-- For large numbers the root is close to the number. -/
theorem large_bounds {X : ℝ} (X1 : 2^40 ≤ X) :
    0 ≤ arsinh X - log (2*X) ∧ arsinh X - log (2*X) ≤ 1/2^80 := by
  have X0 : 0 < X := lt_of_lt_of_le (by norm_num) X1
  obtain ⟨-, a, b, -⟩ := sum_bounds X0
  have p : 0 < 2*X := by linarith
  have S : 0 < X + √(1 + X^2) := p.trans_le a
  refine ⟨sub_nonneg.mpr (log_le_log p a), ?_⟩
  unfold arsinh
  rw [← log_div S.ne' p.ne']
  refine (log_le_sub_one_of_pos (div_pos S p)).trans ?_
  rw [div_sub_one p.ne', div_le_iff₀ p]
  have c : 1/(2*X) ≤ 1/2^41 :=
    one_div_le_one_div_of_le (by norm_num) (by norm_num at X1 ⊢; linarith)
  norm_num at *
  linarith

/-! ## The approximation -/

/-- `asif_m64_asinh_core` from `2^-26` to `2^40`. -/
theorem core_spec {u : W64} (fu : finite u) (lo : 1/2^26 ≤ real64 u) (hi : real64 u ≤ 2^40) :
    Approx (1/2^53) (17/16/2^65) (asif_m64_asinh_core u) (arsinh (real64 u)) ∧
      |realDD (asif_m64_asinh_core u) - arsinh (real64 u)| ≤ 17/16/2^72 := by
  obtain ⟨X, hX⟩ : ∃ X, X = real64 u := ⟨_, rfl⟩
  have wide (n : ℕ) (hn : 100 ≤ n) : (2:ℝ)^100 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  have narrow (n : ℕ) (hn : 100 ≤ n) : (1:ℝ)/2^n ≤ 1/2^100 :=
    one_div_le_one_div_of_le (by positivity) (wide n hn)
  have fone : finite 0x3ff0000000000000#64 := by unfold finite; decide +kernel
  rw [← hX] at lo hi ⊢
  have X0 : 0 < X := lt_of_lt_of_le (by norm_num) lo
  have sq1 : X*X ≤ 2^80 := by
    calc X*X ≤ 2^40*2^40 := by gcongr
      _ = _ := by norm_num
  have sq2 : 1/2^52 ≤ X*X := by
    calc (1:ℝ)/2^52 = 1/2^26*(1/2^26) := by norm_num
      _ ≤ _ := by gcongr
  have sq0 : 0 < X*X := mul_pos X0 X0
  -- The square.
  obtain ⟨fp, -, ep, lp⟩ := two_prod_exact fu fu (by
      rw [← hX, abs_of_pos sq0]
      exact (sq1.trans (by norm_num)).trans (wide _ (by norm_num))) (.inl (by
      rw [← hX, abs_of_pos sq0]
      refine le_trans ?_ sq2
      rw [show (1:ℝ)/2^52 = 2^(-52:ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have square : Approx (1/2^52) 0 (asif_m64_two_prod u u) (X*X) := by
    refine ⟨⟨fp, ?_⟩, by rw [ep, hX]; simp⟩
    rw [← hX] at ep lp
    have := abs_add_le (real64 (asif_m64_two_prod u u).hi) (real64 (asif_m64_two_prod u u).lo)
    unfold realDD at ep
    rw [ep] at this
    norm_num at *
    linarith [abs_nonneg (real64 (asif_m64_two_prod u u).hi)]
  have one : Approx (1/2^52) 0 ⟨0x3ff0000000000000#64, 0x0000000000000000#64⟩ 1 := by
    have := (Approx.word fone).mono (μ := 1/2^52) (by norm_num) le_rfl
    rwa [LogRound.real64_one] at this
  have in900 {v : ℝ} (v0 : 0 ≤ v) (h : v ≤ 2^100) : |v| ≤ 2^900 := by
    rw [abs_of_nonneg v0]; exact h.trans (wide _ (by norm_num))
  have mid {v : ℝ} (h1 : 1/2^100 ≤ v) (h : v ≤ 2^100) : Mid v := by
    unfold Mid
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) h1)]
    exact ⟨(narrow _ (by norm_num)).trans h1, h.trans (wide _ (by norm_num))⟩
  have p := one.add square (C := 1) (μ := 1/2^51) (E := 6/2^106) (in900 (by norm_num) (by norm_num))
    (in900 sq0.le (sq1.trans (by norm_num))) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
    (by norm_num) (far_same_sign (by linarith)) (by norm_num) (by norm_num)
  have r := p.sqrt (μ := 1/2^51) (E := 22/2^106) (by linarith)
    (mid (by norm_num; linarith) (by norm_num at sq1 ⊢; linarith)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have word : Approx (1/2^51) (22/2^106) ⟨u, 0x0000000000000000#64⟩ X := by
    rw [hX]; exact (Approx.word fu).mono (by norm_num) (by norm_num)
  obtain ⟨S1, -, -, S2⟩ := sum_bounds X0
  rw [show X^2 = X*X by ring] at S1 S2
  have R0 := sqrt_nonneg (1 + X*X)
  have s := word.add r (C := 1) (μ := 1/2^50) (E := 1/2^101)
    (in900 X0.le (hi.trans (by norm_num))) (in900 R0 (by norm_num at hi ⊢; linarith)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (far_same_sign (mul_nonneg X0.le R0)) (by norm_num) (by norm_num)
  have far := low_bound X0
  have far : 1/2^28 ≤ arsinh X := by
    refine le_trans ?_ far
    rw [le_div_iff₀ (by linarith)]
    norm_num at lo ⊢
    linarith
  have total : log (X + √(1 + X*X)) = arsinh X := by unfold arsinh; rw [sq]
  have l := log_dd_spec s le_rfl (by norm_num)
    ((narrow _ (by norm_num)).trans (le_trans (by norm_num) (by linarith : 1 ≤ X + √(1 + X*X))))
    (le_trans (by norm_num at hi ⊢; linarith : X + √(1 + X*X) ≤ 2^100) (wide _ (by norm_num)))
    (by rw [total, abs_of_pos (lt_of_lt_of_le (by norm_num) far)]; exact far)
  rw [total] at l
  exact l

/-- The approximation of the program, and the size of the result. -/
theorem approx {u : W64} (u1 : u.toNat < 0x7ff0000000000000) (lo : 1/2^26 ≤ real64 u) :
    Right (arsinh (real64 u)) (asif_m64_dd_near
      (cond (BitVec.ult u 0x4270000000000000#64) (asif_m64_asinh_core u) (asif_m64_ln_twice u))
      (cond (BitVec.ult u 0x3fe0000000000000#64) 64#32 70#32)) ∧ arsinh (real64 u) ≤ 1000 := by
  have X0 : 0 < real64 u := lt_of_lt_of_le (by norm_num) lo
  have fu : finite u := by show u.toNat % 2^63 < 0x7ff0000000000000; omega
  have low := low_bound X0
  have t1 := test_power (w := 0x4270000000000000#64) (b := 1063) rfl (by norm_num) (by norm_num)
    (v := u) (by omega)
  have t2 := test_power (w := 0x3fe0000000000000#64) (b := 1022) rfl (by norm_num) (by norm_num)
    (v := u) (by omega)
  rw [show (2:ℝ)^(((1063:ℕ):ℤ) - 1023) = 2^40 by norm_num] at t1
  rw [show (2:ℝ)^(((1022:ℕ):ℤ) - 1023) = 1/2 by norm_num] at t2
  have V1 : 1/2^27 ≤ arsinh (real64 u) := by
    refine le_trans ?_ low
    rw [le_div_iff₀ (by linarith)]
    norm_num at lo ⊢
    linarith
  have V0 : 0 < arsinh (real64 u) := lt_of_lt_of_le (by norm_num) V1
  have V2 : BitVec.ult u 0x3fe0000000000000#64 = false → 1/3 ≤ arsinh (real64 u) := by
    intro h
    rw [h] at t2
    refine le_trans ?_ low
    have := not_lt.mp (mt t2.mpr (by decide))
    rw [le_div_iff₀ (by linarith)]
    linarith
  have tiny : (1:ℝ)/2^899 ≤ 1/2^27 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨l1, l2⟩ := log_two_bounds
  have pow (n : ℕ) : log (2^n) = n * log 2 := Real.log_pow 2 n
  cases c : BitVec.ult u 0x4270000000000000#64
  · rw [c] at t1
    have big := not_lt.mp (mt t1.mpr (by decide))
    obtain ⟨a1, a2⟩ := large_bounds big
    have s := ln_twice_spec u1 big
    have L0 : 0 < log (2*real64 u) := log_pos (by norm_num at big; linarith)
    have L1 : log (2*real64 u) ≤ 800 := by
      have := log_le_log X0 (finite_top u1)
      rw [log_mul (by norm_num) X0.ne']
      rw [pow] at this
      push_cast at this
      linarith
    have near := s.near
    rw [abs_of_pos L0] at near
    have L2 : 1 ≤ log (2*real64 u) := by
      have := log_le_log (by norm_num) big
      rw [log_mul (by norm_num) X0.ne']
      rw [pow] at this
      push_cast at this
      linarith
    have total : |realDD (asif_m64_ln_twice u) - arsinh (real64 u)| ≤
        9/10/2^70 * arsinh (real64 u) := by
      rw [abs_le] at near ⊢
      norm_num at near a2 ⊢
      constructor <;> linarith
    have V3 : arsinh (real64 u) ≤ 1000 := by norm_num at a2; linarith
    exact ⟨guess (s.low.mono (by norm_num)) (total.trans (by gcongr <;> norm_num)) (fun _ => total)
      (tiny.trans V1) V3, V3⟩
  · rw [c] at t1
    have less := (t1.mp rfl).le
    obtain ⟨s, a⟩ := core_spec fu lo less
    have near := s.near
    rw [abs_of_pos V0] at near
    have V3 : arsinh (real64 u) ≤ 1000 := by
      obtain ⟨p, -, -, q⟩ := sum_bounds X0
      have := log_le_log (by linarith) (q.trans (by norm_num at less ⊢; linarith : _ ≤ (2:ℝ)^42))
      rw [pow] at this
      push_cast at this
      unfold arsinh
      linarith
    refine ⟨guess (s.low.mono (by norm_num)) (near.trans (by gcongr ?_ * _; norm_num))
      (fun h => a.trans ?_) (tiny.trans V1) V3, V3⟩
    have := V2 h
    norm_num
    linarith

/-! ## The program -/

theorem kind_two {u : W64} (t : ℝ) :
    real64 u < hyper 2#32 t ↔ arsinh (real64 u) < t := by
  rw [hyper_sinh, ← arsinh_lt_arsinh, arsinh_sinh]

variable {x : W64}

theorem small_test (x : W64) : BitVec.ult (dabs x) 0x3e50000000000000#64 = true ↔
    |real64 x| < 1/2^26 := by
  rw [test_power (b := 997) rfl (by norm_num) (by norm_num) (dabs_small x), real64_dabs,
    show (2:ℝ)^(((997:ℕ):ℤ) - 1023) = 1/2^26 by norm_num]

theorem program_small (fuel : ℕ) (fx : finite x) (h : |real64 x| < 1/2^26) :
    as_if_asinh_cr fuel x = some x := by
  unfold as_if_asinh_cr
  dsimp only
  rw [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, finite_test fx, (small_test x).mpr h,
    Bool.cond_false, Bool.cond_true]

theorem program_large (fuel : ℕ) (fx : finite x) (h : ¬ |real64 x| < 1/2^26) {r : Sguess}
    (hr : asif_m64_dd_near (cond (BitVec.ult (dabs x) 0x4270000000000000#64)
      (asif_m64_asinh_core (dabs x)) (asif_m64_ln_twice (dabs x)))
      (cond (BitVec.ult (dabs x) 0x3fe0000000000000#64) 64#32 70#32) = r) :
    as_if_asinh_cr fuel x = cond (r.sure != 0#32) (some ((x ^^^ dabs x) ||| r.c))
      (match asif_m64_arc_near fuel 2#32 (dabs x) r.c with
        | none => none
        | some c => some ((x ^^^ dabs x) ||| c)) := by
  unfold as_if_asinh_cr
  dsimp only
  rw [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, finite_test fx,
    Bool.eq_false_iff.mpr (mt (small_test x).mp h), Bool.cond_false, Bool.cond_false, hr]
  rfl

/-- **`as_if_asinh_cr` returns the rounding of `arsinh x`** for every finite `x` but the zeros, for
every large enough number of steps. -/
theorem _root_.AsIfReal.Math64.asinh_correct (fx : finite x) (nz : real64 x ≠ 0) :
    ∃ n y, Rounds64 (arsinh (real64 x)) y ∧ ∀ fuel ≥ n, as_if_asinh_cr fuel x = some y := by
  have X0 : 0 < |real64 x| := abs_pos.mpr nz
  by_cases s : |real64 x| < 1/2^26
  · obtain ⟨a, b⟩ := small_bounds X0 s.le
    exact ⟨0, x, keep arsinh_neg fx nz ⟨a, b.trans (le_mul_of_one_le_right X0.le (by norm_num))⟩,
      fun fuel _ => program_small fuel fx s⟩
  · have hi : (dabs x).toNat < 0x7ff0000000000000 := by rw [dabs_toNat]; exact fx
    have lo : 0 < (dabs x).toNat := by rw [dabs_toNat]; exact (magnitude_range fx nz).1
    have e := real64_dabs x
    obtain ⟨right, V1⟩ := approx hi (by rw [e]; exact not_lt.mp s)
    obtain ⟨n, y, near, run⟩ := finish (kind := 2#32) (fun c => (x ^^^ dabs x) ||| c) lo hi right V1
      (by rw [hyper_sinh, sinh_arsinh]) (fun t _ => kind_two t)
    rw [e] at near
    exact ⟨n, _, odd_rounds arsinh_neg (arsinh_pos_iff.mpr X0) near,
      fun fuel hf => (program_large fuel fx s rfl).trans (run fuel hf)⟩

/-- A zero gives itself: `asinh 0 = 0` and `asinh(-0) = -0`. -/
theorem _root_.AsIfReal.Math64.asinh_zeros (fuel : ℕ) (h : real64 x = 0) :
    as_if_asinh_cr fuel x = some x := by
  refine program_small fuel ?_ (by rw [h]; norm_num)
  have := zero_code h
  show x.toNat % 2^63 < 0x7ff0000000000000
  omega

/-- An infinity gives itself, and a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.asinh_special (fuel : ℕ) (h : ¬ finite x) :
    as_if_asinh_cr fuel x =
      some (if x.toNat % 2^63 = 0x7ff0000000000000 then x else 0x7ff8000000000000#64) := by
  have l : ¬ x.toNat % 2^63 < 0x7ff0000000000000 := h
  unfold as_if_asinh_cr
  dsimp only
  rw [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, special_test h, Bool.cond_true]
  congr 1
  split_ifs with c
  · have xl := x.isLt
    have : x = 0x7ff0000000000000#64 ∨ x = 0xfff0000000000000#64 := by
      rcases Nat.lt_or_ge x.toNat (2^63) with p | n
      · exact .inl (BitVec.eq_of_toNat_eq (by
          rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega))
      · exact .inr (BitVec.eq_of_toNat_eq (by
          rw [show (0xfff0000000000000#64).toNat = 0xfff0000000000000 from rfl]; omega))
    rcases this with rfl | rfl <;> decide +kernel
  · exact dadd_nan (by omega)

end AsIfReal.Math64.Asinh
