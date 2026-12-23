import AsIfReal.Math64.SinCos
import AsIfReal.Math64.Turn
import AsIf.Math64.Source.Sin

/-!
**`as_if_sin_cr` rounds `sin x` correctly for every binary64 `x`**: `sin_correct` for the finite
ones but the zeros, `sin_zeros`, and `sin_special` for the infinities and NaNs.
-/

namespace AsIfReal.Math64.Sin
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SinCos SineSign

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

/-- The last cell before a number is wider than `2^-54` of it, but for the last bits. -/
theorem nearest_below {V : ℝ} {i : ℕ} (hi : i < Format.binary64.inf)
    (lo : point .binary64 (i+1) * (1 - 0.9/2^54) ≤ V) (up : V ≤ point .binary64 (i+1)) :
    Nearest .binary64 V (i+1) := by
  have g := half_gap (f := .binary64) (2*i+1)
  rw [half_odd, show 2*i+1+1 = 2*(i+1) by ring, half_even,
    show 4*Format.binary64.n = 2^54 from rfl, Nat.cast_pow, Nat.cast_ofNat] at g
  have p := point_nonneg (f := .binary64) (i+1)
  have c := cut_pos (f := .binary64) i
  have l := point_lt_cut (f := .binary64) i
  have below : cut .binary64 i < V := by
    generalize cut .binary64 i = C at *
    generalize point .binary64 (i+1) = P at *
    norm_num at g lo ⊢
    linarith
  exact (nearest_of_side hi (l.trans below).le up).1 below

/-- Below `2^-26` the sine is closer to `x` than to the number before it. -/
theorem small (nz : real64 x ≠ 0) (h : x.toNat % 2^63 < 0x3e50000000000000) :
    Rounds64 (sin (real64 x)) x := by
  obtain ⟨c, -, -⟩ := real64_code x
  have X0 : 0 < |real64 x| := abs_pos.mpr nz
  have X1 : |real64 x| ≤ 2^(-26:ℤ) := by
    obtain ⟨-, b⟩ := real64_power (w := 0x3e50000000000000#64) (b := 997) (by decide) (by norm_num)
      (by norm_num)
    rw [real64_pos (by decide),
      show (0x3e50000000000000#64).toNat = 0x3e50000000000000 from rfl] at b
    have := point_le (f := .binary64) h.le
    rw [b, ← c] at this
    exact this
  have m0 : 0 < x.toNat % 2^63 := by
    by_contra z
    rw [Nat.eq_zero_of_not_pos z, point_zero] at c
    exact X0.ne' c
  have near : Nearest .binary64 (sin |real64 x|) (x.toNat % 2^63) := by
    obtain ⟨i, hi⟩ : ∃ i, x.toNat % 2^63 = i + 1 := ⟨x.toNat % 2^63 - 1, by omega⟩
    rw [hi] at c h ⊢
    have finite : i < Format.binary64.inf :=
      lt_trans (by omega : i < 0x3e50000000000000) (by decide +kernel)
    refine nearest_below finite ?_ ?_ <;> rw [← c]
    · generalize |real64 x| = X at *
      have X2 : X ≤ 1/2^26 := X1.trans (by norm_num)
      have b := (abs_le.mp (sin_bound (x := X) (by rw [abs_of_pos X0]; linarith))).1
      rw [abs_of_pos X0] at b
      have q : X^2 ≤ 1/2^52 := by
        calc X^2 ≤ (1/2^26)^2 := by gcongr
          _ = _ := by norm_num
      have t : X^3 ≤ X*(1/2^52) := by
        rw [show X^3 = X*X^2 by ring]; gcongr
      have f : X^5 ≤ X*(1/2^52) := by
        calc X^5 = X*X^2*X^2 := by ring
          _ ≤ X*(1/2^52)*1 := by gcongr; exact q.trans (by norm_num)
          _ = _ := mul_one _
      norm_num at b t f ⊢
      linarith
    · exact (sin_lt X0).le
  have S0 : 0 < sin |real64 x| :=
    sin_pos_of_pos_of_lt_pi X0 (lt_of_le_of_lt (X1.trans (by norm_num : (2:ℝ)^(-26:ℤ) ≤ 1))
      (by linarith [pi_gt_three]))
  have s := real64_sign m0
  have xl := x.isLt
  rcases Nat.lt_or_ge x.toNat (2^63) with p | n
  · rw [abs_of_pos (s.1 p)] at near S0
    rw [Nat.mod_eq_of_lt p] at near
    exact .inl ⟨S0, near⟩
  · rw [abs_of_neg (s.2 n), sin_neg] at near S0
    refine .inr ⟨by linarith, n, ?_⟩
    rwa [show x.toNat - Format.binary64.sign = x.toNat % 2^63 by
      rw [show Format.binary64.sign = 2^63 from rfl]; omega]

/-- The test for a small argument. -/
theorem small_test (x : W64) : BitVec.ult (dabs x) 0x3e50000000000000#64 = true ↔
    x.toNat % 2^63 < 0x3e50000000000000 := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, dabs_toNat]; rfl

/-- The program for any three parts: with unknown parts, Lean cannot try to evaluate them. -/
def program (Q : W → W64 → Sangle) (R : Sdd → Sguess) (N : ℕ → W → W64 → W64 → Option W64)
    (fuel : ℕ) (x : W64) : Option W64 :=
  let u : W64 := dabs x
  cond (BitVec.ule 0x7ff0000000000000#64 u) (some (dsub x x)) <|
  cond (BitVec.ult u 0x3e50000000000000#64) (some x) <|
  let t : Sangle := Q 0#32 u
  let sign : W64 := (x ^^^ (BitVec.setWidth 64 t.q <<< 62)) &&& 0x8000000000000000#64
  let r : Sguess := R (asif_m64_sine_core t.r.hi t.r.lo t.j)
  cond (r.sure != 0#32) (some (sign ||| r.c)) <|
  match N fuel 0#32 u r.c with
  | none => none
  | some c => some (sign ||| c)

theorem program_eq (fuel : ℕ) (x : W64) : as_if_sin_cr fuel x =
    program asif_m64_quarter_turns asif_m64_sine_round asif_m64_trig_near fuel x := rfl

variable {Q : W → W64 → Sangle} {R : Sdd → Sguess} {N : ℕ → W → W64 → W64 → Option W64} {fuel : ℕ}

theorem program_special (h : ¬ finite x) :
    program Q R N fuel x = some 0x7ff8000000000000#64 := by
  simp only [program, special_test h, Bool.cond_true, dsub_self_special h]

theorem program_small (fx : finite x) (h : x.toNat % 2^63 < 0x3e50000000000000) :
    program Q R N fuel x = some x := by
  simp only [program, finite_test fx, (small_test x).mpr h, Bool.cond_false, Bool.cond_true]

theorem program_large {t : Sangle} {r : Sguess} {y : W64} (fx : finite x)
    (h : ¬ x.toNat % 2^63 < 0x3e50000000000000) (ht : Q 0#32 (dabs x) = t)
    (hr : R (asif_m64_sine_core t.r.hi t.r.lo t.j) = r)
    (cases : ((r.sure != 0#32) = true ∧ y = r.c) ∨
      ((r.sure != 0#32) = false ∧ N fuel 0#32 (dabs x) r.c = some y)) :
    program Q R N fuel x =
      some (((x ^^^ (BitVec.setWidth 64 t.q <<< 62)) &&& 0x8000000000000000#64) ||| y) := by
  simp only [program, finite_test fx, Bool.eq_false_iff.mpr (mt (small_test x).mp h),
    Bool.cond_false, ht, hr]
  rcases cases with ⟨c, e⟩ | ⟨c, e⟩
  · rw [c, Bool.cond_true, e]
  · rw [c, Bool.cond_false, e]

/-- **`as_if_sin_cr` returns the rounding of `sin x`** for every finite `x` but the zeros, for every
large enough number of steps. -/
theorem _root_.AsIfReal.Math64.sin_correct (fx : finite x) (nz : real64 x ≠ 0) :
    ∃ n y, Rounds64 (sin (real64 x)) y ∧ ∀ fuel ≥ n, as_if_sin_cr fuel x = some y := by
  by_cases s : x.toNat % 2^63 < 0x3e50000000000000
  · refine ⟨0, x, small nz s, fun _ _ => ?_⟩
    rw [program_eq, program_small fx s]
  · have lo : 0x3e40000000000000 ≤ (dabs x).toNat := by rw [dabs_toNat]; omega
    have hi : (dabs x).toNat < 0x7ff0000000000000 := by rw [dabs_toNat]; exact fx
    obtain ⟨q4, S, S0, hS, value, right⟩ := turn (.inl rfl) lo hi
    obtain ⟨n, y, near, cases⟩ := finish lo hi hS right
    obtain ⟨t, ht⟩ : ∃ t, t = asif_m64_quarter_turns 0#32 (dabs x) := ⟨_, rfl⟩
    rw [← ht] at q4 value
    have result := signed S0 near (isNeg (x ^^^ (BitVec.setWidth 64 t.q <<< 62)))
    have total : sin (real64 x) = cond (isNeg (x ^^^ (BitVec.setWidth 64 t.q <<< 62))) (-S) S := by
      have value : sin |real64 x| = cond (decide (2 ≤ t.q.toNat)) (-S) S := by
        rw [← real64_dabs]; exact value
      rw [neg_xor, turn_bit q4]
      conv_lhs => rw [real_sign x]
      cases isNeg x
      · rw [Bool.cond_false, value, Bool.false_xor]
      · rw [Bool.cond_true, sin_neg, value]
        cases decide (2 ≤ t.q.toNat) <;> simp
    rw [← sign_word, ← total, ht] at result
    refine ⟨n, _, result, fun fuel hf => ?_⟩
    rw [program_eq]
    exact program_large fx s rfl rfl (cases.imp_right fun h => ⟨h.1, h.2 fuel hf⟩)

/-- A zero gives itself: `sin 0 = 0` and `sin(-0) = -0`. -/
theorem _root_.AsIfReal.Math64.sin_zeros (fuel : ℕ) (h : real64 x = 0) :
    as_if_sin_cr fuel x = some x := by
  have m0 : x.toNat % 2^63 = 0 := by
    by_contra n
    have s := real64_sign (Nat.pos_of_ne_zero n)
    rcases Nat.lt_or_ge x.toNat (2^63) with l | l
    · exact (s.1 l).ne' h
    · exact (s.2 l).ne h
  have fx : finite x := by
    show x.toNat % 2^63 < 0x7ff0000000000000
    omega
  rw [program_eq, program_small fx (by omega)]

/-- An infinity or a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.sin_special (fuel : ℕ) (h : ¬ finite x) :
    as_if_sin_cr fuel x = some 0x7ff8000000000000#64 := by
  rw [program_eq, program_special h]

end AsIfReal.Math64.Sin
