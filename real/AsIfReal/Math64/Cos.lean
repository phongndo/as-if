import AsIfReal.Math64.SinCos
import AsIfReal.Math64.Turn
import AsIf.Math64.Source.Cos

/-!
**`as_if_cos_cr` rounds `cos x` correctly for every binary64 `x`**: `cos_correct` for the finite
ones, with the zeros (`cos_zeros`), and `cos_special` for the infinities and NaNs.
-/

namespace AsIfReal.Math64.Cos
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SinCos SineSign

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

/-- Below `2^-27` the cosine is closer to 1 than to the number before it. -/
theorem small (h : x.toNat % 2^63 < 0x3e40000000000000) :
    Rounds64 (cos (real64 x)) 0x3ff0000000000000#64 := by
  have X1 : |real64 x| ≤ 1/2^27 := by
    obtain ⟨-, b⟩ := real64_power (w := 0x3e40000000000000#64) (b := 996) (by decide) (by norm_num)
      (by norm_num)
    rw [real64_pos (by decide),
      show (0x3e40000000000000#64).toNat = 0x3e40000000000000 from rfl] at b
    have := point_le (f := .binary64) h.le
    rw [b, ← (real64_code x).1] at this
    exact this.trans (by norm_num)
  have near : 1 - 1/2^55 ≤ cos (real64 x) := by
    have l := one_sub_sq_div_two_le_cos (x := real64 x)
    have : (real64 x)^2 ≤ (1/2^27)^2 := by rw [← sq_abs]; gcongr
    norm_num at this ⊢
    linarith
  exact .inl ⟨lt_of_lt_of_le (by norm_num) near, one_near near (cos_le_one _)⟩

/-- The test for a small argument. -/
theorem small_test (x : W64) : BitVec.ult (dabs x) 0x3e40000000000000#64 = true ↔
    x.toNat % 2^63 < 0x3e40000000000000 := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, dabs_toNat]; rfl

/-- The program for any three parts: with unknown parts, Lean cannot try to evaluate them. -/
def program (Q : W → W64 → Sangle) (R : Sdd → Sguess) (N : ℕ → W → W64 → W64 → Option W64)
    (fuel : ℕ) (x : W64) : Option W64 :=
  let u : W64 := dabs x
  cond (BitVec.ule 0x7ff0000000000000#64 u) (some (dsub x x)) <|
  cond (BitVec.ult u 0x3e40000000000000#64) (some 0x3ff0000000000000#64) <|
  let t : Sangle := Q 1#32 u
  let sign : W64 := (BitVec.setWidth 64 t.q <<< 62) &&& 0x8000000000000000#64
  let r : Sguess := R (asif_m64_sine_core t.r.hi t.r.lo t.j)
  cond (r.sure != 0#32) (some (sign ||| r.c)) <|
  match N fuel 1#32 u r.c with
  | none => none
  | some c => some (sign ||| c)

theorem program_eq (fuel : ℕ) (x : W64) : as_if_cos_cr fuel x =
    program asif_m64_quarter_turns asif_m64_sine_round asif_m64_trig_near fuel x := rfl

variable {Q : W → W64 → Sangle} {R : Sdd → Sguess} {N : ℕ → W → W64 → W64 → Option W64} {fuel : ℕ}

theorem program_special (h : ¬ finite x) :
    program Q R N fuel x = some 0x7ff8000000000000#64 := by
  simp only [program, special_test h, Bool.cond_true, dsub_self_special h]

theorem program_small (fx : finite x) (h : x.toNat % 2^63 < 0x3e40000000000000) :
    program Q R N fuel x = some 0x3ff0000000000000#64 := by
  simp only [program, finite_test fx, (small_test x).mpr h, Bool.cond_false, Bool.cond_true]

theorem program_large {t : Sangle} {r : Sguess} {y : W64} (fx : finite x)
    (h : ¬ x.toNat % 2^63 < 0x3e40000000000000) (ht : Q 1#32 (dabs x) = t)
    (hr : R (asif_m64_sine_core t.r.hi t.r.lo t.j) = r)
    (cases : ((r.sure != 0#32) = true ∧ y = r.c) ∨
      ((r.sure != 0#32) = false ∧ N fuel 1#32 (dabs x) r.c = some y)) :
    program Q R N fuel x =
      some (((BitVec.setWidth 64 t.q <<< 62) &&& 0x8000000000000000#64) ||| y) := by
  simp only [program, finite_test fx, Bool.eq_false_iff.mpr (mt (small_test x).mp h),
    Bool.cond_false, ht, hr]
  rcases cases with ⟨c, e⟩ | ⟨c, e⟩
  · rw [c, Bool.cond_true, e]
  · rw [c, Bool.cond_false, e]

/-- **`as_if_cos_cr` returns the rounding of `cos x`** for every finite `x`, for every large enough
number of steps. -/
theorem _root_.AsIfReal.Math64.cos_correct (fx : finite x) :
    ∃ n y, Rounds64 (cos (real64 x)) y ∧ ∀ fuel ≥ n, as_if_cos_cr fuel x = some y := by
  by_cases s : x.toNat % 2^63 < 0x3e40000000000000
  · refine ⟨0, _, small s, fun _ _ => ?_⟩
    rw [program_eq, program_small fx s]
  · have lo : 0x3e40000000000000 ≤ (dabs x).toNat := by rw [dabs_toNat]; omega
    have hi : (dabs x).toNat < 0x7ff0000000000000 := by rw [dabs_toNat]; exact fx
    obtain ⟨q4, S, S0, hS, value, right⟩ := turn (.inr rfl) lo hi
    obtain ⟨n, y, near, cases⟩ := finish lo hi hS right
    obtain ⟨t, ht⟩ : ∃ t, t = asif_m64_quarter_turns 1#32 (dabs x) := ⟨_, rfl⟩
    rw [← ht] at q4 value
    have result := signed S0 near (isNeg (BitVec.setWidth 64 t.q <<< 62))
    have total : cos (real64 x) = cond (isNeg (BitVec.setWidth 64 t.q <<< 62)) (-S) S := by
      rw [turn_bit q4, ← cos_abs, ← real64_dabs]
      exact value
    rw [← sign_word, ← total, ht] at result
    refine ⟨n, _, result, fun fuel hf => ?_⟩
    rw [program_eq]
    exact program_large fx s rfl rfl (cases.imp_right fun h => ⟨h.1, h.2 fuel hf⟩)

/-- `cos 0 = cos(-0) = 1`. -/
theorem _root_.AsIfReal.Math64.cos_zeros (fuel : ℕ) :
    as_if_cos_cr fuel 0#64 = some 0x3ff0000000000000#64 ∧
    as_if_cos_cr fuel 0x8000000000000000#64 = some 0x3ff0000000000000#64 := ⟨rfl, rfl⟩

/-- An infinity or a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.cos_special (fuel : ℕ) (h : ¬ finite x) :
    as_if_cos_cr fuel x = some 0x7ff8000000000000#64 := by
  rw [program_eq, program_special h]

end AsIfReal.Math64.Cos
