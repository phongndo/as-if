import AsIfReal.Math64.Fmod
import AsIfReal.Math64.Fma
import AsIfReal.Math64.Hypot
import AsIfReal.Math64.Fmodf
import AsIfReal.Math64.Fmaf
import AsIfReal.Math64.Hypotf
import AsIfReal.Math64.Powf
import AsIfReal.Math64.Atan2f
import AsIfReal.Math64.Pow
import AsIfReal.Math64.Atan2

/-!
One statement for each function of two or three words, for all of them, as a chain of `if`s: `fmod`,
`fma`, `hypot`, `pow`, `atan2`, `fmodf`, `fmaf`, `hypotf`, `powf` and `atan2f`. It follows from the
theorems of each function, and adds no fact about the programs: the limits of those theorems hold
here too. No bound on the number of steps of `pow`, `atan2`, `powf` and `atan2f` is proved.

The names from other files that the statements use:

* `real64 x`, `real x`: the real number of a finite word.
* `Nearest64 v r`: `r` is the rounding of the real number `v ≥ 0` to nearest, ties to even.
* `Rounds64 v r`: the same for `v ≠ 0` of both signs. The word `r` has the sign of `v`, also when it
  is a zero, and no word has this property for `v = 0`.
* `IsOdd64 y`: `y` is a finite odd integer.
* `isNeg x`: the sign bit of `x`, also of a zero, and `withSign y c`: `c` with the sign bit of `y`.
* `x.toNat % 2^63`: the word without its sign bit, and `x.msb` is the sign bit.

`Nearest32`, `Rounds32`, `IsOdd`, `neg` and `withSign` are the same for binary32.
-/

namespace AsIfReal.Math64.TotalPairs
open AsIf AsIf.Math64 AsIfReal AsIfReal.Math64
open Classical

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

abbrev nan : W64 := 0x7ff8000000000000#64
abbrev inf : W64 := 0x7ff0000000000000#64
abbrev NaN (x : W64) : Prop := 0x7ff0000000000000 < x.toNat % 2^63
abbrev Inf (x : W64) : Prop := x.toNat % 2^63 = 0x7ff0000000000000
abbrev Zero (x : W64) : Prop := x.toNat % 2^63 = 0
abbrev Fin (x : W64) : Prop := x.toNat % 2^63 < 0x7ff0000000000000

/-- For every large enough number of steps the result is `r`. -/
def Ends {α : Type} (f : ℕ → Option α) (r : α) : Prop := ∃ n, ∀ fuel ≥ n, f fuel = some r

theorem fmod_total (x y : W64) : let r := as_if_fmod_cr x y
    if NaN x ∨ NaN y ∨ Inf x ∨ Zero y then r = nan
    else if Inf y then Fin x ∧ r = x
    else Fin x ∧ Fin y ∧ Fin r ∧ real64 r = real64 x - real64 y * truncate (real64 x / real64 y) ∧
      |real64 r| < |real64 y| ∧ r.msb = x.msb := by
  intro r
  by_cases h : Float64.finite x ∧ Float64.finite y ∧ y.toNat % 2^63 ≠ 0
  · have a : Fin x := h.1
    have b : Fin y := h.2.1
    have z := h.2.2
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨a, b, fmod_correct h.1 h.2.1 (mt (Fmod.real64_eq_zero y).mp z)⟩
  · have s := fmod_special h
    have h' : ¬ (Fin x ∧ Fin y ∧ y.toNat % 2^63 ≠ 0) := h
    split_ifs with c d
    · exact s.trans (ite_eq_left (by omega))
    · exact ⟨by omega, s.trans (ite_eq_right (by omega))⟩
    · omega

theorem fma_total (x y z : W64) : let r := as_if_fma_cr x y z
    if NaN x ∨ NaN y ∨ NaN z then r = nan
    else if Inf x ∧ Zero y ∨ Zero x ∧ Inf y then r = nan
    else if Inf x ∨ Inf y then
      if Inf z ∧ z.msb ≠ (x.msb ^^ y.msb) then r = nan
      else r = bif x.msb ^^ y.msb then 0xfff0000000000000#64 else inf
    else if Inf z then r = z
    else Fin x ∧ Fin y ∧ Fin z ∧
      if real64 x * real64 y + real64 z = 0 then
        r = bif (x.msb ^^ y.msb) && z.msb then 0x8000000000000000#64 else 0#64
      else Rounds64 (real64 x * real64 y + real64 z) r := by
  intro r
  by_cases h : Float64.finite x ∧ Float64.finite y ∧ Float64.finite z
  · have a : Fin x := h.1
    have b : Fin y := h.2.1
    have c : Fin z := h.2.2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨a, b, c, ?_⟩
    split_ifs with v
    · exact fma_zero h.1 h.2.1 h.2.2 v
    · exact fma_correct h.1 h.2.1 h.2.2 v
  · have s := fma_special h
    have h' : ¬ (Fin x ∧ Fin y ∧ Fin z) := h
    split_ifs with c1 c2 c3 c4 c5
    · exact s.trans (ite_eq_left c1)
    · exact s.trans (by rw [ite_eq_right c1, ite_eq_left (by omega), ite_eq_left (by omega)])
    · exact s.trans (by rw [ite_eq_right c1, ite_eq_left c3, ite_eq_left (.inr (.inr c4))])
    · refine s.trans ?_
      rw [ite_eq_right c1, ite_eq_left c3, ite_eq_right]
      · rfl
      · rintro (k | k | k)
        · omega
        · omega
        · exact c4 k
    · refine s.trans ?_
      rw [ite_eq_right c1, ite_eq_right c3]
      rcases Fma.kinds64 z with ⟨k, -⟩ | ⟨-, -, k, -⟩ | ⟨-, -, k, -⟩
      · omega
      · exact k.symm
      · exact absurd c5 k
    all_goals exact absurd ⟨by omega, by omega, by omega⟩ h'

theorem hypot_total (x y : W64) : let r := as_if_hypot_cr x y
    if Inf x ∨ Inf y then r = inf else if NaN x ∨ NaN y then r = nan
    else Fin x ∧ Fin y ∧ Nearest64 (√(real64 x ^ 2 + real64 y ^ 2)) r := by
  intro r
  by_cases h : Float64.finite x ∧ Float64.finite y
  · have a : Fin x := h.1
    have b : Fin y := h.2
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨a, b, hypot_correct h.1 h.2⟩
  · have s := hypot_special h
    have h' : ¬ (Fin x ∧ Fin y) := h
    split_ifs with c d
    · exact s.trans (ite_eq_left c)
    · exact s.trans (ite_eq_right c)
    · omega

/-- The first two cases are the numbers with a power. The last one is F.10.4.4 of C11, in one
expression: a zero or an infinity, and it is an infinity for `|x| > 1` with `y > 0` and for
`|x| < 1` with `y < 0`. -/
theorem pow_total (x y : W64) : ∃ r, Ends (as_if_pow_cr · x y) r ∧
    if Fin x ∧ Fin y ∧ 0 < real64 x then Nearest64 (real64 x ^ real64 y) r
    else if Fin x ∧ Fin y ∧ real64 x < 0 ∧ ∃ n : ℤ, real64 y = n then
      ∃ n : ℤ, real64 y = n ∧ Rounds64 (real64 x ^ n) r
    else r = if Zero y ∨ x = 0x3ff0000000000000#64 then 0x3ff0000000000000#64
      else if NaN x ∨ NaN y then nan
      else if Fin x ∧ real64 x < 0 ∧ Fin y then nan
      else if x.toNat % 2^63 = 0x3ff0000000000000 then 0x3ff0000000000000#64
      else (if 2^63 ≤ x.toNat ∧ IsOdd64 y then 0x8000000000000000#64 else 0#64) |||
        (if 0x3ff0000000000000 < x.toNat % 2^63 ↔ y.toNat < 2^63 then inf else 0#64) := by
  by_cases c : Fin x ∧ Fin y ∧ 0 < real64 x
  · obtain ⟨r, h, e⟩ := pow_correct c.1 c.2.1 c.2.2
    exact ⟨r, e, by rw [ite_eq_left c]; exact h⟩
  by_cases d : Fin x ∧ Fin y ∧ real64 x < 0 ∧ ∃ n : ℤ, real64 y = n
  · obtain ⟨n, hn⟩ := d.2.2.2
    obtain ⟨r, h, e⟩ := pow_negative d.1 d.2.1 d.2.2.1 hn
    exact ⟨r, e, by rw [ite_eq_right c, ite_eq_left d]; exact ⟨n, hn, h⟩⟩
  · refine ⟨_, ⟨0, fun n _ => pow_special n ?_⟩, by rw [ite_eq_right c, ite_eq_right d]; congr!⟩
    rintro ⟨a, b, p | p⟩
    · exact c ⟨a, b, p⟩
    · exact d ⟨a, b, p⟩

open SineSign Atan2Word in
/-- The angle of the point `(x, y)`. The constants are the roundings of `π`, `π/2`, `π/4` and
`3π/4`. -/
theorem atan2_total (y x : W64) : ∃ r, Ends (as_if_atan2_cr · y x) r ∧
    if NaN y ∨ NaN x then r = nan
    else if Inf y ∧ Inf x then
      ∃ c, Nearest64 (cond (isNeg x) (3*Real.pi/4) (Real.pi/4)) c ∧ r = withSign y c
    else if Zero y ∨ Inf x then
      ∃ c, Nearest64 (cond (isNeg x) Real.pi 0) c ∧ r = withSign y c
    else if Inf y ∨ Zero x then ∃ c, Nearest64 (Real.pi/2) c ∧ r = withSign y c
    else Fin y ∧ Fin x ∧ Rounds64 (Complex.arg ⟨real64 x, real64 y⟩) r := by
  have z : Nearest64 0 0#64 := by
    have := nearest_point (f := .binary64) (m := 0) (Nat.zero_le _)
    rwa [point_zero] at this
  by_cases a : NaN y ∨ NaN x
  · exact ⟨_, ⟨0, fun n _ => atan2_nan n a⟩, by rw [ite_eq_left a]⟩
  by_cases b : Inf y ∧ Inf x
  · refine ⟨_, ⟨0, fun n _ => atan2_diagonal n b.1 b.2⟩, ?_⟩
    rw [ite_eq_right a, ite_eq_left b]
    exact ⟨_, by cases isNeg x; exacts [rounded_quarter_pi_64, rounded_three_quarters_pi_64], rfl⟩
  by_cases c : Zero y ∨ Inf x
  · refine ⟨_, ⟨0, fun n _ => atan2_axis n (by omega)⟩, ?_⟩
    rw [ite_eq_right a, ite_eq_right b, ite_eq_left c]
    exact ⟨_, by cases isNeg x; exacts [z, rounded_pi_64], rfl⟩
  by_cases d : Inf y ∨ Zero x
  · refine ⟨_, ⟨0, fun n _ => atan2_vertical n (by omega)⟩, ?_⟩
    rw [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_left d]
    exact ⟨_, rounded_half_pi_64, rfl⟩
  · have fy : Fin y := by omega
    have fx : Fin x := by omega
    obtain ⟨r, h, -, e⟩ := atan2_correct fy fx (mt (Fmod.real64_eq_zero y).mp (by omega))
    exact ⟨r, e, by
      rw [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right d]; exact ⟨fy, fx, h⟩⟩

/-! binary32 -/

abbrev nan32 : W := 0x7fc00000#32
abbrev inf32 : W := 0x7f800000#32
abbrev NaN32 (x : W) : Prop := 0x7f800000 < x.toNat % 2^31
abbrev Inf32 (x : W) : Prop := x.toNat % 2^31 = 0x7f800000
abbrev Zero32 (x : W) : Prop := x.toNat % 2^31 = 0
abbrev Fin32 (x : W) : Prop := x.toNat % 2^31 < 0x7f800000

theorem fmodf_total (x y : W) : let r := as_if_fmodf_cr x y
    if NaN32 x ∨ NaN32 y ∨ Inf32 x ∨ Zero32 y then r = nan32
    else if Inf32 y then Fin32 x ∧ r = x
    else Fin32 x ∧ Fin32 y ∧ Fin32 r ∧ real r = real x - real y * truncate (real x / real y) ∧
      |real r| < |real y| ∧ r.msb = x.msb := by
  intro r
  by_cases h : EFT.Lane.finite x ∧ EFT.Lane.finite y ∧ y.toNat % 2^31 ≠ 0
  · have a : Fin32 x := h.1
    have b : Fin32 y := h.2.1
    have z := h.2.2
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨a, b, fmodf_correct h.1 h.2.1 (mt (real_eq_zero y).mp z)⟩
  · have s := fmodf_special h
    have h' : ¬ (Fin32 x ∧ Fin32 y ∧ y.toNat % 2^31 ≠ 0) := h
    split_ifs with c d
    · exact s.trans (ite_eq_left (by omega))
    · exact ⟨by omega, s.trans (ite_eq_right (by omega))⟩
    · omega

theorem inf_word (z : W) (h : Inf32 z) : (bif z.msb then 0xff800000#32 else 0x7f800000#32) = z := by
  have zl := z.isLt
  have m : z.msb = decide (2^31 ≤ z.toNat) := BitVec.msb_eq_decide z
  rw [m]
  apply BitVec.eq_of_toNat_eq
  by_cases c : 2^31 ≤ z.toNat
  · rw [decide_eq_true c]; change 0xff800000 = _; unfold Inf32 at h; omega
  · rw [decide_eq_false c]; change 0x7f800000 = _; unfold Inf32 at h; omega

theorem fmaf_total (x y z : W) : let r := as_if_fmaf_cr x y z
    if NaN32 x ∨ NaN32 y ∨ NaN32 z then r = nan32
    else if Inf32 x ∧ Zero32 y ∨ Zero32 x ∧ Inf32 y then r = nan32
    else if Inf32 x ∨ Inf32 y then
      if Inf32 z ∧ z.msb ≠ (x.msb ^^ y.msb) then r = nan32
      else r = bif x.msb ^^ y.msb then 0xff800000#32 else inf32
    else if Inf32 z then r = z
    else Fin32 x ∧ Fin32 y ∧ Fin32 z ∧
      if real x * real y + real z = 0 then
        r = bif (x.msb ^^ y.msb) && z.msb then 0x80000000#32 else 0#32
      else Rounds32 (real x * real y + real z) r := by
  intro r
  by_cases h : EFT.Lane.finite x ∧ EFT.Lane.finite y ∧ EFT.Lane.finite z
  · have a : Fin32 x := h.1
    have b : Fin32 y := h.2.1
    have c : Fin32 z := h.2.2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨a, b, c, ?_⟩
    split_ifs with v
    · exact fmaf_zero h.1 h.2.1 h.2.2 v
    · exact fmaf_correct h.1 h.2.1 h.2.2 v
  · have s := fmaf_special h
    have h' : ¬ (Fin32 x ∧ Fin32 y ∧ Fin32 z) := h
    split_ifs with c1 c2 c3 c4 c5
    · exact s.trans (ite_eq_left c1)
    · exact s.trans (by rw [ite_eq_right c1, ite_eq_left (by omega), ite_eq_left (by omega)])
    · exact s.trans (by rw [ite_eq_right c1, ite_eq_left c3, ite_eq_left (.inr (.inr c4))])
    · refine s.trans ?_
      rw [ite_eq_right c1, ite_eq_left c3, ite_eq_right]
      · rfl
      · rintro (k | k | k)
        · omega
        · omega
        · exact c4 k
    · refine s.trans ?_
      rw [ite_eq_right c1, ite_eq_right c3]
      exact inf_word z c5
    all_goals exact absurd ⟨by omega, by omega, by omega⟩ h'

theorem hypotf_total (x y : W) : let r := as_if_hypotf_cr x y
    if Inf32 x ∨ Inf32 y then r = inf32 else if NaN32 x ∨ NaN32 y then r = nan32
    else Fin32 x ∧ Fin32 y ∧ Nearest32 (√(real x ^ 2 + real y ^ 2)) r := by
  intro r
  by_cases h : EFT.Lane.finite x ∧ EFT.Lane.finite y
  · have a : Fin32 x := h.1
    have b : Fin32 y := h.2
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨a, b, hypotf_correct h.1 h.2⟩
  · have s := hypotf_special h
    have h' : ¬ (Fin32 x ∧ Fin32 y) := h
    split_ifs with c d
    · exact s.trans (ite_eq_left c)
    · exact s.trans (ite_eq_right c)
    · omega

/-- The last case is F.10.4.4 of C11, in one expression. -/
theorem powf_total (x y : W) : ∃ r, Ends (as_if_powf_cr · x y) r ∧
    if Fin32 x ∧ Fin32 y ∧ 0 < real x then Nearest32 (real x ^ real y) r
    else if Fin32 x ∧ Fin32 y ∧ real x < 0 ∧ ∃ n : ℤ, real y = n then
      ∃ n : ℤ, real y = n ∧ Rounds32 (real x ^ n) r
    else r = if Zero32 y ∨ x = 0x3f800000#32 then 0x3f800000#32
      else if NaN32 x ∨ NaN32 y then nan32
      else if EFT.Lane.finite x ∧ real x < 0 ∧ EFT.Lane.finite y then nan32
      else if x.toNat % 2^31 = 0x3f800000 then 0x3f800000#32
      else (if 2^31 ≤ x.toNat ∧ IsOdd y then 0x80000000#32 else 0#32) |||
        (if 0x3f800000 < x.toNat % 2^31 ↔ y.toNat < 2^31 then inf32 else 0#32) := by
  by_cases c : Fin32 x ∧ Fin32 y ∧ 0 < real x
  · obtain ⟨r, h, e⟩ := powf_correct c.1 c.2.1 c.2.2
    exact ⟨r, e, by rw [ite_eq_left c]; exact h⟩
  by_cases d : Fin32 x ∧ Fin32 y ∧ real x < 0 ∧ ∃ n : ℤ, real y = n
  · obtain ⟨n, hn⟩ := d.2.2.2
    obtain ⟨r, h, e⟩ := powf_negative d.1 d.2.1 d.2.2.1 hn
    exact ⟨r, e, by rw [ite_eq_right c, ite_eq_left d]; exact ⟨n, hn, h⟩⟩
  · refine ⟨_, ⟨0, fun n _ => powf_special n ?_⟩, by rw [ite_eq_right c, ite_eq_right d]⟩
    rintro ⟨a, b, p | p⟩
    · exact c ⟨a, b, p⟩
    · exact d ⟨a, b, p⟩

open Atan2 in
/-- The constants are the roundings of `π`, `π/2`, `π/4` and `3π/4`. -/
theorem atan2f_total (y x : W) : ∃ r, Ends (as_if_atan2f_cr · y x) r ∧
    if NaN32 y ∨ NaN32 x then r = nan32
    else if Inf32 y ∧ Inf32 x then ∃ c, Nearest32 (cond (neg x) (3*Real.pi/4) (Real.pi/4)) c ∧ r = withSign y c
    else if Zero32 y ∨ Inf32 x then ∃ c, Nearest32 (cond (neg x) Real.pi 0) c ∧ r = withSign y c
    else if Inf32 y ∨ Zero32 x then ∃ c, Nearest32 (Real.pi/2) c ∧ r = withSign y c
    else Fin32 y ∧ Fin32 x ∧ Rounds32 (Complex.arg ⟨real x, real y⟩) r := by
  have z : Nearest32 0 0#32 := by
    have := nearest_point (f := .binary32) (m := 0) (Nat.zero_le _)
    rwa [point_zero] at this
  by_cases a : NaN32 y ∨ NaN32 x
  · exact ⟨_, ⟨0, fun n _ => atan2f_nan n a⟩, by rw [ite_eq_left a]⟩
  by_cases b : Inf32 y ∧ Inf32 x
  · refine ⟨_, ⟨0, fun n _ => atan2f_diagonal n b.1 b.2⟩, ?_⟩
    rw [ite_eq_right a, ite_eq_left b]
    exact ⟨_, by cases neg x; exacts [rounded_quarter_pi, rounded_three_quarters_pi], rfl⟩
  by_cases c : Zero32 y ∨ Inf32 x
  · refine ⟨_, ⟨0, fun n _ => atan2f_axis n (by omega)⟩, ?_⟩
    rw [ite_eq_right a, ite_eq_right b, ite_eq_left c]
    exact ⟨_, by cases neg x; exacts [z, rounded_pi], rfl⟩
  by_cases d : Inf32 y ∨ Zero32 x
  · refine ⟨_, ⟨0, fun n _ => atan2f_vertical n (by omega)⟩, ?_⟩
    rw [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_left d]
    exact ⟨_, rounded_half_pi, rfl⟩
  · have fy : Fin32 y := by omega
    have fx : Fin32 x := by omega
    obtain ⟨r, h, -, e⟩ := atan2f_correct fy fx (mt (real_eq_zero y).mp (by omega))
    exact ⟨r, e, by rw [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right d]; exact ⟨fy, fx, h⟩⟩

/-- The specification is not empty: an exact zero of `fma` is not always `-0`. -/
example : as_if_fma_cr 0x3ff0000000000000#64 0x3ff0000000000000#64 0xbff0000000000000#64 ≠
    0x8000000000000000#64 := by decide +kernel

end AsIfReal.Math64.TotalPairs
