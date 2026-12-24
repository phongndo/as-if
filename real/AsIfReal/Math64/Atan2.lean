import AsIf.Math64.Wide
import AsIfReal.Math64.Atan2Paths
import AsIfReal.Math64.Atan2f
import AsIfReal.Math64.SineSign

/-!
**`atan2` is correctly rounded** for all pairs of binary64 words, over the C code
`kernels/math64/atan2.h`.

* `atan2_correct`: for finite `x` and `y` with `y ≠ 0` the result is the rounded angle
  `Complex.arg (x + y i)`, for every fuel from some number on. No smaller fuel gives another result.
* `atan2_nan`, `atan2_axis`, `atan2_vertical` and `atan2_diagonal`: the result for the other pairs,
  as in Annex F of the C standard. `atan2_pairs` shows that no pair is missing.
* The constants in these results are the rounded multiples of `π/4`: `rounded_pi_64` and the three
  theorems after it in `Atan2Ends.lean`. `atan2_zero_arg` is the angle for `y = 0`.
-/

namespace AsIfReal.Math64.Atan2Word
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real TrigSide
open SineSign (isNeg sign_word signed)
open Atan2 (angleOf_scale arg_angle arg_vertical bit_word polar)
open Atan2Paths (angle_spec)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! Signs. -/

/-- The word `r`, below `2^63`, with the sign of `y`. -/
def withSign (y r : W64) : W64 := r ||| (y &&& 0x8000000000000000#64)

theorem rounds_with_sign {v : ℝ} {r : W64} (y : W64) (v0 : 0 < v) (h : Nearest64 v r) :
    Rounds64 (cond (isNeg y) (-v) v) (withSign y r) := by
  unfold withSign
  rw [BitVec.or_comm, sign_word]
  exact signed v0 h _

theorem shift63 (x : W64) : BitVec.setWidth 32 (x >>> 63) = bit (isNeg x) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, isNeg]
  by_cases h : 2^63 ≤ x.toNat
  · rw [decide_eq_true h, show (bit true).toNat = 1 from rfl]; omega
  · rw [decide_eq_false h, show (bit false).toNat = 0 from rfl]; omega

theorem magnitude (x : W64) : |real64 x| = point .binary64 (x.toNat % 2^63) := (real64_code x).1

theorem magnitude_pos {x : W64} (h : 0 < x.toNat % 2^63) : 0 < |real64 x| := by
  rw [magnitude, ← point_zero (f := .binary64)]
  exact point_lt h

theorem magnitude_zero {x : W64} (h : x.toNat % 2^63 = 0) : |real64 x| = 0 := by
  rw [magnitude, h, point_zero]

/-! The C function in two parts. -/

theorem special64 (u : W64) : BitVec.ule 0x7fefffffffffffff#64 (u - 1#64) =
    decide (u.toNat = 0 ∨ 0x7ff0000000000000 ≤ u.toNat) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact special_iff u

/-- The part of the C function for finite magnitudes `b` and `a` that are not zero. -/
def body (fuel : ℕ) (b a : W64) (l : Bool) : Option W64 :=
  asif_m64_atan2_angle fuel (asif_m64_normalize b).m (asif_m64_normalize a).m
    (BitVec.setWidth 32 (asif_m64_normalize b).e - BitVec.setWidth 32 (asif_m64_normalize a).e)
    (bit l)

-- Lean must not evaluate the paths.
attribute [local irreducible] asif_m64_atan2_angle in
theorem function_eq (fuel : ℕ) (y x : W64) : as_if_atan2_cr fuel y x =
    cond (decide (y.toNat % 2^63 = 0 ∨ 0x7ff0000000000000 ≤ y.toNat % 2^63) ||
        decide (x.toNat % 2^63 = 0 ∨ 0x7ff0000000000000 ≤ x.toNat % 2^63))
      (cond (decide (0x7ff0000000000000 < y.toNat % 2^63) ||
          decide (0x7ff0000000000000 < x.toNat % 2^63))
        (some (dadd x y))
        (some (withSign y (asif_m64_atan2_limit (y &&& 0x7fffffffffffffff#64)
          (x &&& 0x7fffffffffffffff#64) (bit (isNeg x))))))
      ((body fuel (y &&& 0x7fffffffffffffff#64) (x &&& 0x7fffffffffffffff#64) (isNeg x)).map
        (withSign y)) := by
  rw [← mag_eq y, ← mag_eq x, ← special64, ← special64]
  unfold as_if_atan2_cr body withSign
  rw [← shift63]
  dsimp only [BitVec.ult]
  rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
  congr 1
  cases asif_m64_atan2_angle fuel (asif_m64_normalize (y &&& 0x7fffffffffffffff#64)).m
    (asif_m64_normalize (x &&& 0x7fffffffffffffff#64)).m
    (BitVec.setWidth 32 (asif_m64_normalize (y &&& 0x7fffffffffffffff#64)).e -
      BitVec.setWidth 32 (asif_m64_normalize (x &&& 0x7fffffffffffffff#64)).e)
    (BitVec.setWidth 32 (x >>> 63)) <;> rfl

/-! Finite magnitudes. -/

/-- A magnitude in terms of its integers. -/
theorem normalized {u : W64} (h0 : 0 < u.toNat) (h1 : u.toNat < 0x7ff0000000000000) :
    ∃ m e : ℕ, (asif_m64_normalize u).m.toNat = m ∧
      (BitVec.setWidth 32 (asif_m64_normalize u).e).toInt = e ∧ 2^52 ≤ m ∧ m < 2^53 ∧ e ≤ 2097 ∧
      point .binary64 u.toNat = (m:ℝ)*2^e/2^1126 := by
  obtain ⟨m0, m1, e1, hv⟩ := normalize_eq h0 h1
  refine ⟨_, _, rfl, ?_, m0, m1, e1, scaled_value hv⟩
  have w : (BitVec.setWidth 32 (asif_m64_normalize u).e).toNat =
      (asif_m64_normalize u).e.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), w]

/-- **The angle of two magnitudes is rounded correctly.** -/
theorem body_spec {b a : W64} (b0 : 0 < b.toNat) (b1 : b.toNat < 0x7ff0000000000000)
    (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7ff0000000000000) (l : Bool) :
    ∃ r, Nearest64 (angleOf l (point .binary64 b.toNat) (point .binary64 a.toNat)) r ∧
      (∀ fuel s, body fuel b a l = some s → s = r) ∧
      ∃ enough, ∀ fuel, enough ≤ fuel → body fuel b a l = some r := by
  obtain ⟨m, i, hm, hi, m0, m1, i1, vb⟩ := normalized b0 b1
  obtain ⟨d, j, hd, hj, d0, d1, j1, va⟩ := normalized a0 a1
  have k : (BitVec.setWidth 32 (asif_m64_normalize b).e -
      BitVec.setWidth 32 (asif_m64_normalize a).e).toInt = (i:ℤ) - j := by
    rw [BitVec.toInt_sub, hi, hj, Int.bmod_def]
    omega
  have h := angle_spec (m := (asif_m64_normalize b).m) (d := (asif_m64_normalize a).m)
    (k := BitVec.setWidth 32 (asif_m64_normalize b).e -
      BitVec.setWidth 32 (asif_m64_normalize a).e)
    (by omega) (by omega) (by omega) (by omega) (by omega) l
  rw [hm, hd, k] at h
  have same : angleOf l (point .binary64 b.toNat) (point .binary64 a.toNat) =
      angleOf l ((m:ℝ)*2^((i:ℤ) - j)) d := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2^1126 := ⟨_, rfl⟩
    have u0 : 0 < u := by rw [hu]; positivity
    rw [← angleOf_scale l (s := 2^j/u) (b := (m:ℝ)*2^((i:ℤ) - j)) (a := d) (by positivity),
      vb, va, ← hu, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    congr 1
    · field_simp
    · ring
  rw [same]
  exact h

/-! The theorems. -/

theorem limit_eq (b a : W64) (l : Bool) : asif_m64_atan2_limit b a (bit l) =
    if b.toNat = 0x7ff0000000000000 ∧ a.toNat = 0x7ff0000000000000 then
      cond l 0x4002d97c7f3321d2#64 0x3fe921fb54442d18#64
    else if b.toNat = 0 ∨ a.toNat = 0x7ff0000000000000 then cond l 0x400921fb54442d18#64 0#64
    else 0x3ff921fb54442d18#64 := by
  have e (w : W64) (n : ℕ) (h : n < 2^64) : (w == BitVec.ofNat 64 n) = decide (w.toNat = n) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h]
  unfold asif_m64_atan2_limit
  rw [bit_word, e _ _ (by norm_num), e _ _ (by norm_num), e _ _ (by norm_num), ← Bool.decide_and,
    ← Bool.decide_or]
  simp only [Bool.cond_decide]

theorem special_eq (fuel : ℕ) {y x : W64} (hy : y.toNat % 2^63 ≤ 0x7ff0000000000000)
    (hx : x.toNat % 2^63 ≤ 0x7ff0000000000000) (h : y.toNat % 2^63 = 0 ∨
      y.toNat % 2^63 = 0x7ff0000000000000 ∨ x.toNat % 2^63 = 0 ∨
      x.toNat % 2^63 = 0x7ff0000000000000) :
    as_if_atan2_cr fuel y x = some (withSign y
      (if y.toNat % 2^63 = 0x7ff0000000000000 ∧ x.toNat % 2^63 = 0x7ff0000000000000 then
        cond (isNeg x) 0x4002d97c7f3321d2#64 0x3fe921fb54442d18#64
      else if y.toNat % 2^63 = 0 ∨ x.toNat % 2^63 = 0x7ff0000000000000 then
        cond (isNeg x) 0x400921fb54442d18#64 0#64
      else 0x3ff921fb54442d18#64)) := by
  rw [function_eq, limit_eq, mag_eq, mag_eq, ← Bool.decide_or, ← Bool.decide_or,
    decide_eq_true (by omega), decide_eq_false (by omega), Bool.cond_true, Bool.cond_false]

/-- **A NaN** as one argument gives the quiet NaN of the model, `0x7ff8000000000000`. -/
theorem _root_.AsIfReal.Math64.atan2_nan (fuel : ℕ) {y x : W64} (h : isNaN y ∨ isNaN x) :
    as_if_atan2_cr fuel y x = some 0x7ff8000000000000#64 := by
  have t : 0x7ff0000000000000 < y.toNat % 2^63 ∨ 0x7ff0000000000000 < x.toNat % 2^63 := h
  rw [function_eq, ← Bool.decide_or, ← Bool.decide_or, decide_eq_true (by omega),
    decide_eq_true (by omega), Bool.cond_true, Bool.cond_true,
    show dadd x y = _ from (nan_result h.symm 0#64).1]

/-- **`y` is a zero, or `x` is infinite and `y` is finite.** The result is a zero for a positive `x`
or `+0`, and the rounded `π` otherwise, with the sign of `y`. -/
theorem _root_.AsIfReal.Math64.atan2_axis (fuel : ℕ) {y x : W64}
    (h : y.toNat % 2^63 = 0 ∧ x.toNat % 2^63 ≤ 0x7ff0000000000000 ∨
      y.toNat % 2^63 < 0x7ff0000000000000 ∧ x.toNat % 2^63 = 0x7ff0000000000000) :
    as_if_atan2_cr fuel y x =
      some (withSign y (cond (isNeg x) 0x400921fb54442d18#64 0#64)) := by
  rw [special_eq fuel (by omega) (by omega) (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

/-- **`x` is a zero and `y` is not, or `y` is infinite and `x` is finite.** The result is the
rounded `π/2` with the sign of `y`. -/
theorem _root_.AsIfReal.Math64.atan2_vertical (fuel : ℕ) {y x : W64}
    (h : 0 < y.toNat % 2^63 ∧ y.toNat % 2^63 ≤ 0x7ff0000000000000 ∧ x.toNat % 2^63 = 0 ∨
      y.toNat % 2^63 = 0x7ff0000000000000 ∧ x.toNat % 2^63 < 0x7ff0000000000000) :
    as_if_atan2_cr fuel y x = some (withSign y 0x3ff921fb54442d18#64) := by
  rw [special_eq fuel (by omega) (by omega) (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- **Two infinities** give the rounded `π/4` for `x > 0` and `3π/4` for `x < 0`, with the sign of
`y`. -/
theorem _root_.AsIfReal.Math64.atan2_diagonal (fuel : ℕ) {y x : W64}
    (hy : y.toNat % 2^63 = 0x7ff0000000000000) (hx : x.toNat % 2^63 = 0x7ff0000000000000) :
    as_if_atan2_cr fuel y x =
      some (withSign y (cond (isNeg x) 0x4002d97c7f3321d2#64 0x3fe921fb54442d18#64)) := by
  rw [special_eq fuel (by omega) (by omega) (by omega), ite_eq_left ⟨hy, hx⟩]

/-- **`atan2` is correctly rounded** for all finite `x` and `y` with `y ≠ 0`, also when the result
is subnormal or underflows to zero. There is one word `r`, the rounded angle of the point `(x, y)`:
the function gives `r` for every fuel from some number on, and nothing else for less. -/
theorem _root_.AsIfReal.Math64.atan2_correct {y x : W64} (hy : finite y) (hx : finite x)
    (ne : real64 y ≠ 0) :
    ∃ r : W64, Rounds64 (Complex.arg ⟨real64 x, real64 y⟩) r ∧
      (∀ fuel s, as_if_atan2_cr fuel y x = some s → s = r) ∧
      ∃ enough, ∀ fuel, enough ≤ fuel → as_if_atan2_cr fuel y x = some r := by
  have hy : y.toNat % 2^63 < 0x7ff0000000000000 := hy
  have hx : x.toNat % 2^63 < 0x7ff0000000000000 := hx
  have y0 : 0 < y.toNat % 2^63 :=
    Nat.pos_of_ne_zero fun h => ne (abs_eq_zero.mp (magnitude_zero h))
  have yp := magnitude_pos y0
  rw [SineSign.real_sign y]
  rcases Nat.eq_zero_or_pos (x.toNat % 2^63) with x0 | x0
  · have e (fuel) := atan2_vertical fuel (y := y) (x := x) (.inl ⟨y0, hy.le, x0⟩)
    refine ⟨_, ?_, fun fuel s h => ?_, 0, fun fuel _ => e fuel⟩
    · rw [abs_eq_zero.mp (magnitude_zero x0), arg_vertical yp]
      exact rounds_with_sign y (by positivity) rounded_half_pi_64
    · rw [e] at h
      exact (Option.some.inj h).symm
  · have xp := magnitude_pos x0
    have e (fuel) : as_if_atan2_cr fuel y x = (body fuel (y &&& 0x7fffffffffffffff#64)
        (x &&& 0x7fffffffffffffff#64) (isNeg x)).map (withSign y) := by
      rw [function_eq, ← Bool.decide_or, decide_eq_false (by omega), Bool.cond_false]
    obtain ⟨r, n, only, enough, ends⟩ := body_spec (b := y &&& 0x7fffffffffffffff#64)
      (a := x &&& 0x7fffffffffffffff#64) (by rwa [mag_eq]) (by rwa [mag_eq]) (by rwa [mag_eq])
      (by rwa [mag_eq]) (isNeg x)
    rw [mag_eq, mag_eq, ← magnitude, ← magnitude] at n
    simp only [e]
    refine ⟨withSign y r, ?_, fun fuel s h => ?_, enough, fun fuel h => ?_⟩
    · rw [SineSign.real_sign x, arg_angle yp xp]
      exact rounds_with_sign y (angleOf_mem yp xp _).1 n
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [only fuel t ht]
    · rw [ends fuel h]
      rfl

/-- The angle for `y = 0` and `x ≠ 0`, whose rounding `atan2_axis` gives for `y = +0`. For `y = -0`
and `x < 0` the result is the rounded `-π`, the limit from below. -/
theorem _root_.AsIfReal.Math64.atan2_zero_arg {y x : W64} (h : y.toNat % 2^63 = 0)
    (x0 : 0 < x.toNat % 2^63) : Complex.arg ⟨real64 x, real64 y⟩ = cond (isNeg x) π 0 := by
  have xp := magnitude_pos x0
  have p := pi_pos
  rw [abs_eq_zero.mp (magnitude_zero h), SineSign.real_sign x]
  cases isNeg x
  · exact polar xp (by rw [Bool.cond_false]; linarith) p.le
      (by rw [Bool.cond_false, Bool.cond_false, cos_zero, mul_one])
      (by rw [Bool.cond_false, sin_zero, mul_zero])
  · exact polar xp (by rw [Bool.cond_true]; linarith) le_rfl
      (by rw [Bool.cond_true, Bool.cond_true, cos_pi, mul_neg, mul_one])
      (by rw [Bool.cond_true, sin_pi, mul_zero])

/-- **The five theorems cover every pair of words.** -/
theorem _root_.AsIfReal.Math64.atan2_pairs (y x : W64) :
    (isNaN y ∨ isNaN x) ∨
    (y.toNat % 2^63 = 0 ∧ x.toNat % 2^63 ≤ 0x7ff0000000000000 ∨
      y.toNat % 2^63 < 0x7ff0000000000000 ∧ x.toNat % 2^63 = 0x7ff0000000000000) ∨
    (0 < y.toNat % 2^63 ∧ y.toNat % 2^63 ≤ 0x7ff0000000000000 ∧ x.toNat % 2^63 = 0 ∨
      y.toNat % 2^63 = 0x7ff0000000000000 ∧ x.toNat % 2^63 < 0x7ff0000000000000) ∨
    (y.toNat % 2^63 = 0x7ff0000000000000 ∧ x.toNat % 2^63 = 0x7ff0000000000000) ∨
    (finite y ∧ finite x ∧ real64 y ≠ 0) := by
  have nan (w : W64) : isNaN w ↔ 0x7ff0000000000000 < w.toNat % 2^63 := Iff.rfl
  rw [nan, nan]
  by_cases h : 0 < y.toNat % 2^63 ∧ y.toNat % 2^63 < 0x7ff0000000000000 ∧
      x.toNat % 2^63 < 0x7ff0000000000000
  · exact .inr (.inr (.inr (.inr ⟨h.2.1, h.2.2, abs_pos.mp (magnitude_pos h.1)⟩)))
  · omega

end AsIfReal.Math64.Atan2Word
