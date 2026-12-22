import AsIfReal.Expm1
import AsIf.MathCore.Elu

/-! **The C function `as_if_eluf_cr` rounds the exponential linear unit correctly for every
binary32 input**: `x` for positive `x`, and `e^x - 1` below. -/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- **`as_if_eluf_cr` is correctly rounded.** For every finite input other than a zero, subnormals
included, the result is the binary32 number nearest to the real function, ties to even, with the
sign of the exact value. A zero gives itself, with its sign. -/
theorem eluf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_eluf_cr x = x) ∨
      Rounds (if 0 < real x then real x else exp (real x) - 1) (as_if_eluf_cr x) := by
  have f := Exp.fields fx
  have lt := x.isLt
  have T : (0:ℝ) < 2^149 := by positivity
  have s := val_signed x
  by_cases neg : 2^31 ≤ x.toNat
  · rw [Elu.of_neg neg (by omega)]
    rw [ite_eq_left neg] at s
    have n : ¬ 0 < real x := by
      unfold real
      rw [s, not_lt]
      refine div_nonpos_of_nonpos_of_nonneg ?_ T.le
      push_cast; exact neg_nonpos.mpr (Nat.cast_nonneg _)
    rw [ite_eq_right n]
    exact expm1f_correct fx
  · rw [Elu.of_pos (by omega)]
    rw [ite_eq_right neg, Nat.mod_eq_of_lt (by omega)] at s
    have e : real x = (value F.n x.toNat : ℝ)/2^149 := by unfold real; rw [s, Int.cast_natCast]
    by_cases z : real x = 0
    · exact .inl ⟨z, rfl⟩
    have pos : 0 < real x := lt_of_le_of_ne (by rw [e]; positivity) (Ne.symm z)
    rw [ite_eq_left pos]
    exact .inr (.inl ⟨pos, nearest_exact (by omega) e⟩)

/-- The statement leaves no choice: every other word fails it, so it rejects the wrong versions in
`AsIf.MathCore.EluReject`. -/
theorem eluf_unique {x y : BitVec 32} (fx : finite x) (ne : real x ≠ 0)
    (h : Rounds (if 0 < real x then real x else exp (real x) - 1) y) : y = as_if_eluf_cr x := by
  have c := (eluf_correct fx).resolve_left fun z => ne z.1
  generalize (if 0 < real x then real x else exp (real x) - 1) = v at *
  rcases h with ⟨p, h⟩ | ⟨n, s, h⟩ <;> rcases c with ⟨p', c⟩ | ⟨n', s', c⟩
  · exact h.unique c
  · linarith
  · linarith
  · have e := congrArg BitVec.toNat (h.unique c)
    rw [mag_eq, mag_eq] at e
    have := y.isLt
    have := (as_if_eluf_cr x).isLt
    exact BitVec.eq_of_toNat_eq (by omega)

/-- The remaining inputs: `eluf(+inf) = +inf`, `eluf(-inf) = -1`, and a NaN gives a NaN. -/
theorem eluf_special : as_if_eluf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_eluf_cr 0xff800000#32 = 0xbf800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_eluf_cr x).toNat % 2^31 := by
  refine ⟨Elu.of_pos (by decide), ?_, fun x h => ?_⟩
  · rw [Elu.of_neg (by decide) (by decide)]; exact expm1f_special.2.1
  · rw [Elu.of_nan h, ← Expm1.of_nan h]; exact expm1f_special.2.2 x h

end AsIfReal
