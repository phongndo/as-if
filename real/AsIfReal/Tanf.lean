import AsIf.MathCore.TanfAll
import AsIfReal.TanfLast

/-!
**`as_if_tanf_cr` is correctly rounded.** For every finite binary32 input, a zero included, the result is the binary32 number nearest to
`tan x`, ties to even, `x` in radians.
-/

namespace AsIfReal
open Real AsIf AsIf.MathCore AsIf.EFT.Lane

/-- For a finite `x`, `as_if_tanf_cr x` is `tan x` rounded to nearest, ties to even, with the sign of `tan x`. A zero gives itself, with its
sign. -/
theorem tanf_correct {x : BitVec 32} (fx : finite x) : (real x = 0 ∧ as_if_tanf_cr x = x) ∨ Rounds (tan (real x)) (as_if_tanf_cr x) :=
  Tanf.of_binades AsIf.Tanf.binades fx

/-- The statement leaves no choice: every other word fails it, so it rejects the wrong versions in `AsIf.MathCore.TanfReject`. -/
theorem tanf_unique {x y : BitVec 32} (fx : finite x) (ne : real x ≠ 0) (h : Rounds (tan (real x)) y) : y = as_if_tanf_cr x := by
  have c := (tanf_correct fx).resolve_left fun z => ne z.1
  generalize tan (real x) = v at *
  rcases h with ⟨p, h⟩ | ⟨n, s, h⟩ <;> rcases c with ⟨p', c⟩ | ⟨n', s', c⟩
  · exact h.unique c
  · linarith
  · linarith
  · have e := congrArg BitVec.toNat (h.unique c)
    rw [mag_eq, mag_eq] at e
    have := y.isLt
    have := (as_if_tanf_cr x).isLt
    exact BitVec.eq_of_toNat_eq (by omega)

/-- The remaining inputs, both infinities and every NaN, give the default NaN. -/
theorem tanf_special {x : BitVec 32} (h : 0x7f800000 ≤ x.toNat % 2^31) : as_if_tanf_cr x = 0x7fc00000#32 := Tanf.of_special h

end AsIfReal
