import AsIfReal.SinfLast
import AsIfReal.SinfSweep

/-!
`sinf` and `cosf` are correctly rounded for every input.
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane

/-- **`sinf` is correctly rounded.** Every finite binary32 input gives the binary32 number nearest to its exact sine, ties to even, with the
sign of the sine. A zero gives itself, with its sign. -/
theorem sinf_correct {x : W} (fx : finite x) : (real x = 0 ∧ as_if_sinf_cr x = x) ∨ Rounds (Real.sin (real x)) (as_if_sinf_cr x) :=
  Sinf.sinf_of Sinf.all_done fx

/-- **`cosf` is correctly rounded.** Every finite binary32 input gives the binary32 number nearest to its exact cosine, ties to even. -/
theorem cosf_correct {x : W} (fx : finite x) : Rounds (Real.cos (real x)) (as_if_cosf_cr x) := Sinf.cosf_of Sinf.all_done fx

/-- Both infinities and every NaN give the default NaN. -/
theorem sinf_special {x : W} (h : 0x7f800000 ≤ x.toNat % 2^31) : as_if_sinf_cr x = 0x7fc00000#32 :=
  (AsIf.Sinf.sin_of_nan h).trans (Sinf.sub_self_special h)

theorem cosf_special {x : W} (h : 0x7f800000 ≤ x.toNat % 2^31) : as_if_cosf_cr x = 0x7fc00000#32 :=
  (AsIf.Sinf.cos_of_nan h).trans (Sinf.sub_self_special h)

end AsIfReal
