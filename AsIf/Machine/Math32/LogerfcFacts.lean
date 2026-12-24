import AsIf.Machine.Math32.ErfFacts
import AsIf.Machine.Math32.Signs

/-!
The forms in which AArch64 computes the sign of a small result of `logerfcf`, and the error of the
product `-x * x`.
-/

namespace AsIf.Machine.LogerfcFacts

open AsIf.MathCore

theorem neg_flip (a b : W) : fneg (a ^^^ b) = b ^^^ fneg a := by
  show (a ^^^ b) ^^^ 0x80000000#32 = b ^^^ (a ^^^ 0x80000000#32)
  rw [BitVec.xor_comm a b, BitVec.xor_assoc]

@[machine_range] theorem square_error {x : W}
    (h : Span.Is x [(0, 0x40a00000), (0x80000000, 0xc0a00000)]) :
    Span.Is (fnmaf x x (fmul x x)) [(0, 0x35800000), (0x80000000, 0xb5800000)] := by
  rw [← Signs.fnmaf_signs]
  exact ErfFacts.square_error h

end AsIf.Machine.LogerfcFacts
