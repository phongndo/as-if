import AsIf.MathCore.Exp2Core

/-! The arithmetic of the table branch of `exp2m1f`, with a tighter bound than `exp2f` needs. -/

namespace AsIf.Exp2m1
open Real32 Model Model.Model Program EFT.Lane

set_option Elab.async false

/-- Within `13/2^48` of `(T.hi + T.lo)*series r`; `12/2^48` fails. -/
theorem analysis' : check (2^90) Exp2.program Exp2.start (Exp2.close (2^90) (13*2^112)) = true := by decide +kernel

end AsIf.Exp2m1
