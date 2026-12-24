import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Fmaf
import AsIf.Math64.Defined.Base

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/fmaf.h`. Do not edit.

No operation of these functions needs a condition: as_if_fmaf_cr.

A `double` outside the range of `float` rounds as in Annex F of C11.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_fmaf_cr_defined (x : W) (y : W) (z : W) : Bool :=
  true

end AsIf.Math64
