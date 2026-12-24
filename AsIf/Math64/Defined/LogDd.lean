import AsIf.Math64.DefinedC
import AsIf.Math64.Source.LogDd
import AsIf.Math64.Defined.LogCore

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/log_dd.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_log_dd_defined (s : Sdd) : Bool :=
  let u : W64 := s.hi
  let n : Sscaled := (Sscaled.mk ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64) ((u >>> 52) + 51#64))
  (asif_m64_ln_defined n)

end AsIf.Math64
