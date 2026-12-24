import AsIf.Math64.C
import AsIf.Math64.Source.LogCore

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/log_dd.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_log_dd (s : Sdd) : Sdd :=
  let u : W64 := s.hi
  let n : Sscaled := (Sscaled.mk ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64) ((u >>> 52) + 51#64))
  let y : Sdd := (asif_m64_ln n)
  (asif_m64_fast_two_sum y.hi (dadd y.lo (ddiv s.lo s.hi)))

end AsIf.Math64
