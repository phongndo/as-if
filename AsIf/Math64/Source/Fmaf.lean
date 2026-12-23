import AsIf.Math64.C
import AsIf.Math64.Source.Base

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/fmaf.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_fmaf_cr (x : W) (y : W) (z : W) : W :=
  let p : W64 := (dmul (f2d x) (f2d y))
  let s : Sdd := (asif_m64_two_sum p (f2d z))
  let u : W64 := s.hi
  let u :=
    cond ((dlt 0x0000000000000000#64 (dabs s.lo)) && ((u &&& 1#64) == 0#64))
      (let u :=
        cond ((dlt 0x0000000000000000#64 s.hi) == (dlt 0x0000000000000000#64 s.lo))
          (let u := (u + 1#64)
          u)
          (let u := (u - 1#64)
          u)
      u)
      (u)
  (d2f u)

end AsIf.Math64
