import AsIf.Math64.C
import AsIf.Math64.Source.Base

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/hypotf.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_hypotf_cr (x : W) (y : W) : W :=
  let a : W64 := (dmul (f2d x) (f2d x))
  let b : W64 := (dmul (f2d y) (f2d y))
  let r : W64 := (dsqrt (dadd a b))
  let u : W64 := r
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (cond ((x &&& 0x7fffffff#32) == 0x7f800000#32)
          (0x7f800000#32)
        <|
      cond ((y &&& 0x7fffffff#32) == 0x7f800000#32)
          (0x7f800000#32)
        <|
      (fadd x y))
    <|
  let u :=
    cond ((u &&& 0xfffffff#64) == 0#64)
      (let high : W64 := (cond (dlt a b) b a)
      let low : W64 := (cond (dlt a b) a b)
      let d : W64 := (dsub (dmul r r) high)
      let u :=
        cond (dlt d low)
          (let u := (u + 1#64)
          u)
          (let u :=
            cond (dlt low d)
              (let u := (u - 1#64)
              u)
              (u)
          u)
      u)
      (u)
  (d2f u)

end AsIf.Math64
