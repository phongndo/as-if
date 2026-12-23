import AsIf.Math64.C
import AsIf.Math64.Source.Base

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/wide.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_mul_high (a : W128) (b : W64) : W128 :=
  let low : W128 := ((BitVec.setWidth 128 (BitVec.setWidth 64 a)) * (BitVec.setWidth 128 b))
  (((BitVec.setWidth 128 (BitVec.setWidth 64 (a >>> 64))) * (BitVec.setWidth 128 b)) + (low >>> 64))

structure Sscaled where
  m : W64
  e : W64
  deriving DecidableEq, Repr, Inhabited

def asif_m64_normalize (u : W64) : Sscaled :=
  let e : W64 := (u >>> 52)
  cond (e == 0#64)
      (let s : W64 := ((BitVec.signExtend 64 (clzll u)) - 11#64)
      (Sscaled.mk (u <<< s.toNat) (52#64 - s)))
    <|
  (Sscaled.mk ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64) (e + 51#64))

end AsIf.Math64
