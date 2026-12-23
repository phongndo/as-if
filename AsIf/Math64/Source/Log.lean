import AsIf.Math64.C
import AsIf.Math64.Source.LogRound

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/log.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_log_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let u : W64 := x
  cond (BitVec.ule 0x7fefffffffffffff#64 (u - 1#64))
      (some (asif_m64_log_special u))
    <|
  cond (u == 0x3ff0000000000000#64)
      (some 0x0000000000000000#64)
    <|
  let n : Sscaled := (asif_m64_normalize u)
  let y : Sdd := (asif_m64_ln n)
  let d : W64 := (dmul (dabs y.hi) 0x3bf0000000000000#64)
  let d :=
    cond (dlt 0x3b80000000000000#64 d)
      (let d := 0x3b80000000000000#64
      d)
      (d)
  let r : W64 := (dadd y.hi (dsub y.lo d))
  cond (deq r (dadd y.hi (dadd y.lo d)))
      (some r)
    <|
  (asif_m64_log_exact fuel y.hi y.lo n 0#64 0#32)

end AsIf.Math64
