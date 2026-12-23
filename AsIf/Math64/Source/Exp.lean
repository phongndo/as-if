import AsIf.Math64.C
import AsIf.Math64.Source.ExpCore
import AsIf.Math64.Source.PowerRound

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/exp.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_exp_cr (fuel : Nat) (x : W64) : Option (W64) :=
  cond (!((dlt (dneg 0x4087500000000000#64) x) && (dle x 0x40862e42fefa39ef#64)))
      (cond (dlt 0x0000000000000000#64 x)
          (some 0x7ff0000000000000#64)
        <|
      cond (dlt x 0x0000000000000000#64)
          (some 0x0000000000000000#64)
        <|
      some (dadd x x))
    <|
  let k : W64 := (drint (dmul x 0x40671547652b82fe#64))
  let n : W := (d2i32 k)
  let r : Sdd := (asif_m64_fast_two_sum (dsub x (dmul k 0x3f762e42fefa0000#64)) (dmul k (dneg 0x3d0cf79abc9e3b3a#64)))
  let p : Sdd := (asif_m64_exp_core r.hi r.lo (n &&& 127#32))
  (asif_m64_power_round fuel p (n.sshiftRight 7) x 0#64 0#32)

end AsIf.Math64
