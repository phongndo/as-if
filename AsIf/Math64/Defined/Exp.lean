import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Exp
import AsIf.Math64.Defined.ExpCore
import AsIf.Math64.Defined.PowerRound

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/exp.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_exp_cr_defined (fuel : Nat) (x : W64) : Bool :=
  cond (!((dlt (dneg 0x4087500000000000#64) x) && (dle x 0x40862e42fefa39ef#64)))
      (true)
      (let k : W64 := (drint (dmul x 0x40671547652b82fe#64))
      (fitsI32 k) &&
      let n : W := (d2i32 k)
      let r : Sdd := (asif_m64_fast_two_sum (dsub x (dmul k 0x3f762e42fefa0000#64)) (dmul k (dneg 0x3d0cf79abc9e3b3a#64)))
      (asif_m64_exp_core_defined r.hi r.lo (n &&& 127#32)) &&
      let p : Sdd := (asif_m64_exp_core r.hi r.lo (n &&& 127#32))
      (asif_m64_power_round_defined fuel p (n.sshiftRight 7) x 0#64 0#32))

end AsIf.Math64
