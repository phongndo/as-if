import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Exp2
import AsIf.Math64.Defined.ExpCore
import AsIf.Math64.Defined.PowerRound

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/exp2.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_exp2_cr_defined (fuel : Nat) (x : W64) : Bool :=
  cond (!((dlt (dneg 0x4090cc0000000000#64) x) && (dlt x 0x4090000000000000#64)))
      (true)
      (let k : W64 := (drint (dmul x 0x4060000000000000#64))
      (fitsI32 k) &&
      let n : W := (d2i32 k)
      let r : W64 := (dsub x (dmul k 0x3f80000000000000#64))
      let rh : W64 := (dmul r 0x3fe62e42fefa39ef#64)
      let rl : W64 := (dadd (dfma r 0x3fe62e42fefa39ef#64 (dneg rh)) (dmul r 0x3c7abc9e3b39803f#64))
      (asif_m64_exp_core_defined rh rl (n &&& 127#32)) &&
      let p : Sdd := (asif_m64_exp_core rh rl (n &&& 127#32))
      (asif_m64_power_round_defined fuel p (n.sshiftRight 7) x 0x200000000000000#64 1#32))

end AsIf.Math64
