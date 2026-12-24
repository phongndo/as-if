import AsIf.Math64.C
import AsIf.Math64.Source.Dd
import AsIf.Math64.Source.DdRound
import AsIf.Math64.Source.HyperSide
import AsIf.Math64.Source.LogDd

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/arc_core.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_ln_twice (u : W64) : Sdd :=
  let y : Sdd := (asif_m64_ln (asif_m64_normalize u))
  let two : Sdd := (Sdd.mk 0x3fe62e42fefa3800#64 0x3d2ef35793c76730#64)
  (asif_m64_dd_norm (asif_m64_dd_add y two))

def asif_m64_arc_near (fuel : Nat) (kind : W) (u : W64) (c : W64) : Option (W64) :=
  let x : Sscaled := (asif_m64_normalize u)
  let y : Spoint := (asif_m64_mid c)
  match (asif_m64_hyper_above fuel kind y.m ((0#32 - y.e) &&& 0x7ff#32) (x.m <<< 11) ((BitVec.setWidth 32 x.e) - 0x471#32)) with
  | none => none
  | some above =>
    some (c + (BitVec.setWidth 64 (above ^^^ 1#32)))

end AsIf.Math64
