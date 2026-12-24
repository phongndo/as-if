import AsIf.Math64.DefinedC
import AsIf.Math64.Source.LogCore
import AsIf.Math64.Defined.Wide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/log_core.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_ln_tail.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_ln_reduce_defined (n : Sscaled) : Bool :=
  let f : W64 := (n.m - 0x10000000000000#64)
  let i : W64 := (f >>> 45)
  let half : W64 := ((f + 0xa000000000000#64) >>> 52)
  let m : W64 := (((1023#64 - half) <<< 52) + f)
  let k : W64 := (i64d ((n.e + half) - 0x432#64))
  (Nat.blt i.toNat 128) &&
  let r : W64 := (dfma (get (get ASIF_M64_LN_CELLS i) 0#32) m (dneg 0x3ff0000000000000#64))
  (Nat.blt i.toNat 128) &&
  let w : W64 := (dfma k 0x3fe62e42fefa3800#64 (get (get ASIF_M64_LN_CELLS i) 1#32))
  (Nat.blt i.toNat 128)

def asif_m64_ln_defined (n : Sscaled) : Bool :=
  (asif_m64_ln_reduce_defined n)

end AsIf.Math64
