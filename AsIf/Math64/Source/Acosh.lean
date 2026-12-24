import AsIf.Math64.C
import AsIf.Math64.Source.ArcCore

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/acosh.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_acosh_core (x : W64) : Sdd :=
  let p : Sdd := (asif_m64_dd_mul_d (asif_m64_two_sum x 0x3ff0000000000000#64) (dsub x 0x3ff0000000000000#64))
  (asif_m64_log_dd (asif_m64_dd_add (Sdd.mk x 0x0000000000000000#64) (asif_m64_dd_sqrt p)))

def asif_m64_acosh_special (u : W64) : W64 :=
  cond (u == 0x3ff0000000000000#64)
      (0x0000000000000000#64)
    <|
  cond (u == 0x7ff0000000000000#64)
      (u)
    <|
  0x7ff8000000000000#64

def as_if_acosh_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let u : W64 := x
  cond (BitVec.ule 0x3fffffffffffffff#64 (u - 0x3ff0000000000001#64))
      (some (asif_m64_acosh_special u))
    <|
  let y : Sdd := (cond (BitVec.ult u 0x4270000000000000#64) (asif_m64_acosh_core x) (asif_m64_ln_twice u))
  let r : Sguess := (asif_m64_dd_near y (cond (BitVec.ult u 0x3ff2000000000000#64) 64#32 70#32))
  cond (r.sure != 0#32)
      (some r.c)
    <|
  match (asif_m64_arc_near fuel 3#32 u r.c) with
  | none => none
  | some c =>
    some c

end AsIf.Math64
