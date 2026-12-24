import AsIf.Math64.C
import AsIf.Math64.Source.ArcCore

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/asinh.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_asinh_core (x : W64) : Sdd :=
  let p : Sdd := (asif_m64_dd_add (Sdd.mk 0x3ff0000000000000#64 0x0000000000000000#64) (asif_m64_two_prod x x))
  (asif_m64_log_dd (asif_m64_dd_add (Sdd.mk x 0x0000000000000000#64) (asif_m64_dd_sqrt p)))

def as_if_asinh_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (some (dadd x x))
    <|
  cond (BitVec.ult u 0x3e50000000000000#64)
      (some x)
    <|
  let y : Sdd := (cond (BitVec.ult u 0x4270000000000000#64) (asif_m64_asinh_core u) (asif_m64_ln_twice u))
  let r : Sguess := (asif_m64_dd_near y (cond (BitVec.ult u 0x3fe0000000000000#64) 64#32 70#32))
  cond (r.sure != 0#32)
      (some ((w ^^^ u) ||| r.c))
    <|
  match (asif_m64_arc_near fuel 2#32 u r.c) with
  | none => none
  | some c =>
    some ((w ^^^ u) ||| c)

end AsIf.Math64
