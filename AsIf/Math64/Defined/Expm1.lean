import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Expm1
import AsIf.Math64.Defined.HyperNear

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/expm1.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_expm1_guess_defined (x : W64) : Bool :=
  cond (dle 0x4050000000000000#64 x)
      ((asif_m64_exp_far_defined x 0#32))
      ((asif_m64_expm1_core_defined x) &&
      let p : Sdd := (asif_m64_expm1_core x)
      (asif_m64_dd_near_defined (Sdd.mk (cond (dlt x 0x0000000000000000#64) (dneg p.hi) p.hi) (cond (dlt x 0x0000000000000000#64) (dneg p.lo) p.lo)) 65#32))

def as_if_expm1_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ult u 0x3c90000000000000#64)
      (true)
      (cond (!((dle (dneg 0x4043800000000000#64) x) && (dle x 0x40862e42fefa39ef#64)))
          (true)
          ((asif_m64_expm1_guess_defined x) &&
          let r : Sguess := (asif_m64_expm1_guess x)
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_hyper_near_defined fuel (cond (sign == 0#64) 0#32 1#32) u r.c))))

end AsIf.Math64
