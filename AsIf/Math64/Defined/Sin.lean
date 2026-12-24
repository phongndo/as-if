import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Sin
import AsIf.Math64.Defined.TrigReduce

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/sin.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_sin_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (true)
      (cond (BitVec.ult u 0x3e50000000000000#64)
          (true)
          ((asif_m64_quarter_turns_defined 0#32 u) &&
          let t : Sangle := (asif_m64_quarter_turns 0#32 u)
          let sign : W64 := ((w ^^^ ((BitVec.setWidth 64 t.q) <<< 62)) &&& 0x8000000000000000#64)
          (asif_m64_sine_core_defined t.r.hi t.r.lo t.j) &&
          (asif_m64_sine_round_defined (asif_m64_sine_core t.r.hi t.r.lo t.j)) &&
          let r : Sguess := (asif_m64_sine_round (asif_m64_sine_core t.r.hi t.r.lo t.j))
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_trig_near_defined fuel 0#32 u r.c))))

end AsIf.Math64
