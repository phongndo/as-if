import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Log1p
import AsIf.Math64.Defined.Dd
import AsIf.Math64.Defined.DdRound
import AsIf.Math64.Defined.HyperSide
import AsIf.Math64.Defined.LogDd

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/log1p.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_log1p_ratio.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_log1p_dd_defined (x : W64) : Bool :=
  cond (dlt (dabs x) 0x3f80000000000000#64)
      (true)
      (cond (dle 0x71f0000000000000#64 x)
          ((asif_m64_normalize_defined x) &&
          (asif_m64_ln_defined (asif_m64_normalize x)))
          ((asif_m64_log_dd_defined (asif_m64_two_sum 0x3ff0000000000000#64 x))))

def asif_m64_log1p_guess_defined (x : W64) : Bool :=
  (asif_m64_log1p_dd_defined x) &&
  let p : Sdd := (asif_m64_log1p_dd x)
  let q : Sdd := (Sdd.mk (cond (dlt x 0x0000000000000000#64) (dneg p.hi) p.hi) (cond (dlt x 0x0000000000000000#64) (dneg p.lo) p.lo))
  (asif_m64_dd_near_defined q (cond (dlt q.hi 0x3fd0000000000000#64) 64#32 69#32))

def asif_m64_log1p_near_defined (fuel : Nat) (minus : W) (u : W64) (c : W64) : Bool :=
  (asif_m64_mid_defined c) &&
  let y : Spoint := (asif_m64_mid c)
  let m : W64 := (((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<< 11)
  (!(BitVec.ssubOverflow (BitVec.setWidth 32 (u >>> 52)) 0x43e#32)) &&
  (asif_m64_hyper_above_defined fuel (cond (minus == 0#32) 0#32 1#32) y.m (0#32 - y.e) m ((BitVec.setWidth 32 (u >>> 52)) - 0x43e#32))

def as_if_log1p_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ult u 0x3c90000000000000#64)
      (true)
      (cond ((BitVec.ule 0x7ff0000000000000#64 u) || (BitVec.ule 0xbff0000000000000#64 w))
          (true)
          ((asif_m64_log1p_guess_defined x) &&
          let r : Sguess := (asif_m64_log1p_guess x)
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_log1p_near_defined fuel (cond (sign == 0#64) 0#32 1#32) u r.c))))

end AsIf.Math64
