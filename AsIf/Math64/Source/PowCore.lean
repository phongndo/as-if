import AsIf.Math64.C
import AsIf.Math64.Source.Dd
import AsIf.Math64.Source.DdRound
import AsIf.Math64.Source.ExpCore
import AsIf.Math64.Source.LogCore

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/pow_core.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_pow_tail (r : W64) (p : W64) : W64 :=
  let a : W64 := (dfma r (dneg 0x3fc5555555555555#64) 0x3fc999999999999a#64)
  let b : W64 := (dfma r (dneg 0x3fc0000000000000#64) 0x3fc2492492492492#64)
  let c : W64 := (dfma r (dneg 0x3fb999999999999a#64) 0x3fbc71c71c71c71c#64)
  let d : W64 := (dfma (dmul p p) (dfma p 0x3fb745d1745d1746#64 c) (dfma p b a))
  (dfma r (dneg 0x3fd0000000000000#64) (dmul p d))

def asif_m64_pow_ln (n : Sscaled) : Sdd :=
  let a : Sln_parts := (asif_m64_ln_reduce n)
  let r : W64 := a.r
  let p : Sdd := (asif_m64_two_prod r r)
  let q : Sdd := (asif_m64_fast_two_sum 0x3fd5555555555555#64 (asif_m64_pow_tail r p.hi))
  let c : Sdd := (asif_m64_two_prod r p.hi)
  let c3 : Sdd := (Sdd.mk c.hi (dfma r p.lo c.lo))
  let d : Sdd := (asif_m64_dd_mul c3 (Sdd.mk q.hi (dadd q.lo 0x3c75555555555555#64)))
  let s : Sdd := (asif_m64_fast_two_sum a.w r)
  let t : Sdd := (asif_m64_fast_two_sum s.hi (dneg (dmul p.hi 0x3fe0000000000000#64)))
  let u : Sdd := (asif_m64_fast_two_sum t.hi d.hi)
  let low : W64 := (dadd (dadd s.lo t.lo) (dadd u.lo (dadd d.lo (dsub a.v (dmul p.lo 0x3fe0000000000000#64)))))
  (asif_m64_fast_two_sum u.hi low)

def asif_m64_pow_exp (t : Sdd) : Sguess :=
  let k : W64 := (drint (dmul t.hi 0x40671547652b82fe#64))
  let n : W := (d2i32 k)
  let r : Sdd := (asif_m64_fast_two_sum (dsub t.hi (dmul k 0x3f762e42fefa0000#64)) (dfma k (dneg 0x3d0cf79abc9e3b3a#64) t.lo))
  let p : Sdd := (asif_m64_exp_core r.hi r.lo (n &&& 127#32))
  let e : W := (n.sshiftRight 7)
  cond (BitVec.slt e (-1021#32))
      ((asif_m64_dd_code p e 66#32))
    <|
  let g : Sguess := (asif_m64_dd_near p 66#32)
  let c : W64 := (g.c + ((BitVec.signExtend 64 e) <<< 52))
  cond (BitVec.ule 0x7ff0000000000000#64 c)
      ((Sguess.mk 0x7ff0000000000000#64 1#32))
    <|
  (Sguess.mk c g.sure)

end AsIf.Math64
