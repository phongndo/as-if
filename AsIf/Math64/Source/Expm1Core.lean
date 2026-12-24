import AsIf.Math64.C
import AsIf.Math64.Source.Dd
import AsIf.Math64.Source.ExpCore

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/expm1_core.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

structure Sscaled_dd where
  p : Sdd
  k : W
  deriving DecidableEq, Repr, Inhabited

def asif_m64_exp_parts (x : W64) : Sscaled_dd :=
  let k : W64 := (drint (dmul x 0x40671547652b82fe#64))
  let n : W := (d2i32 k)
  let r : Sdd := (asif_m64_fast_two_sum (dsub x (dmul k 0x3f762e42fefa0000#64)) (dmul k (dneg 0x3d0cf79abc9e3b3a#64)))
  (Sscaled_dd.mk (asif_m64_exp_core r.hi r.lo (n &&& 127#32)) (n.sshiftRight 7))

def asif_m64_exp_dd (x : W64) : Sdd :=
  let y : Sscaled_dd := (asif_m64_exp_parts x)
  let t : W64 := ((BitVec.signExtend 64 (y.k + 1023#32)) <<< 52)
  (asif_m64_fast_two_sum (dmul y.p.hi t) (dmul y.p.lo t))

def asif_m64_expm1_ratio (x : W64) : Sdd :=
  let s : Sdd := (asif_m64_two_prod x x)
  let a : W64 := (dfma x 0x3f81111111111111#64 0x3fa5555555555555#64)
  let b : W64 := (dfma x 0x3f2a01a01a01a01a#64 0x3f56c16c16c16c17#64)
  let c : W64 := (dfma x 0x3ec71de3a556c734#64 0x3efa01a01a01a01a#64)
  let d : W64 := (dfma x 0x3e5ae64567f544e4#64 0x3e927e4fb7789f5c#64)
  let q : W64 := (dfma (dmul s.hi s.hi) (dfma s.hi d c) (dfma s.hi b a))
  let p : Sdd := (asif_m64_two_prod s.hi 0x3fc5555555555555#64)
  let l : W64 := (dfma s.hi 0x3c65555555555555#64 (dfma s.lo 0x3fc5555555555555#64 p.lo))
  let u : Sdd := (asif_m64_fast_two_sum 0x3ff0000000000000#64 (dmul x 0x3fe0000000000000#64))
  let v : Sdd := (asif_m64_fast_two_sum u.hi p.hi)
  (Sdd.mk v.hi (dfma (dmul x s.hi) q (dadd v.lo (dadd u.lo l))))

def asif_m64_expm1_core (x : W64) : Sdd :=
  cond (dlt (dabs x) 0x3fb0000000000000#64)
      ((asif_m64_dd_norm (asif_m64_dd_mul_d (asif_m64_expm1_ratio x) x)))
    <|
  let y : Sscaled_dd := (asif_m64_exp_parts x)
  let t : W64 := ((BitVec.signExtend 64 (y.k + 1023#32)) <<< 52)
  let s : Sdd := (asif_m64_two_sum (dmul y.p.hi t) (dneg 0x3ff0000000000000#64))
  (asif_m64_fast_two_sum s.hi (dfma y.p.lo t s.lo))

end AsIf.Math64
