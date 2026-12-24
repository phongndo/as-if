import AsIf.Math64.C
import AsIf.Math64.Source.Base

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/dd.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_dd_norm (x : Sdd) : Sdd :=
  (asif_m64_fast_two_sum x.hi x.lo)

def asif_m64_dd_add (x : Sdd) (y : Sdd) : Sdd :=
  let s : Sdd := (asif_m64_two_sum x.hi y.hi)
  (Sdd.mk s.hi (dadd s.lo (dadd x.lo y.lo)))

def asif_m64_dd_mul_d (x : Sdd) (a : W64) : Sdd :=
  let p : Sdd := (asif_m64_two_prod x.hi a)
  (Sdd.mk p.hi (dfma x.lo a p.lo))

def asif_m64_dd_mul (x : Sdd) (y : Sdd) : Sdd :=
  let p : Sdd := (asif_m64_two_prod x.hi y.hi)
  (Sdd.mk p.hi (dfma x.hi y.lo (dfma x.lo y.hi p.lo)))

def asif_m64_dd_div (x : Sdd) (y : Sdd) : Sdd :=
  let q : W64 := (ddiv x.hi y.hi)
  let r : W64 := (dfma (dneg q) y.hi x.hi)
  (Sdd.mk q (ddiv (dfma (dneg q) y.lo (dadd r x.lo)) y.hi))

def asif_m64_dd_sqrt (x : Sdd) : Sdd :=
  let r : W64 := (dsqrt x.hi)
  let e : W64 := (dfma (dneg r) r x.hi)
  (Sdd.mk r (ddiv (dmul (dadd e x.lo) 0x3fe0000000000000#64) r))

end AsIf.Math64
