import AsIf.Math64.C
import AsIf.Math64.Source.Round

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/dd_round.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_dd_code (p : Sdd) (k : W) (bits : W) : Sguess :=
  let s : Sdd := (asif_m64_fast_two_sum p.hi p.lo)
  let f : Sfix := (asif_m64_to_fix s.hi s.lo)
  let e : W128 := (f.v >>> bits.toNat)
  let c : W64 := (asif_m64_nearest (f.v - e) (f.e + k))
  let d : W64 := (asif_m64_nearest (f.v + e) (f.e + k))
  (Sguess.mk c (cond (c == d) 1#32 0#32))

def asif_m64_dd_near (p : Sdd) (bits : W) : Sguess :=
  let e : W64 := (dmul p.hi ((BitVec.setWidth 64 (1023#32 - bits)) <<< 52))
  let u : W64 := (dadd p.hi (dadd p.lo e))
  let d : W64 := (dadd p.hi (dsub p.lo e))
  cond (deq u d)
      ((Sguess.mk u 1#32))
    <|
  (asif_m64_dd_code p 0#32 bits)

end AsIf.Math64
