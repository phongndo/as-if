import AsIf.Math64.DefinedC
import AsIf.Math64.Source.DdRound
import AsIf.Math64.Defined.Round

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/dd_round.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_dd_code_defined (p : Sdd) (k : W) (bits : W) : Bool :=
  let s : Sdd := (asif_m64_fast_two_sum p.hi p.lo)
  (asif_m64_to_fix_defined s.hi s.lo) &&
  let f : Sfix := (asif_m64_to_fix s.hi s.lo)
  (Nat.blt bits.toNat 128) &&
  let e : W128 := (f.v >>> bits.toNat)
  (!(BitVec.saddOverflow f.e k)) &&
  (asif_m64_nearest_defined (f.v - e) (f.e + k)) &&
  let c : W64 := (asif_m64_nearest (f.v - e) (f.e + k))
  (!(BitVec.saddOverflow f.e k)) &&
  (asif_m64_nearest_defined (f.v + e) (f.e + k))

def asif_m64_dd_near_defined (p : Sdd) (bits : W) : Bool :=
  let e : W64 := (dmul p.hi ((BitVec.setWidth 64 (1023#32 - bits)) <<< 52))
  let u : W64 := (dadd p.hi (dadd p.lo e))
  let d : W64 := (dadd p.hi (dsub p.lo e))
  cond (deq u d)
      (true)
      ((asif_m64_dd_code_defined p 0#32 bits))

end AsIf.Math64
