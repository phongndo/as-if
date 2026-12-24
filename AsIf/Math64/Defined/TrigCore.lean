import AsIf.Math64.DefinedC
import AsIf.Math64.Source.TrigCore
import AsIf.Math64.Defined.Round
import AsIf.Math64.Defined.TrigSide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/trig_core.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_sine_core_defined (x : W64) (y : W64) (j : W) : Bool :=
  let i : W := (cond (BitVec.ult 256#32 j) 256#32 j)
  (Nat.blt i.toNat 257) &&
  let sh : W64 := (get (get ASIF_M64_SINE i) 0#32)
  (Nat.blt i.toNat 257) &&
  let sl : W64 := (get (get ASIF_M64_SINE i) 1#32)
  (Nat.blt (256#32 - i).toNat 257) &&
  let ch : W64 := (get (get ASIF_M64_SINE (256#32 - i)) 0#32)
  (Nat.blt (256#32 - i).toNat 257)

def asif_m64_sine_hard_defined (p : Sdd) (k : W) : Bool :=
  let s : Sdd := (asif_m64_fast_two_sum p.hi p.lo)
  (asif_m64_to_fix_defined s.hi s.lo) &&
  let f : Sfix := (asif_m64_to_fix s.hi s.lo)
  let e : W128 := (f.v >>> 66)
  (!(BitVec.saddOverflow f.e k)) &&
  (asif_m64_nearest_defined (f.v - e) (f.e + k)) &&
  let c : W64 := (asif_m64_nearest (f.v - e) (f.e + k))
  (!(BitVec.saddOverflow f.e k)) &&
  (asif_m64_nearest_defined (f.v + e) (f.e + k))

def asif_m64_sine_round_defined (p : Sdd) : Bool :=
  let e : W64 := (dmul p.hi 0x3bd0000000000000#64)
  let u : W64 := (dadd p.hi (dadd p.lo e))
  let d : W64 := (dadd p.hi (dsub p.lo e))
  cond (deq u d)
      (true)
      ((asif_m64_sine_hard_defined p 0#32))

end AsIf.Math64
