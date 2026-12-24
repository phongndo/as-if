import AsIf.Math64.DefinedC
import AsIf.Math64.Source.PowerRound
import AsIf.Math64.Defined.LnSide
import AsIf.Math64.Defined.Round

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/power_round.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_power_near_defined (fuel : Nat) (c : W64) (y : W64) (mb : W64) (eb : W) : Bool :=
  (asif_m64_mid_defined c) &&
  let z : Spoint := (asif_m64_mid c)
  let u : W64 := y
  let e : W := ((BitVec.setWidth 32 (u >>> 52)) &&& 0x7ff#32)
  let f : W64 := (u &&& 0xfffffffffffff#64)
  let m : W64 := (cond (e == 0#32) f (f ||| 0x10000000000000#64))
  (!(BitVec.saddOverflow z.e 63#32)) &&
  (asif_m64_ln_side_defined fuel (BitVec.setWidth 32 (u >>> 63)) m (cond (e == 0#32) 0x432#32 (0x433#32 - e)) mb eb (z.m >>> 6) (z.e + 63#32))

def asif_m64_power_hard_defined (fuel : Nat) (p : Sdd) (k : W) (y : W64) (mb : W64) (eb : W) : Bool :=
  let s : Sdd := (asif_m64_fast_two_sum p.hi p.lo)
  (asif_m64_to_fix_defined s.hi s.lo) &&
  let f : Sfix := (asif_m64_to_fix s.hi s.lo)
  (!(BitVec.saddOverflow f.e k)) &&
  (asif_m64_nearest_defined (f.v - 0x480000000000#128) (f.e + k)) &&
  let c : W64 := (asif_m64_nearest (f.v - 0x480000000000#128) (f.e + k))
  (!(BitVec.saddOverflow f.e k)) &&
  (asif_m64_nearest_defined (f.v + 0x480000000000#128) (f.e + k)) &&
  cond (c == (asif_m64_nearest (f.v + 0x480000000000#128) (f.e + k)))
      (true)
      ((asif_m64_power_near_defined fuel c y mb eb))

def asif_m64_power_round_defined (fuel : Nat) (p : Sdd) (k : W) (y : W64) (mb : W64) (eb : W) : Bool :=
  let u : W64 := (dadd p.hi (dadd p.lo 0x3ba5000000000000#64))
  let d : W64 := (dadd p.hi (dsub p.lo 0x3ba5000000000000#64))
  cond (((deq u d) && (BitVec.sle (-1021#32) k)) && (BitVec.sle k 1022#32))
      (true)
      ((asif_m64_power_hard_defined fuel p k y mb eb))

end AsIf.Math64
