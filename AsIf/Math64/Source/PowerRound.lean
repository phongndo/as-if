import AsIf.Math64.C
import AsIf.Math64.Source.LnSide
import AsIf.Math64.Source.Round

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/power_round.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_power_near (fuel : Nat) (c : W64) (y : W64) (mb : W64) (eb : W) : Option (W64) :=
  let z : Spoint := (asif_m64_mid c)
  let u : W64 := y
  let e : W := ((BitVec.setWidth 32 (u >>> 52)) &&& 0x7ff#32)
  let f : W64 := (u &&& 0xfffffffffffff#64)
  let m : W64 := (cond (e == 0#32) f (f ||| 0x10000000000000#64))
  match (asif_m64_ln_side fuel (BitVec.setWidth 32 (u >>> 63)) m (cond (e == 0#32) 0x432#32 (0x433#32 - e)) mb eb (z.m >>> 6) (z.e + 63#32)) with
  | none => none
  | some side =>
    some (c + (BitVec.setWidth 64 side))

def asif_m64_power_hard (fuel : Nat) (p : Sdd) (k : W) (y : W64) (mb : W64) (eb : W) : Option (W64) :=
  let s : Sdd := (asif_m64_fast_two_sum p.hi p.lo)
  let f : Sfix := (asif_m64_to_fix s.hi s.lo)
  let c : W64 := (asif_m64_nearest (f.v - 0x480000000000#128) (f.e + k))
  cond (c == (asif_m64_nearest (f.v + 0x480000000000#128) (f.e + k)))
      (some c)
    <|
  (asif_m64_power_near fuel c y mb eb)

def asif_m64_power_round (fuel : Nat) (p : Sdd) (k : W) (y : W64) (mb : W64) (eb : W) : Option (W64) :=
  let u : W64 := (dadd p.hi (dadd p.lo 0x3ba5000000000000#64))
  let d : W64 := (dadd p.hi (dsub p.lo 0x3ba5000000000000#64))
  cond (((deq u d) && (BitVec.sle (-1021#32) k)) && (BitVec.sle k 1022#32))
      (some (u + ((BitVec.signExtend 64 k) <<< 52)))
    <|
  (asif_m64_power_hard fuel p k y mb eb)

end AsIf.Math64
