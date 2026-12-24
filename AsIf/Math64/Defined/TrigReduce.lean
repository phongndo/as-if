import AsIf.Math64.DefinedC
import AsIf.Math64.Source.TrigReduce
import AsIf.Math64.Defined.TrigCore

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/trig_reduce.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_turn_bits_defined (i : W) (s : W) : Bool :=
  (Nat.blt i.toNat 21) &&
  (Nat.blt s.toNat 64) &&
  (Nat.blt (i + 1#32).toNat 21) &&
  (Nat.blt (63#32 - s).toNat 64)

def asif_m64_quarter_turns_defined (cosine : W) (u : W64) : Bool :=
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let p : W := ((BitVec.setWidth 32 (u >>> 52)) - 949#32)
  let i : W := (udiv p 64#32)
  let s : W := (urem p 64#32)
  (asif_m64_turn_bits_defined (i + 2#32) s) &&
  let b : W128 := ((BitVec.setWidth 128 m) * (BitVec.setWidth 128 (asif_m64_turn_bits (i + 2#32) s)))
  (asif_m64_turn_bits_defined (i + 1#32) s) &&
  let c : W128 := (((BitVec.setWidth 128 m) * (BitVec.setWidth 128 (asif_m64_turn_bits (i + 1#32) s))) + (BitVec.setWidth 128 (BitVec.setWidth 64 (b >>> 64))))
  (asif_m64_turn_bits_defined i s)

def asif_m64_trig_near_defined (fuel : Nat) (cosine : W) (u : W64) (c : W64) : Bool :=
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  (asif_m64_mid_defined c) &&
  let z : Spoint := (asif_m64_mid c)
  (!(BitVec.ssubOverflow (-10#32) z.e)) &&
  (asif_m64_trig_above_defined fuel cosine m (cond (BitVec.ult 1022#32 e) (e - 1022#32) 0#32) (cond (BitVec.ult 1022#32 e) 0#32 (1022#32 - e)) (z.m >>> 10) (((-10#32) - z.e) &&& 0x7ff#32))

end AsIf.Math64
