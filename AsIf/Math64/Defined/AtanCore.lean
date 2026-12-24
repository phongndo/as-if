import AsIf.Math64.DefinedC
import AsIf.Math64.Source.AtanCore
import AsIf.Math64.Defined.Dd
import AsIf.Math64.Defined.DdRound
import AsIf.Math64.Defined.Wide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/atan_core.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_atan_leg, asif_m64_atan_half_turns.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atan_unit_defined (q : Sdd) : Bool :=
  let h : W64 := (dfma q.hi 0x4060000000000000#64 0x4338000000000000#64)
  let j : W := ((BitVec.setWidth 32 h) &&& 255#32)
  let i : W := (cond (BitVec.ult j 128#32) j 128#32)
  let c : W64 := (dmul (dsub h 0x4338000000000000#64) 0x3f80000000000000#64)
  let n : W64 := (dsub q.hi c)
  let p : Sdd := (asif_m64_two_prod c n)
  let s : Sdd := (asif_m64_fast_two_sum (dfma c c 0x3ff0000000000000#64) p.hi)
  let d : Sdd := (Sdd.mk s.hi (dadd s.lo (dfma c q.lo p.lo)))
  let t : Sdd := (asif_m64_dd_div (Sdd.mk n q.lo) d)
  let z : W64 := (dmul t.hi t.hi)
  let e : W64 := (dfma z (dfma z 0x3fbc71c71c71c71c#64 (dneg 0x3fc2492492492492#64)) 0x3fc999999999999a#64)
  let w : W64 := (dmul z (dfma t.hi (dfma z e (dneg 0x3fd5555555555555#64)) (dneg t.lo)))
  (Nat.blt i.toNat 129) &&
  let r : Sdd := (asif_m64_fast_two_sum (get (get ASIF_M64_ATAN i) 0#32) t.hi)
  (Nat.blt i.toNat 129)

def asif_m64_atan_turn_defined (a : Sdd) (steep : W) (left : W) : Bool :=
  let k : W := (((2#32 * steep) + left) &&& 3#32)
  let hi : W64 := (cond (steep == left) a.hi (dneg a.hi))
  let lo : W64 := (cond (steep == left) a.lo (dneg a.lo))
  (Nat.blt k.toNat 4) &&
  let s : Sdd := (asif_m64_fast_two_sum (get (get ASIF_M64_ATAN_TURN k) 0#32) hi)
  (Nat.blt k.toNat 4)

def asif_m64_atan_core_defined (y : Sdd) (x : Sdd) (left : W) : Bool :=
  let steep : W := (bit (dlt x.hi y.hi))
  let q : Sdd := (cond (steep != 0#32) (asif_m64_dd_div x y) (asif_m64_dd_div y x))
  (asif_m64_atan_unit_defined q) &&
  (asif_m64_atan_turn_defined (asif_m64_atan_unit q) steep left)

def asif_m64_atan_word_defined (v : W64) : Bool :=
  let steep : W := (bit (dlt 0x3ff0000000000000#64 v))
  let x : Sdd := (Sdd.mk v 0x0000000000000000#64)
  let q : Sdd := (cond (steep != 0#32) (asif_m64_dd_div (Sdd.mk 0x3ff0000000000000#64 0x0000000000000000#64) x) x)
  (asif_m64_atan_unit_defined q) &&
  (asif_m64_atan_turn_defined (asif_m64_atan_unit q) steep 0#32)

def asif_m64_atanpi_tiny_defined (u : W64) : Bool :=
  (asif_m64_normalize_defined u) &&
  let n : Sscaled := (asif_m64_normalize u)
  let p : Sdd := (asif_m64_dd_mul_d (Sdd.mk 0x3fd45f306dc9c883#64 (dneg 0x3c76b01ec5417056#64)) (i64d n.m))
  (!(BitVec.ssubOverflow (BitVec.setWidth 32 n.e) 0x466#32)) &&
  (asif_m64_dd_code_defined p ((BitVec.setWidth 32 n.e) - 0x466#32) 67#32)

end AsIf.Math64
