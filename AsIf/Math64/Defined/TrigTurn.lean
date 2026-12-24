import AsIf.Math64.DefinedC
import AsIf.Math64.Source.TrigTurn
import AsIf.Math64.Defined.TrigCore

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/trig_turn.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_half_turns_defined (y : W64) : Bool :=
  cond (dle 0x4340000000000000#64 y)
      (true)
      (let k : W64 := (drint y)
      (fitsI64 k))

def asif_m64_sinpi_near_defined (fuel : Nat) (cosine : W) (g : W64) (c : W64) : Bool :=
  let u : W64 := g
  cond ((BitVec.ule 0x3ff0000000000000#64 u) || (BitVec.ule 0x3ff0000000000000#64 c))
      (true)
      (let e : W := (BitVec.setWidth 32 (u >>> 52))
      let f : W64 := (u &&& 0xfffffffffffff#64)
      let m : W64 := (cond (e == 0#32) f (f ||| 0x10000000000000#64))
      (asif_m64_mid_defined c) &&
      let z : Spoint := (asif_m64_mid c)
      (!(BitVec.ssubOverflow (-10#32) z.e)) &&
      (asif_m64_sinpi_above_defined fuel cosine m (cond (e == 0#32) 0x432#32 (0x433#32 - e)) (z.m >>> 10) ((-10#32) - z.e)))

def asif_m64_sinpi_tiny_defined (g : W64) : Bool :=
  let t : W64 := (dmul g 0x7e70000000000000#64)
  let p : Sdd := (asif_m64_two_prod t 0x400921fb54442d18#64)
  (asif_m64_sine_hard_defined (Sdd.mk p.hi (dfma t 0x3ca1a62633145c07#64 p.lo)) (-1000#32))

def asif_m64_sinpi_guess_defined (cosine : W) (g : W64) : Bool :=
  let n : W64 := (drint (dmul g 0x4080000000000000#64))
  let r : W64 := (dfma n (dneg 0x3f60000000000000#64) g)
  (fitsI32 n) &&
  let i : W := (d2i32 n)
  let d : W64 := (cond (cosine != 0#32) (dneg r) r)
  let j : W := (cond (cosine != 0#32) (256#32 - i) i)
  let p : Sdd := (asif_m64_two_prod d 0x400921fb54442d18#64)
  (asif_m64_sine_core_defined p.hi (dfma d 0x3ca1a62633145c07#64 p.lo) j) &&
  (asif_m64_sine_round_defined (asif_m64_sine_core p.hi (dfma d 0x3ca1a62633145c07#64 p.lo) j))

end AsIf.Math64
