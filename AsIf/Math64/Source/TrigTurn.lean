import AsIf.Math64.C
import AsIf.Math64.Source.TrigCore

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/trig_turn.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

structure Sturn where
  f : W64
  odd : W64
  deriving DecidableEq, Repr, Inhabited

def asif_m64_half_turns (y : W64) : Sturn :=
  cond (dle 0x4340000000000000#64 y)
      ((Sturn.mk 0x0000000000000000#64 0#64))
    <|
  let k : W64 := (drint y)
  (Sturn.mk (dsub y k) ((d2i64 k) &&& 1#64))

def asif_m64_sinpi_near (fuel : Nat) (cosine : W) (g : W64) (c : W64) : Option (W64) :=
  let u : W64 := g
  cond ((BitVec.ule 0x3ff0000000000000#64 u) || (BitVec.ule 0x3ff0000000000000#64 c))
      (some c)
    <|
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  let f : W64 := (u &&& 0xfffffffffffff#64)
  let m : W64 := (cond (e == 0#32) f (f ||| 0x10000000000000#64))
  let z : Spoint := (asif_m64_mid c)
  match (asif_m64_sinpi_above fuel cosine m (cond (e == 0#32) 0x432#32 (0x433#32 - e)) (z.m >>> 10) ((-10#32) - z.e)) with
  | none => none
  | some side =>
    some (c + (BitVec.setWidth 64 side))

def asif_m64_sinpi_tiny (g : W64) : Sguess :=
  let t : W64 := (dmul g 0x7e70000000000000#64)
  let p : Sdd := (asif_m64_two_prod t 0x400921fb54442d18#64)
  (asif_m64_sine_hard (Sdd.mk p.hi (dfma t 0x3ca1a62633145c07#64 p.lo)) (-1000#32))

def asif_m64_sinpi_guess (cosine : W) (g : W64) : Sguess :=
  let n : W64 := (drint (dmul g 0x4080000000000000#64))
  let r : W64 := (dfma n (dneg 0x3f60000000000000#64) g)
  let i : W := (d2i32 n)
  let d : W64 := (cond (cosine != 0#32) (dneg r) r)
  let j : W := (cond (cosine != 0#32) (256#32 - i) i)
  let p : Sdd := (asif_m64_two_prod d 0x400921fb54442d18#64)
  (asif_m64_sine_round (asif_m64_sine_core p.hi (dfma d 0x3ca1a62633145c07#64 p.lo) j))

end AsIf.Math64
