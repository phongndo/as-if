import AsIf.Math64.C
import AsIf.Math64.Source.TanCore
import AsIf.Math64.Source.TrigTurn

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/tanpi.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_tanpi_near (fuel : Nat) (g : W64) (c : W64) : Option (W64) :=
  let u : W64 := g
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  let f : W64 := (u &&& 0xfffffffffffff#64)
  let m : W64 := (cond (e == 0#32) f (f ||| 0x10000000000000#64))
  let z : Spoint := (asif_m64_mid c)
  match (asif_m64_tanpi_above fuel m ((cond (e == 0#32) 0x432#32 (0x433#32 - e)) &&& 0x7ff#32) (z.m >>> 10) ((0#32 - z.e) &&& 0x7ff#32)) with
  | none => none
  | some side =>
    some (c + (BitVec.setWidth 64 side))

def asif_m64_tanpi_guess (g : W64) : Sguess :=
  let n : W64 := (drint (dmul g 0x4080000000000000#64))
  let d : W64 := (dfma n (dneg 0x3f60000000000000#64) g)
  let p : Sdd := (asif_m64_two_prod d 0x400921fb54442d18#64)
  (asif_m64_tan_guess p.hi (dfma d 0x3ca1a62633145c07#64 p.lo) (d2i32 n))

def as_if_tanpi_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (some (dsub x x))
    <|
  let t : Sturn := (asif_m64_half_turns u)
  cond (deq t.f 0x0000000000000000#64)
      (some ((w ^^^ (t.odd <<< 63)) &&& 0x8000000000000000#64))
    <|
  let sign : W64 := ((w ^^^ t.f) &&& 0x8000000000000000#64)
  let g : W64 := (dabs t.f)
  cond (deq g 0x3fe0000000000000#64)
      (some (sign ||| 0x7ff0000000000000#64))
    <|
  let r : Sguess := (cond (dlt g 0x3c30000000000000#64) (asif_m64_sinpi_tiny g) (asif_m64_tanpi_guess g))
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_tanpi_near fuel g r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
