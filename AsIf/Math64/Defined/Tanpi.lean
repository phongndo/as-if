import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Tanpi
import AsIf.Math64.Defined.TanCore
import AsIf.Math64.Defined.TrigTurn

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/tanpi.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_tanpi_near_defined (fuel : Nat) (g : W64) (c : W64) : Bool :=
  let u : W64 := g
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  let f : W64 := (u &&& 0xfffffffffffff#64)
  let m : W64 := (cond (e == 0#32) f (f ||| 0x10000000000000#64))
  (asif_m64_mid_defined c) &&
  let z : Spoint := (asif_m64_mid c)
  (!(BitVec.ssubOverflow 0#32 z.e)) &&
  (asif_m64_tanpi_above_defined fuel m ((cond (e == 0#32) 0x432#32 (0x433#32 - e)) &&& 0x7ff#32) (z.m >>> 10) ((0#32 - z.e) &&& 0x7ff#32))

def asif_m64_tanpi_guess_defined (g : W64) : Bool :=
  let n : W64 := (drint (dmul g 0x4080000000000000#64))
  let d : W64 := (dfma n (dneg 0x3f60000000000000#64) g)
  let p : Sdd := (asif_m64_two_prod d 0x400921fb54442d18#64)
  (fitsI32 n) &&
  (asif_m64_tan_guess_defined p.hi (dfma d 0x3ca1a62633145c07#64 p.lo) (d2i32 n))

def as_if_tanpi_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (true)
      ((asif_m64_half_turns_defined u) &&
      let t : Sturn := (asif_m64_half_turns u)
      cond (deq t.f 0x0000000000000000#64)
          (true)
          (let sign : W64 := ((w ^^^ t.f) &&& 0x8000000000000000#64)
          let g : W64 := (dabs t.f)
          cond (deq g 0x3fe0000000000000#64)
              (true)
              ((cond (dlt g 0x3c30000000000000#64) ((asif_m64_sinpi_tiny_defined g)) ((asif_m64_tanpi_guess_defined g))) &&
              let r : Sguess := (cond (dlt g 0x3c30000000000000#64) (asif_m64_sinpi_tiny g) (asif_m64_tanpi_guess g))
              cond (r.sure != 0#32)
                  (true)
                  ((asif_m64_tanpi_near_defined fuel g r.c)))))

end AsIf.Math64
