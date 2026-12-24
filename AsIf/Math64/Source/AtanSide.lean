import AsIf.Math64.C
import AsIf.Math64.Source.TrigSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/atan_side.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atanpi_side (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W) (n : Nat) : W :=
  let t : List W64 := (limbs n)
  let s : List W64 := (limbs n)
  let c : List W64 := (limbs n)
  let o : List W64 := (limbs n)
  let t := (asif_m64_pi t n)
  let (_, t) := (asif_m64_mul_limb t n ym)
  let t := (asif_m64_shr t n yk)
  let s := (asif_m64_sin_rest s t n)
  let c := (asif_m64_cos_rest c t n)
  let o := (asif_m64_dyadic o b kb n)
  let (_, c) := (asif_m64_mul_limb c n b)
  let c := (asif_m64_shr c n kb)
  let (_, t) := (asif_m64_mul_limb t n a)
  let t := (asif_m64_shr t n ka)
  let (_, s) := (asif_m64_mul_limb s n a)
  let s := (asif_m64_shr s n ka)
  let (_, o) := (asif_m64_add o s n)
  let (_, c) := (asif_m64_add c t n)
  let side : W := (asif_m64_order o c n)
  side

def asif_m64_atanpi_above (fuel : Nat) (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W) : Option (W) :=
  searchM (fun (n : Nat) =>
      let side : W := (asif_m64_atanpi_side b kb a ka ym yk n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      let n := (2 * n)
      n
    ) fuel ((udiv yk 64#32).toNat + 5)

end AsIf.Math64
