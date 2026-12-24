import AsIf.Math64.DefinedC
import AsIf.Math64.Source.AtanSide
import AsIf.Math64.Defined.TrigSide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/atan_side.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atanpi_side_defined (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W) (n : Nat) : Bool :=
  let t : List W64 := (limbs n)
  let s : List W64 := (limbs n)
  let c : List W64 := (limbs n)
  let o : List W64 := (limbs n)
  (asif_m64_pi_defined t n) &&
  let t := (asif_m64_pi t n)
  (asif_m64_mul_limb_defined t n ym) &&
  let (_, t) := (asif_m64_mul_limb t n ym)
  (asif_m64_shr_defined t n yk) &&
  let t := (asif_m64_shr t n yk)
  (asif_m64_sin_rest_defined s t n) &&
  let s := (asif_m64_sin_rest s t n)
  (asif_m64_cos_rest_defined c t n) &&
  let c := (asif_m64_cos_rest c t n)
  (asif_m64_dyadic_defined o b kb n) &&
  let o := (asif_m64_dyadic o b kb n)
  (asif_m64_mul_limb_defined c n b) &&
  let (_, c) := (asif_m64_mul_limb c n b)
  (asif_m64_shr_defined c n kb) &&
  let c := (asif_m64_shr c n kb)
  (asif_m64_mul_limb_defined t n a) &&
  let (_, t) := (asif_m64_mul_limb t n a)
  (asif_m64_shr_defined t n ka) &&
  let t := (asif_m64_shr t n ka)
  (asif_m64_mul_limb_defined s n a) &&
  let (_, s) := (asif_m64_mul_limb s n a)
  (asif_m64_shr_defined s n ka) &&
  let s := (asif_m64_shr s n ka)
  (asif_m64_add_defined o s n) &&
  let (_, o) := (asif_m64_add o s n)
  (asif_m64_add_defined c t n) &&
  let (_, c) := (asif_m64_add c t n)
  (asif_m64_order_defined o c n)

def asif_m64_atanpi_above_defined (fuel : Nat) (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W) : Bool :=
  (inSize ((udiv yk 64#32).toNat + 5)) &&
  searchD (fun (n : Nat) =>
      let side : W := (asif_m64_atanpi_side b kb a ka ym yk n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      (asif_m64_atanpi_side_defined b kb a ka ym yk n)
    ) (fun go (n : Nat) =>
      cond (stops n)
          (true)
          (let n := (2 * n)
          go n)
    ) fuel ((udiv yk 64#32).toNat + 5)

end AsIf.Math64
