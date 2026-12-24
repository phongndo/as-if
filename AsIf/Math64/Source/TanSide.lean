import AsIf.Math64.C
import AsIf.Math64.Source.TrigSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/tan_side.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_ratio_side (flip : W) (t : List W64) (ym : W64) (k : W) (n : Nat) : W :=
  let a : List W64 := (limbs n)
  let b : List W64 := (limbs n)
  let c : List W64 := (limbs n)
  let d : List W64 := (limbs n)
  let (a, b, c, d) :=
    cond (flip != 0#32)
      (let a := (asif_m64_whole a 1#64 n)
      let b := (asif_m64_cos_rest b t n)
      let c := (asif_m64_copy c t n)
      let d := (asif_m64_sin_rest d t n)
      (a, b, c, d))
      (let a := (asif_m64_copy a t n)
      let b := (asif_m64_sin_rest b t n)
      let c := (asif_m64_whole c 1#64 n)
      let d := (asif_m64_cos_rest d t n)
      (a, b, c, d))
  let a := (asif_m64_shr a n 10#32)
  let b := (asif_m64_shr b n 10#32)
  let (_, c) := (asif_m64_mul_limb c n ym)
  let c := (asif_m64_shr c n k)
  let (_, d) := (asif_m64_mul_limb d n ym)
  let d := (asif_m64_shr d n k)
  let (_, a) := (asif_m64_add a d n)
  let (_, b) := (asif_m64_add b c n)
  let side : W := (asif_m64_order a b n)
  side

def asif_m64_tan_side (m : W64) (up : W) (down : W) (ym : W64) (k : W) (n : Nat) : W :=
  let t : List W64 := (limbs n)
  let (r1, t) := (asif_m64_quarter t m up down n)
  let q : W := r1
  let side : W := (asif_m64_ratio_side (q &&& 1#32) t ym k n)
  side

def asif_m64_tanpi_side (m : W64) (s : W) (ym : W64) (k : W) (n : Nat) : W :=
  let t : List W64 := (limbs n)
  let t := (asif_m64_pi t n)
  let (_, t) := (asif_m64_mul_limb t n m)
  let t := (asif_m64_shr t n s)
  let side : W := (asif_m64_ratio_side 0#32 t ym k n)
  side

def asif_m64_tan_above (fuel : Nat) (m : W64) (up : W) (down : W) (ym : W64) (k : W) : Option (W) :=
  searchM (fun (n : Nat) =>
      let side : W := (asif_m64_tan_side m up down ym k n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      let n := (2 * n)
      n
    ) fuel ((udiv k 64#32).toNat + 5)

def asif_m64_tanpi_above (fuel : Nat) (m : W64) (s : W) (ym : W64) (k : W) : Option (W) :=
  searchM (fun (n : Nat) =>
      let side : W := (asif_m64_tanpi_side m s ym k n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      let n := (2 * n)
      n
    ) fuel ((udiv k 64#32).toNat + 5)

end AsIf.Math64
