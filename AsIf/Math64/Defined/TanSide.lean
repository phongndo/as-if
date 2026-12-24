import AsIf.Math64.DefinedC
import AsIf.Math64.Source.TanSide
import AsIf.Math64.Defined.TrigSide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/tan_side.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_ratio_side_defined (flip : W) (t : List W64) (ym : W64) (k : W) (n : Nat) : Bool :=
  let a : List W64 := (limbs n)
  let b : List W64 := (limbs n)
  let c : List W64 := (limbs n)
  let d : List W64 := (limbs n)
  (cond (flip != 0#32)
      ((asif_m64_whole_defined a 1#64 n) &&
      let a := (asif_m64_whole a 1#64 n)
      (asif_m64_cos_rest_defined b t n) &&
      let b := (asif_m64_cos_rest b t n)
      (asif_m64_copy_defined c t n) &&
      let c := (asif_m64_copy c t n)
      (asif_m64_sin_rest_defined d t n))
      ((asif_m64_copy_defined a t n) &&
      let a := (asif_m64_copy a t n)
      (asif_m64_sin_rest_defined b t n) &&
      let b := (asif_m64_sin_rest b t n)
      (asif_m64_whole_defined c 1#64 n) &&
      let c := (asif_m64_whole c 1#64 n)
      (asif_m64_cos_rest_defined d t n))) &&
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
  (asif_m64_shr_defined a n 10#32) &&
  let a := (asif_m64_shr a n 10#32)
  (asif_m64_shr_defined b n 10#32) &&
  let b := (asif_m64_shr b n 10#32)
  (asif_m64_mul_limb_defined c n ym) &&
  let (_, c) := (asif_m64_mul_limb c n ym)
  (asif_m64_shr_defined c n k) &&
  let c := (asif_m64_shr c n k)
  (asif_m64_mul_limb_defined d n ym) &&
  let (_, d) := (asif_m64_mul_limb d n ym)
  (asif_m64_shr_defined d n k) &&
  let d := (asif_m64_shr d n k)
  (asif_m64_add_defined a d n) &&
  let (_, a) := (asif_m64_add a d n)
  (asif_m64_add_defined b c n) &&
  let (_, b) := (asif_m64_add b c n)
  (asif_m64_order_defined a b n)

def asif_m64_tan_side_defined (m : W64) (up : W) (down : W) (ym : W64) (k : W) (n : Nat) : Bool :=
  let t : List W64 := (limbs n)
  (asif_m64_quarter_defined t m up down n) &&
  let (r1, t) := (asif_m64_quarter t m up down n)
  let q : W := r1
  (asif_m64_ratio_side_defined (q &&& 1#32) t ym k n)

def asif_m64_tanpi_side_defined (m : W64) (s : W) (ym : W64) (k : W) (n : Nat) : Bool :=
  let t : List W64 := (limbs n)
  (asif_m64_pi_defined t n) &&
  let t := (asif_m64_pi t n)
  (asif_m64_mul_limb_defined t n m) &&
  let (_, t) := (asif_m64_mul_limb t n m)
  (asif_m64_shr_defined t n s) &&
  let t := (asif_m64_shr t n s)
  (asif_m64_ratio_side_defined 0#32 t ym k n)

def asif_m64_tan_above_defined (fuel : Nat) (m : W64) (up : W) (down : W) (ym : W64) (k : W) : Bool :=
  (inSize ((udiv k 64#32).toNat + 5)) &&
  searchD (fun (n : Nat) =>
      let side : W := (asif_m64_tan_side m up down ym k n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      (asif_m64_tan_side_defined m up down ym k n)
    ) (fun go (n : Nat) =>
      cond (stops n)
          (true)
          (let n := (2 * n)
          go n)
    ) fuel ((udiv k 64#32).toNat + 5)

def asif_m64_tanpi_above_defined (fuel : Nat) (m : W64) (s : W) (ym : W64) (k : W) : Bool :=
  (inSize ((udiv k 64#32).toNat + 5)) &&
  searchD (fun (n : Nat) =>
      let side : W := (asif_m64_tanpi_side m s ym k n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      (asif_m64_tanpi_side_defined m s ym k n)
    ) (fun go (n : Nat) =>
      cond (stops n)
          (true)
          (let n := (2 * n)
          go n)
    ) fuel ((udiv k 64#32).toNat + 5)

end AsIf.Math64
