import AsIf.Math64.DefinedC
import AsIf.Math64.Source.LnSide
import AsIf.Math64.Defined.Limbs

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/ln_side.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_ln_abs.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_two_atanh_defined (r : List W64) (a : W64) (b : W64) (terms : Nat) (n : Nat) : Bool :=
  (Nat.ble 2 n) &&
  let f : Nat := (n - 2)
  let t : List W64 := (limbs n)
  let w : List W64 := (limbs n)
  let u : List W64 := (limbs n)
  (inSize (2 * f)) &&
  let p : List W64 := (limbs (2 * f))
  (Nat.blt f t.length) &&
  let t := setNth t f (2#64 * a)
  (asif_m64_div_limb_defined t n b) &&
  let (_, t) := (asif_m64_div_limb t n b)
  (Nat.blt f w.length) &&
  let w := setNth w f a
  (asif_m64_div_limb_defined w n b) &&
  let (_, w) := (asif_m64_div_limb w n b)
  (asif_m64_mul_limb_defined w n a) &&
  let (_, w) := (asif_m64_mul_limb w n a)
  (asif_m64_div_limb_defined w n b) &&
  let (_, w) := (asif_m64_div_limb w n b)
  loopD (fun k (u, r, p, t) =>
      let j : Nat := k
      let u := (asif_m64_copy u t n)
      let u := (divSize u n ((2 * j) + 1))
      let (_, r) := (asif_m64_add r u n)
      let p := (asif_m64_mul p t w f)
      let t := loop (fun k t =>
          let i : Nat := k
          let t := setNth t i (nth p (i + f))
          t
        ) f t
      (u, r, p, t)
    ) (fun k (u, r, p, t) =>
      let j : Nat := k
      (asif_m64_copy_defined u t n) &&
      let u := (asif_m64_copy u t n)
      (inSize (2 * j)) &&
      (inSize ((2 * j) + 1)) &&
      (asif_m64_div_limb_defined u n (BitVec.ofNat 64 ((2 * j) + 1))) &&
      let u := (divSize u n ((2 * j) + 1))
      (asif_m64_add_defined r u n) &&
      let (_, r) := (asif_m64_add r u n)
      (asif_m64_mul_defined p t w f) &&
      let p := (asif_m64_mul p t w f)
      loopD (fun k t =>
          let i : Nat := k
          let t := setNth t i (nth p (i + f))
          t
        ) (fun k t =>
          let i : Nat := k
          (Nat.blt i t.length) &&
          (inSize (i + f)) &&
          (Nat.blt (i + f) p.length)
        ) f t
    ) terms (u, r, p, t)

def asif_m64_ln_ratio_defined (r : List W64) (c : W64) (n : Nat) : Bool :=
  cond (n == 7)
      (loopD (fun k r =>
          let i : Nat := k
          let r := setNth r i (nth (get ASIF_M64_LN (c - 32#64)) i)
          r
        ) (fun k r =>
          let i : Nat := k
          (Nat.blt i r.length) &&
          (Nat.blt (c - 32#64).toNat 33) &&
          (Nat.blt i 5)
        ) 5 r)
      ((Nat.ble 2 n) &&
      (inSize (21 * (n - 2))) &&
      (asif_m64_two_atanh_defined r (c - 32#64) (c + 32#64) (21 * (n - 2)) n))

def asif_m64_ln_mantissa_defined (r : List W64) (m : W64) (n : Nat) : Bool :=
  let c : W64 := (m >>> 52)
  (asif_m64_ln_ratio_defined r c n) &&
  let r := (asif_m64_ln_ratio r c n)
  (Nat.ble 2 n) &&
  (inSize (16 * (n - 2))) &&
  (inSize (((16 * (n - 2)) / 3) + 1)) &&
  (asif_m64_two_atanh_defined r ((m <<< 5) - (c <<< 57)) ((m <<< 5) + (c <<< 57)) (((16 * (n - 2)) / 3) + 1) n)

def asif_m64_ln_term_defined (pos : List W64) (neg : List W64) (v : List W64) (c : W64) (d : W64) (s : W) (minus : W) (n : Nat) : Bool :=
  let u : List W64 := (limbs n)
  (asif_m64_copy_defined u v n) &&
  let u := (asif_m64_copy u v n)
  (asif_m64_mul_limb_defined u n c) &&
  let (_, u) := (asif_m64_mul_limb u n c)
  (asif_m64_mul_limb_defined u n d) &&
  let (_, u) := (asif_m64_mul_limb u n d)
  (asif_m64_shr_defined u n s) &&
  let u := (asif_m64_shr u n s)
  cond (minus != 0#32)
      ((asif_m64_add_defined neg u n))
      ((asif_m64_add_defined pos u n))

def asif_m64_ln_try_defined (minus : W) (y : W64) (s : W) (mb : W64) (eb : W) (mz : W64) (ez : W) (n : Nat) : Bool :=
  let pos : List W64 := (limbs n)
  let neg : List W64 := (limbs n)
  let two : List W64 := (limbs n)
  let b : List W64 := (limbs n)
  let z : List W64 := (limbs n)
  (asif_m64_ln_ratio_defined two 64#64 n) &&
  let two := (asif_m64_ln_ratio two 64#64 n)
  (asif_m64_ln_mantissa_defined z mz n) &&
  let z := (asif_m64_ln_mantissa z mz n)
  (asif_m64_ln_term_defined pos neg z 1#64 1#64 0#32 1#32 n) &&
  let (pos, neg) := (asif_m64_ln_term pos neg z 1#64 1#64 0#32 1#32 n)
  (asif_m64_ln_term_defined pos neg two (asif_m64_ln_abs ez) 1#64 0#32 (cond (BitVec.sle 0#32 ez) 1#32 0#32) n) &&
  let (pos, neg) := (asif_m64_ln_term pos neg two (asif_m64_ln_abs ez) 1#64 0#32 (cond (BitVec.sle 0#32 ez) 1#32 0#32) n)
  (cond (mb == 0#64)
      ((Nat.ble 2 n) &&
      (Nat.blt (n - 2) b.length) &&
      let b := setNth b (n - 2) 1#64
      (asif_m64_ln_term_defined pos neg b 1#64 y s minus n))
      ((asif_m64_ln_mantissa_defined b mb n) &&
      let b := (asif_m64_ln_mantissa b mb n)
      (asif_m64_ln_term_defined pos neg b 1#64 y s minus n) &&
      let (pos, neg) := (asif_m64_ln_term pos neg b 1#64 y s minus n)
      (asif_m64_ln_term_defined pos neg two (asif_m64_ln_abs eb) y s (cond (BitVec.slt eb 0#32) (cond (minus == 0#32) 1#32 0#32) minus) n))) &&
  let (b, pos, neg) :=
    cond (mb == 0#64)
      (let b := setNth b (n - 2) 1#64
      let (pos, neg) := (asif_m64_ln_term pos neg b 1#64 y s minus n)
      (b, pos, neg))
      (let b := (asif_m64_ln_mantissa b mb n)
      let (pos, neg) := (asif_m64_ln_term pos neg b 1#64 y s minus n)
      let (pos, neg) := (asif_m64_ln_term pos neg two (asif_m64_ln_abs eb) y s (cond (BitVec.slt eb 0#32) (cond (minus == 0#32) 1#32 0#32) minus) n)
      (b, pos, neg))
  (asif_m64_sub_defined pos neg n) &&
  let (r1, pos) := (asif_m64_sub pos neg n)
  let below : W64 := r1
  let same : W64 := (0#64 - below)
  let high : W64 := 0#64
  loopD (fun k high =>
      let i : Nat := ((n / 3) + k)
      let high := (high ||| ((nth pos i) ^^^ same))
      high
    ) (fun k high =>
      let i : Nat := ((n / 3) + k)
      (Nat.blt i pos.length)
    ) (n - (n / 3)) high

def asif_m64_ln_side_defined (fuel : Nat) (minus : W) (y : W64) (s : W) (mb : W64) (eb : W) (mz : W64) (ez : W) : Bool :=
  searchD (fun (n : Nat) =>
      let side : W64 := (asif_m64_ln_try minus y s mb eb mz ez n)
      cond (side != 0#64)
          (some (some (bit (side == 1#64))))
        <|
      some none
    ) (fun (n : Nat) =>
      (asif_m64_ln_try_defined minus y s mb eb mz ez n)
    ) (fun go (n : Nat) =>
      cond (stops n)
          (true)
          (let n := (2 * n)
          go n)
    ) fuel 7

end AsIf.Math64
