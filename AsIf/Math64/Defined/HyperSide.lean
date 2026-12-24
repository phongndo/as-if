import AsIf.Math64.DefinedC
import AsIf.Math64.Source.HyperSide
import AsIf.Math64.Defined.TrigSide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/hyper_side.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_ln_two_sum_defined (p : List W64) (n : Nat) : Bool :=
  let t : List W64 := (limbs n)
  (asif_m64_whole_defined p 0#64 n) &&
  let p := (asif_m64_whole p 0#64 n)
  (inSize (21 * n)) &&
  loopD (fun k (t, p) =>
      let i : Nat := k
      let t := (asif_m64_whole t 1#64 n)
      let t := (divSize t n ((2 * (((21 * n) - 1) - i)) + 1))
      let (_, p) := (asif_m64_div_limb p n 9#64)
      let (_, p) := (asif_m64_add p t n)
      (t, p)
    ) (fun k (t, p) =>
      let i : Nat := k
      (asif_m64_whole_defined t 1#64 n) &&
      let t := (asif_m64_whole t 1#64 n)
      (inSize (21 * n)) &&
      (Nat.ble 1 (21 * n)) &&
      (Nat.ble i ((21 * n) - 1)) &&
      (inSize (2 * (((21 * n) - 1) - i))) &&
      (inSize ((2 * (((21 * n) - 1) - i)) + 1)) &&
      (asif_m64_div_limb_defined t n (BitVec.ofNat 64 ((2 * (((21 * n) - 1) - i)) + 1))) &&
      let t := (divSize t n ((2 * (((21 * n) - 1) - i)) + 1))
      (asif_m64_div_limb_defined p n 9#64) &&
      let (_, p) := (asif_m64_div_limb p n 9#64)
      (asif_m64_add_defined p t n)
    ) (21 * n) (t, p) &&
  let (t, p) := loop (fun k (t, p) =>
      let i : Nat := k
      let t := (asif_m64_whole t 1#64 n)
      let t := (divSize t n ((2 * (((21 * n) - 1) - i)) + 1))
      let (_, p) := (asif_m64_div_limb p n 9#64)
      let (_, p) := (asif_m64_add p t n)
      (t, p)
    ) (21 * n) (t, p)
  (asif_m64_mul_limb_defined p n 2#64) &&
  let (_, p) := (asif_m64_mul_limb p n 2#64)
  (asif_m64_div_limb_defined p n 3#64)

def asif_m64_ln_two_defined (p : List W64) (n : Nat) : Bool :=
  cond (Nat.ble n 8)
      ((Nat.ble n 8) &&
      (asif_m64_part_defined p ASIF_M64_LN2 (8 - n) n))
      ((asif_m64_ln_two_sum_defined p n))

def asif_m64_ln_split_defined (r : List W64) (n : Nat) : Bool :=
  let w : List W64 := (limbs n)
  (asif_m64_copy_defined w r n) &&
  let w := (asif_m64_copy w r n)
  (asif_m64_mul_limb_defined w n 0x1715#64) &&
  let (_, w) := (asif_m64_mul_limb w n 0x1715#64)
  (Nat.ble 1 n) &&
  (Nat.blt (n - 1) w.length) &&
  let q : W64 := (((nth w (n - 1)) >>> 12) &&& 0xfff#64)
  (asif_m64_ln_two_defined w n) &&
  let w := (asif_m64_ln_two w n)
  (asif_m64_mul_limb_defined w n q) &&
  let (_, w) := (asif_m64_mul_limb w n q)
  (asif_m64_sub_defined r w n)

def asif_m64_exp_limbs_defined (w : List W64) (r : List W64) (minus : W) (n : Nat) : Bool :=
  let x : List W64 := (limbs n)
  let t : List W64 := (limbs n)
  (inSize (2 * n)) &&
  let v : List W64 := (limbs (2 * n))
  (asif_m64_copy_defined x r n) &&
  let x := (asif_m64_copy x r n)
  (asif_m64_shr_defined x n 8#32) &&
  let x := (asif_m64_shr x n 8#32)
  (asif_m64_whole_defined w 1#64 n) &&
  let w := (asif_m64_whole w 1#64 n)
  (inSize (6 * n)) &&
  loopD (fun k (t, v, w) =>
      let i : Nat := k
      let (t, v) := (asif_m64_fixed_mul t v w x n)
      let t := (divSize t n ((6 * n) - i))
      let w := (asif_m64_whole w 1#64 n)
      let w :=
        cond (minus != 0#32)
          (let (_, w) := (asif_m64_sub w t n)
          w)
          (let (_, w) := (asif_m64_add w t n)
          w)
      (t, v, w)
    ) (fun k (t, v, w) =>
      let i : Nat := k
      (asif_m64_fixed_mul_defined t v w x n) &&
      let (t, v) := (asif_m64_fixed_mul t v w x n)
      (inSize (6 * n)) &&
      (Nat.ble i (6 * n)) &&
      (asif_m64_div_limb_defined t n (BitVec.ofNat 64 ((6 * n) - i))) &&
      let t := (divSize t n ((6 * n) - i))
      (asif_m64_whole_defined w 1#64 n) &&
      let w := (asif_m64_whole w 1#64 n)
      cond (minus != 0#32)
          ((asif_m64_sub_defined w t n))
          ((asif_m64_add_defined w t n))
    ) (6 * n) (t, v, w) &&
  let (t, v, w) := loop (fun k (t, v, w) =>
      let i : Nat := k
      let (t, v) := (asif_m64_fixed_mul t v w x n)
      let t := (divSize t n ((6 * n) - i))
      let w := (asif_m64_whole w 1#64 n)
      let w :=
        cond (minus != 0#32)
          (let (_, w) := (asif_m64_sub w t n)
          w)
          (let (_, w) := (asif_m64_add w t n)
          w)
      (t, v, w)
    ) (6 * n) (t, v, w)
  loopD (fun k (t, w, v) =>
      let i : Nat := k
      let t := (asif_m64_copy t w n)
      let (w, v) := (asif_m64_fixed_mul w v t t n)
      (t, w, v)
    ) (fun k (t, w, v) =>
      let i : Nat := k
      (asif_m64_copy_defined t w n) &&
      let t := (asif_m64_copy t w n)
      (asif_m64_fixed_mul_defined w v t t n)
    ) 8 (t, w, v)

def asif_m64_hyper_level_defined (z : List W64) (zm : W64) (ze : W) (k : W) (n : Nat) : Bool :=
  (!(BitVec.ssubOverflow k 2#32)) &&
  (asif_m64_dyadic_defined z zm (cond (BitVec.slt (k - 2#32) ze) 2#32 (k - ze)) n)

def asif_m64_hyper_side_defined (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) (n : Nat) : Bool :=
  let r : List W64 := (limbs n)
  let x : List W64 := (limbs n)
  let y : List W64 := (limbs n)
  let z : List W64 := (limbs n)
  let p : List W64 := (limbs n)
  (inSize (2 * n)) &&
  let v : List W64 := (limbs (2 * n))
  (asif_m64_dyadic_defined r m s n) &&
  let r := (asif_m64_dyadic r m s n)
  (cond (BitVec.ult 3#32 kind)
      ((asif_m64_mul_limb_defined r n 2#64))
      (true)) &&
  let r :=
    cond (BitVec.ult 3#32 kind)
      (let (_, r) := (asif_m64_mul_limb r n 2#64)
      r)
      (r)
  (asif_m64_ln_split_defined r n) &&
  let (r1, r) := (asif_m64_ln_split r n)
  let k : W := r1
  (cond (kind == 0#32)
      ((asif_m64_exp_limbs_defined x r 0#32 n) &&
      let x := (asif_m64_exp_limbs x r 0#32 n)
      (asif_m64_dyadic_defined y 1#64 k n) &&
      let y := (asif_m64_dyadic y 1#64 k n)
      (asif_m64_hyper_level_defined z zm ze k n))
      (cond ((kind == 2#32) || (kind == 3#32))
          ((asif_m64_exp_limbs_defined x r 0#32 n) &&
          let x := (asif_m64_exp_limbs x r 0#32 n)
          (asif_m64_shr_defined x n 1#32) &&
          let x := (asif_m64_shr x n 1#32)
          (asif_m64_exp_limbs_defined y r 1#32 n) &&
          let y := (asif_m64_exp_limbs y r 1#32 n)
          (asif_m64_shr_defined y n ((2#32 * k) + 1#32)) &&
          let y := (asif_m64_shr y n ((2#32 * k) + 1#32))
          (asif_m64_hyper_level_defined z zm ze k n))
          ((asif_m64_whole_defined x 1#64 n) &&
          let x := (asif_m64_whole x 1#64 n)
          (asif_m64_exp_limbs_defined y r 1#32 n) &&
          let y := (asif_m64_exp_limbs y r 1#32 n)
          (asif_m64_shr_defined y n k) &&
          let y := (asif_m64_shr y n k)
          (asif_m64_hyper_level_defined z zm ze 0#32 n)))) &&
  let (x, y, z) :=
    cond (kind == 0#32)
      (let x := (asif_m64_exp_limbs x r 0#32 n)
      let y := (asif_m64_dyadic y 1#64 k n)
      let z := (asif_m64_hyper_level z zm ze k n)
      (x, y, z))
      (let (x, y, z) :=
        cond ((kind == 2#32) || (kind == 3#32))
          (let x := (asif_m64_exp_limbs x r 0#32 n)
          let x := (asif_m64_shr x n 1#32)
          let y := (asif_m64_exp_limbs y r 1#32 n)
          let y := (asif_m64_shr y n ((2#32 * k) + 1#32))
          let z := (asif_m64_hyper_level z zm ze k n)
          (x, y, z))
          (let x := (asif_m64_whole x 1#64 n)
          let y := (asif_m64_exp_limbs y r 1#32 n)
          let y := (asif_m64_shr y n k)
          let z := (asif_m64_hyper_level z zm ze 0#32 n)
          (x, y, z))
      (x, y, z))
  (cond (BitVec.ult 3#32 kind)
      ((asif_m64_fixed_mul_defined p v z y n))
      (true)) &&
  let (p, v) :=
    cond (BitVec.ult 3#32 kind)
      (let (p, v) := (asif_m64_fixed_mul p v z y n)
      (p, v))
      ((p, v))
  (cond (kind == 3#32)
      ((asif_m64_add_defined x y n))
      ((asif_m64_add_defined z y n))) &&
  let (x, z) :=
    cond (kind == 3#32)
      (let (_, x) := (asif_m64_add x y n)
      (x, z))
      (let (_, z) := (asif_m64_add z y n)
      (x, z))
  (asif_m64_add_defined z p n) &&
  let (_, z) := (asif_m64_add z p n)
  (asif_m64_order_defined x z n)

def asif_m64_hyper_above_defined (fuel : Nat) (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) : Bool :=
  let low : W := (cond (BitVec.slt ze 0#32) (0#32 - ze) 0#32)
  let low :=
    cond (BitVec.ult low s)
      (let low := s
      low)
      (low)
  (inSize ((udiv low 64#32).toNat + 4)) &&
  searchD (fun (n : Nat) =>
      let side : W := (asif_m64_hyper_side kind m s zm ze n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      (asif_m64_hyper_side_defined kind m s zm ze n)
    ) (fun go (n : Nat) =>
      cond (stops n)
          (true)
          (let n := (2 * n)
          go n)
    ) fuel ((udiv low 64#32).toNat + 4)

end AsIf.Math64
