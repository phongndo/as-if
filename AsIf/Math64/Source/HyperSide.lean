import AsIf.Math64.C
import AsIf.Math64.Source.TrigSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/hyper_side.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def ASIF_M64_LN2 : List W64 := [0xed2eae35c1382144#64, 0x559552fb4afa1b10#64, 0xe7b876206debac98#64,
  0x8a0d175b8baafa2b#64, 0x40f343267298b62d#64, 0xc9e3b39803f2f6af#64, 0xb17217f7d1cf79ab#64,
  0x0000000000000000#64]

def asif_m64_ln_two_sum (p : List W64) (n : Nat) : List W64 :=
  let t : List W64 := (limbs n)
  let p := (asif_m64_whole p 0#64 n)
  let (t, p) := loop (fun k (t, p) =>
      let i : Nat := k
      let t := (asif_m64_whole t 1#64 n)
      let t := (divSize t n ((2 * (((21 * n) - 1) - i)) + 1))
      let (_, p) := (asif_m64_div_limb p n 9#64)
      let (_, p) := (asif_m64_add p t n)
      (t, p)
    ) (21 * n) (t, p)
  let (_, p) := (asif_m64_mul_limb p n 2#64)
  let (_, p) := (asif_m64_div_limb p n 3#64)
  p

def asif_m64_ln_two (p : List W64) (n : Nat) : List W64 :=
  let p :=
    cond (Nat.ble n 8)
      (let p := (asif_m64_part p ASIF_M64_LN2 (8 - n) n)
      p)
      (let p := (asif_m64_ln_two_sum p n)
      p)
  p

def asif_m64_ln_split (r : List W64) (n : Nat) : W × List W64 :=
  let w : List W64 := (limbs n)
  let w := (asif_m64_copy w r n)
  let (_, w) := (asif_m64_mul_limb w n 0x1715#64)
  let q : W64 := (((nth w (n - 1)) >>> 12) &&& 0xfff#64)
  let w := (asif_m64_ln_two w n)
  let (_, w) := (asif_m64_mul_limb w n q)
  let (_, r) := (asif_m64_sub r w n)
  ((BitVec.setWidth 32 q), r)

def asif_m64_exp_limbs (w : List W64) (r : List W64) (minus : W) (n : Nat) : List W64 :=
  let x : List W64 := (limbs n)
  let t : List W64 := (limbs n)
  let v : List W64 := (limbs (2 * n))
  let x := (asif_m64_copy x r n)
  let x := (asif_m64_shr x n 8#32)
  let w := (asif_m64_whole w 1#64 n)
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
  let (t, w, v) := loop (fun k (t, w, v) =>
      let i : Nat := k
      let t := (asif_m64_copy t w n)
      let (w, v) := (asif_m64_fixed_mul w v t t n)
      (t, w, v)
    ) 8 (t, w, v)
  w

def asif_m64_hyper_level (z : List W64) (zm : W64) (ze : W) (k : W) (n : Nat) : List W64 :=
  let z := (asif_m64_dyadic z zm (cond (BitVec.slt (k - 2#32) ze) 2#32 (k - ze)) n)
  z

def asif_m64_hyper_side (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) (n : Nat) : W :=
  let r : List W64 := (limbs n)
  let x : List W64 := (limbs n)
  let y : List W64 := (limbs n)
  let z : List W64 := (limbs n)
  let p : List W64 := (limbs n)
  let v : List W64 := (limbs (2 * n))
  let r := (asif_m64_dyadic r m s n)
  let r :=
    cond (BitVec.ult 3#32 kind)
      (let (_, r) := (asif_m64_mul_limb r n 2#64)
      r)
      (r)
  let (r1, r) := (asif_m64_ln_split r n)
  let k : W := r1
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
  let (p, v) :=
    cond (BitVec.ult 3#32 kind)
      (let (p, v) := (asif_m64_fixed_mul p v z y n)
      (p, v))
      ((p, v))
  let (x, z) :=
    cond (kind == 3#32)
      (let (_, x) := (asif_m64_add x y n)
      (x, z))
      (let (_, z) := (asif_m64_add z y n)
      (x, z))
  let (_, z) := (asif_m64_add z p n)
  let side : W := (asif_m64_order x z n)
  side

def asif_m64_hyper_above (fuel : Nat) (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) : Option (W) :=
  let low : W := (cond (BitVec.slt ze 0#32) (0#32 - ze) 0#32)
  let low :=
    cond (BitVec.ult low s)
      (let low := s
      low)
      (low)
  searchM (fun (n : Nat) =>
      let side : W := (asif_m64_hyper_side kind m s zm ze n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      let n := (2 * n)
      n
    ) fuel ((udiv low 64#32).toNat + 4)

end AsIf.Math64
