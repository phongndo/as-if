import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Limbs
import AsIf.Math64.Defined.Base

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/limbs.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_copy_defined (r : List W64) (a : List W64) (n : Nat) : Bool :=
  loopD (fun k r =>
      let i : Nat := k
      let r := setNth r i (nth a i)
      r
    ) (fun k r =>
      let i : Nat := k
      (Nat.blt i r.length) &&
      (Nat.blt i a.length)
    ) n r

def asif_m64_mul_limb_defined (r : List W64) (n : Nat) (c : W64) : Bool :=
  let carry : W64 := 0#64
  loopD (fun k (r, carry) =>
      let i : Nat := k
      let t : W128 := (((BitVec.setWidth 128 (nth r i)) * (BitVec.setWidth 128 c)) + (BitVec.setWidth 128 carry))
      let r := setNth r i (BitVec.setWidth 64 t)
      let carry := (BitVec.setWidth 64 (t >>> 64))
      (r, carry)
    ) (fun k (r, carry) =>
      let i : Nat := k
      (Nat.blt i r.length) &&
      let t : W128 := (((BitVec.setWidth 128 (nth r i)) * (BitVec.setWidth 128 c)) + (BitVec.setWidth 128 carry))
      (Nat.blt i r.length)
    ) n (r, carry)

def asif_m64_div_limb_defined (r : List W64) (n : Nat) (d : W64) : Bool :=
  let rest : W64 := 0#64
  loopD (fun k (r, rest) =>
      let i : Nat := k
      let t : W128 := (((BitVec.setWidth 128 rest) <<< 64) ||| (BitVec.setWidth 128 (nth r ((n - 1) - i))))
      let r := setNth r ((n - 1) - i) (BitVec.setWidth 64 (udiv t (BitVec.setWidth 128 d)))
      let rest := (BitVec.setWidth 64 (urem t (BitVec.setWidth 128 d)))
      (r, rest)
    ) (fun k (r, rest) =>
      let i : Nat := k
      (Nat.ble 1 n) &&
      (Nat.ble i (n - 1)) &&
      (Nat.blt ((n - 1) - i) r.length) &&
      let t : W128 := (((BitVec.setWidth 128 rest) <<< 64) ||| (BitVec.setWidth 128 (nth r ((n - 1) - i))))
      (Nat.ble 1 n) &&
      (Nat.ble i (n - 1)) &&
      (Nat.blt ((n - 1) - i) r.length) &&
      ((BitVec.setWidth 128 d) != 0#128) &&
      let r := setNth r ((n - 1) - i) (BitVec.setWidth 64 (udiv t (BitVec.setWidth 128 d)))
      ((BitVec.setWidth 128 d) != 0#128)
    ) n (r, rest)

def asif_m64_add_defined (r : List W64) (a : List W64) (n : Nat) : Bool :=
  let carry : W64 := 0#64
  loopD (fun k (r, carry) =>
      let i : Nat := k
      let t : W128 := (((BitVec.setWidth 128 (nth r i)) + (BitVec.setWidth 128 (nth a i))) + (BitVec.setWidth 128 carry))
      let r := setNth r i (BitVec.setWidth 64 t)
      let carry := (BitVec.setWidth 64 (t >>> 64))
      (r, carry)
    ) (fun k (r, carry) =>
      let i : Nat := k
      (Nat.blt i r.length) &&
      (Nat.blt i a.length) &&
      let t : W128 := (((BitVec.setWidth 128 (nth r i)) + (BitVec.setWidth 128 (nth a i))) + (BitVec.setWidth 128 carry))
      (Nat.blt i r.length)
    ) n (r, carry)

def asif_m64_sub_defined (r : List W64) (a : List W64) (n : Nat) : Bool :=
  let borrow : W64 := 0#64
  loopD (fun k (r, borrow) =>
      let i : Nat := k
      let t : W128 := (((BitVec.setWidth 128 (nth r i)) - (BitVec.setWidth 128 (nth a i))) - (BitVec.setWidth 128 borrow))
      let r := setNth r i (BitVec.setWidth 64 t)
      let borrow := ((BitVec.setWidth 64 (t >>> 64)) &&& 1#64)
      (r, borrow)
    ) (fun k (r, borrow) =>
      let i : Nat := k
      (Nat.blt i r.length) &&
      (Nat.blt i a.length) &&
      let t : W128 := (((BitVec.setWidth 128 (nth r i)) - (BitVec.setWidth 128 (nth a i))) - (BitVec.setWidth 128 borrow))
      (Nat.blt i r.length)
    ) n (r, borrow)

def asif_m64_shr_defined (r : List W64) (n : Nat) (s : W) : Bool :=
  let q : Nat := (udiv s 64#32).toNat
  let b : W := (urem s 64#32)
  loopD (fun k r =>
      let i : Nat := k
      let low : W64 := (cond (Nat.blt (i + q) n) (nth r (i + q)) 0#64)
      let high : W64 := (cond (Nat.blt ((i + q) + 1) n) (nth r ((i + q) + 1)) 0#64)
      let r := setNth r i (cond (b == 0#32) low ((low >>> b.toNat) ||| (high <<< (64#32 - b).toNat)))
      r
    ) (fun k r =>
      let i : Nat := k
      (inSize (i + q)) &&
      (cond (Nat.blt (i + q) n) ((inSize (i + q)) && (Nat.blt (i + q) r.length)) true) &&
      let low : W64 := (cond (Nat.blt (i + q) n) (nth r (i + q)) 0#64)
      (inSize (i + q)) &&
      (inSize ((i + q) + 1)) &&
      (cond (Nat.blt ((i + q) + 1) n) ((inSize (i + q)) && (inSize ((i + q) + 1)) && (Nat.blt ((i + q) + 1) r.length)) true) &&
      let high : W64 := (cond (Nat.blt ((i + q) + 1) n) (nth r ((i + q) + 1)) 0#64)
      (Nat.blt i r.length) &&
      (cond (b == 0#32) true ((Nat.blt b.toNat 64) && (Nat.blt (64#32 - b).toNat 64)))
    ) n r

def asif_m64_mul_defined (r : List W64) (a : List W64) (b : List W64) (n : Nat) : Bool :=
  (inSize (2 * n)) &&
  loopD (fun k r =>
      let i : Nat := k
      let r := setNth r i 0#64
      r
    ) (fun k r =>
      let i : Nat := k
      (Nat.blt i r.length)
    ) (2 * n) r &&
  let r := loop (fun k r =>
      let i : Nat := k
      let r := setNth r i 0#64
      r
    ) (2 * n) r
  loopD (fun k r =>
      let i : Nat := k
      let carry : W64 := 0#64
      let (r, carry) := loop (fun k (r, carry) =>
          let j : Nat := k
          let t : W128 := ((((BitVec.setWidth 128 (nth a i)) * (BitVec.setWidth 128 (nth b j))) + (BitVec.setWidth 128 (nth r (i + j)))) + (BitVec.setWidth 128 carry))
          let r := setNth r (i + j) (BitVec.setWidth 64 t)
          let carry := (BitVec.setWidth 64 (t >>> 64))
          (r, carry)
        ) n (r, carry)
      let r := setNth r (i + n) carry
      r
    ) (fun k r =>
      let i : Nat := k
      let carry : W64 := 0#64
      loopD (fun k (r, carry) =>
          let j : Nat := k
          let t : W128 := ((((BitVec.setWidth 128 (nth a i)) * (BitVec.setWidth 128 (nth b j))) + (BitVec.setWidth 128 (nth r (i + j)))) + (BitVec.setWidth 128 carry))
          let r := setNth r (i + j) (BitVec.setWidth 64 t)
          let carry := (BitVec.setWidth 64 (t >>> 64))
          (r, carry)
        ) (fun k (r, carry) =>
          let j : Nat := k
          (Nat.blt i a.length) &&
          (Nat.blt j b.length) &&
          (inSize (i + j)) &&
          (Nat.blt (i + j) r.length) &&
          let t : W128 := ((((BitVec.setWidth 128 (nth a i)) * (BitVec.setWidth 128 (nth b j))) + (BitVec.setWidth 128 (nth r (i + j)))) + (BitVec.setWidth 128 carry))
          (inSize (i + j)) &&
          (Nat.blt (i + j) r.length)
        ) n (r, carry) &&
      let (r, carry) := loop (fun k (r, carry) =>
          let j : Nat := k
          let t : W128 := ((((BitVec.setWidth 128 (nth a i)) * (BitVec.setWidth 128 (nth b j))) + (BitVec.setWidth 128 (nth r (i + j)))) + (BitVec.setWidth 128 carry))
          let r := setNth r (i + j) (BitVec.setWidth 64 t)
          let carry := (BitVec.setWidth 64 (t >>> 64))
          (r, carry)
        ) n (r, carry)
      (inSize (i + n)) &&
      (Nat.blt (i + n) r.length)
    ) n r

end AsIf.Math64
