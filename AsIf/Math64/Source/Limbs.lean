import AsIf.Math64.C
import AsIf.Math64.Source.Base

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/limbs.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_copy (r : List W64) (a : List W64) (n : Nat) : List W64 :=
  let r := loop (fun k r =>
      let i : Nat := k
      let r := setNth r i (nth a i)
      r
    ) n r
  r

def asif_m64_mul_limb (r : List W64) (n : Nat) (c : W64) : W64 × List W64 :=
  let carry : W64 := 0#64
  let (r, carry) := loop (fun k (r, carry) =>
      let i : Nat := k
      let t : W128 := (((BitVec.setWidth 128 (nth r i)) * (BitVec.setWidth 128 c)) + (BitVec.setWidth 128 carry))
      let r := setNth r i (BitVec.setWidth 64 t)
      let carry := (BitVec.setWidth 64 (t >>> 64))
      (r, carry)
    ) n (r, carry)
  (carry, r)

def asif_m64_div_limb (r : List W64) (n : Nat) (d : W64) : W64 × List W64 :=
  let rest : W64 := 0#64
  let (r, rest) := loop (fun k (r, rest) =>
      let i : Nat := k
      let t : W128 := (((BitVec.setWidth 128 rest) <<< 64) ||| (BitVec.setWidth 128 (nth r ((n - 1) - i))))
      let r := setNth r ((n - 1) - i) (BitVec.setWidth 64 (udiv t (BitVec.setWidth 128 d)))
      let rest := (BitVec.setWidth 64 (urem t (BitVec.setWidth 128 d)))
      (r, rest)
    ) n (r, rest)
  (rest, r)

def asif_m64_add (r : List W64) (a : List W64) (n : Nat) : W64 × List W64 :=
  let carry : W64 := 0#64
  let (r, carry) := loop (fun k (r, carry) =>
      let i : Nat := k
      let t : W128 := (((BitVec.setWidth 128 (nth r i)) + (BitVec.setWidth 128 (nth a i))) + (BitVec.setWidth 128 carry))
      let r := setNth r i (BitVec.setWidth 64 t)
      let carry := (BitVec.setWidth 64 (t >>> 64))
      (r, carry)
    ) n (r, carry)
  (carry, r)

def asif_m64_sub (r : List W64) (a : List W64) (n : Nat) : W64 × List W64 :=
  let borrow : W64 := 0#64
  let (r, borrow) := loop (fun k (r, borrow) =>
      let i : Nat := k
      let t : W128 := (((BitVec.setWidth 128 (nth r i)) - (BitVec.setWidth 128 (nth a i))) - (BitVec.setWidth 128 borrow))
      let r := setNth r i (BitVec.setWidth 64 t)
      let borrow := ((BitVec.setWidth 64 (t >>> 64)) &&& 1#64)
      (r, borrow)
    ) n (r, borrow)
  (borrow, r)

def asif_m64_shr (r : List W64) (n : Nat) (s : W) : List W64 :=
  let q : Nat := (udiv s 64#32).toNat
  let b : W := (urem s 64#32)
  let r := loop (fun k r =>
      let i : Nat := k
      let low : W64 := (cond (Nat.blt (i + q) n) (nth r (i + q)) 0#64)
      let high : W64 := (cond (Nat.blt ((i + q) + 1) n) (nth r ((i + q) + 1)) 0#64)
      let r := setNth r i (cond (b == 0#32) low ((low >>> b.toNat) ||| (high <<< (64#32 - b).toNat)))
      r
    ) n r
  r

def asif_m64_mul (r : List W64) (a : List W64) (b : List W64) (n : Nat) : List W64 :=
  let r := loop (fun k r =>
      let i : Nat := k
      let r := setNth r i 0#64
      r
    ) (2 * n) r
  let r := loop (fun k r =>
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
    ) n r
  r

end AsIf.Math64
