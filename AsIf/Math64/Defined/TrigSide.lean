import AsIf.Math64.DefinedC
import AsIf.Math64.Source.TrigSide
import AsIf.Math64.Defined.Limbs

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/trig_side.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_part_defined (r : List W64) (a : List W64) (low : Nat) (n : Nat) : Bool :=
  loopD (fun k r =>
      let i : Nat := k
      let r := setNth r i (nth a (low + i))
      r
    ) (fun k r =>
      let i : Nat := k
      (Nat.blt i r.length) &&
      (inSize (low + i)) &&
      (Nat.blt (low + i) a.length)
    ) n r

def asif_m64_whole_defined (r : List W64) (c : W64) (n : Nat) : Bool :=
  loopD (fun k r =>
      let i : Nat := k
      let r := setNth r i 0#64
      r
    ) (fun k r =>
      let i : Nat := k
      (Nat.blt i r.length)
    ) n r &&
  let r := loop (fun k r =>
      let i : Nat := k
      let r := setNth r i 0#64
      r
    ) n r
  (Nat.ble 1 n) &&
  (Nat.blt (n - 1) r.length)

def asif_m64_dyadic_defined (r : List W64) (c : W64) (k : W) (n : Nat) : Bool :=
  (asif_m64_whole_defined r c n) &&
  let r := (asif_m64_whole r c n)
  (asif_m64_shr_defined r n k)

def asif_m64_fixed_mul_defined (r : List W64) (w : List W64) (a : List W64) (b : List W64) (n : Nat) : Bool :=
  (asif_m64_mul_defined w a b n) &&
  let w := (asif_m64_mul w a b n)
  (Nat.ble 1 n) &&
  (asif_m64_part_defined r w (n - 1) n)

def asif_m64_order_defined (a : List W64) (b : List W64) (n : Nat) : Bool :=
  let d : List W64 := (limbs n)
  (asif_m64_copy_defined d a n) &&
  let d := (asif_m64_copy d a n)
  (asif_m64_sub_defined d b n) &&
  let (r1, d) := (asif_m64_sub d b n)
  let less : W64 := r1
  (cond (less != 0#64)
      ((asif_m64_copy_defined d b n) &&
      let d := (asif_m64_copy d b n)
      (asif_m64_sub_defined d a n))
      (true)) &&
  let d :=
    cond (less != 0#64)
      (let d := (asif_m64_copy d b n)
      let (_, d) := (asif_m64_sub d a n)
      d)
      (d)
  let far : W64 := 0#64
  loopD (fun k far =>
      let i : Nat := (1 + k)
      let far := (far ||| (nth d i))
      far
    ) (fun k far =>
      let i : Nat := (1 + k)
      (Nat.blt i d.length)
    ) (n - 1) far

def asif_m64_arctan_defined (s : List W64) (q2 : W64) (terms : Nat) (n : Nat) : Bool :=
  let t : List W64 := (limbs n)
  (asif_m64_whole_defined s 0#64 n) &&
  let s := (asif_m64_whole s 0#64 n)
  loopD (fun k (t, s) =>
      let i : Nat := k
      let t := (asif_m64_whole t 1#64 n)
      let t := (divSize t n ((2 * ((terms - 1) - i)) + 1))
      let (_, s) := (asif_m64_div_limb s n q2)
      let (_, t) := (asif_m64_sub t s n)
      let s := (asif_m64_copy s t n)
      (t, s)
    ) (fun k (t, s) =>
      let i : Nat := k
      (asif_m64_whole_defined t 1#64 n) &&
      let t := (asif_m64_whole t 1#64 n)
      (Nat.ble 1 terms) &&
      (Nat.ble i (terms - 1)) &&
      (inSize (2 * ((terms - 1) - i))) &&
      (inSize ((2 * ((terms - 1) - i)) + 1)) &&
      (asif_m64_div_limb_defined t n (BitVec.ofNat 64 ((2 * ((terms - 1) - i)) + 1))) &&
      let t := (divSize t n ((2 * ((terms - 1) - i)) + 1))
      (asif_m64_div_limb_defined s n q2) &&
      let (_, s) := (asif_m64_div_limb s n q2)
      (asif_m64_sub_defined t s n) &&
      let (_, t) := (asif_m64_sub t s n)
      (asif_m64_copy_defined s t n)
    ) terms (t, s)

def asif_m64_pi_defined (p : List W64) (n : Nat) : Bool :=
  let s : List W64 := (limbs n)
  (inSize (14 * n)) &&
  (asif_m64_arctan_defined p 25#64 (14 * n) n) &&
  let p := (asif_m64_arctan p 25#64 (14 * n) n)
  (asif_m64_mul_limb_defined p n 16#64) &&
  let (_, p) := (asif_m64_mul_limb p n 16#64)
  (asif_m64_div_limb_defined p n 5#64) &&
  let (_, p) := (asif_m64_div_limb p n 5#64)
  (inSize (5 * n)) &&
  (asif_m64_arctan_defined s 0xdf21#64 (5 * n) n) &&
  let s := (asif_m64_arctan s 0xdf21#64 (5 * n) n)
  (asif_m64_mul_limb_defined s n 4#64) &&
  let (_, s) := (asif_m64_mul_limb s n 4#64)
  (asif_m64_div_limb_defined s n 239#64) &&
  let (_, s) := (asif_m64_div_limb s n 239#64)
  (asif_m64_sub_defined p s n)

def asif_m64_tail_defined (w : List W64) (q : List W64) (e : Nat) (n : Nat) : Bool :=
  let t : List W64 := (limbs n)
  (inSize (2 * n)) &&
  let v : List W64 := (limbs (2 * n))
  (asif_m64_whole_defined w 1#64 n) &&
  let w := (asif_m64_whole w 1#64 n)
  (inSize (12 * n)) &&
  loopD (fun k (t, v, w) =>
      let i : Nat := k
      let j : Nat := ((2 * (((12 * n) - 1) - i)) + e)
      let (t, v) := (asif_m64_fixed_mul t v w q n)
      let t := (divSize t n (j + 1))
      let t := (divSize t n (j + 2))
      let w := (asif_m64_whole w 1#64 n)
      let (_, w) := (asif_m64_sub w t n)
      (t, v, w)
    ) (fun k (t, v, w) =>
      let i : Nat := k
      (inSize (12 * n)) &&
      (Nat.ble 1 (12 * n)) &&
      (Nat.ble i ((12 * n) - 1)) &&
      (inSize (2 * (((12 * n) - 1) - i))) &&
      (inSize ((2 * (((12 * n) - 1) - i)) + e)) &&
      let j : Nat := ((2 * (((12 * n) - 1) - i)) + e)
      (asif_m64_fixed_mul_defined t v w q n) &&
      let (t, v) := (asif_m64_fixed_mul t v w q n)
      (inSize (j + 1)) &&
      (asif_m64_div_limb_defined t n (BitVec.ofNat 64 (j + 1))) &&
      let t := (divSize t n (j + 1))
      (inSize (j + 2)) &&
      (asif_m64_div_limb_defined t n (BitVec.ofNat 64 (j + 2))) &&
      let t := (divSize t n (j + 2))
      (asif_m64_whole_defined w 1#64 n) &&
      let w := (asif_m64_whole w 1#64 n)
      (asif_m64_sub_defined w t n)
    ) (12 * n) (t, v, w)

def asif_m64_cos_rest_defined (r : List W64) (t : List W64) (n : Nat) : Bool :=
  let q : List W64 := (limbs n)
  let w : List W64 := (limbs n)
  (inSize (2 * n)) &&
  let v : List W64 := (limbs (2 * n))
  (asif_m64_fixed_mul_defined q v t t n) &&
  let (q, v) := (asif_m64_fixed_mul q v t t n)
  (asif_m64_tail_defined w q 2 n) &&
  let w := (asif_m64_tail w q 2 n)
  (asif_m64_fixed_mul_defined r v q w n) &&
  let (r, v) := (asif_m64_fixed_mul r v q w n)
  (asif_m64_div_limb_defined r n 2#64)

def asif_m64_sin_rest_defined (r : List W64) (t : List W64) (n : Nat) : Bool :=
  let q : List W64 := (limbs n)
  let w : List W64 := (limbs n)
  let c : List W64 := (limbs n)
  (inSize (2 * n)) &&
  let v : List W64 := (limbs (2 * n))
  (asif_m64_fixed_mul_defined q v t t n) &&
  let (q, v) := (asif_m64_fixed_mul q v t t n)
  (asif_m64_tail_defined w q 3 n) &&
  let w := (asif_m64_tail w q 3 n)
  (asif_m64_fixed_mul_defined c v t q n) &&
  let (c, v) := (asif_m64_fixed_mul c v t q n)
  (asif_m64_div_limb_defined c n 6#64) &&
  let (_, c) := (asif_m64_div_limb c n 6#64)
  (asif_m64_fixed_mul_defined r v c w n)

def asif_m64_angle_side_defined (cosine : W) (t : List W64) (ym : W64) (yk : W) (n : Nat) : Bool :=
  let a : List W64 := (limbs n)
  let b : List W64 := (limbs n)
  let y : List W64 := (limbs n)
  (asif_m64_dyadic_defined y ym yk n) &&
  let y := (asif_m64_dyadic y ym yk n)
  (cond (cosine != 0#32)
      ((asif_m64_whole_defined a 1#64 n) &&
      let a := (asif_m64_whole a 1#64 n)
      (asif_m64_cos_rest_defined b t n))
      ((asif_m64_copy_defined a t n) &&
      let a := (asif_m64_copy a t n)
      (asif_m64_sin_rest_defined b t n))) &&
  let (a, b) :=
    cond (cosine != 0#32)
      (let a := (asif_m64_whole a 1#64 n)
      let b := (asif_m64_cos_rest b t n)
      (a, b))
      (let a := (asif_m64_copy a t n)
      let b := (asif_m64_sin_rest b t n)
      (a, b))
  (asif_m64_add_defined b y n) &&
  let (_, b) := (asif_m64_add b y n)
  (asif_m64_order_defined a b n)

def asif_m64_sinpi_side_defined (cosine : W) (m : W64) (k : W) (ym : W64) (yk : W) (n : Nat) : Bool :=
  let t : List W64 := (limbs n)
  (asif_m64_pi_defined t n) &&
  let t := (asif_m64_pi t n)
  (asif_m64_mul_limb_defined t n m) &&
  let (_, t) := (asif_m64_mul_limb t n m)
  (asif_m64_shr_defined t n k) &&
  let t := (asif_m64_shr t n k)
  (asif_m64_angle_side_defined cosine t ym yk n)

def asif_m64_quarter_defined (t : List W64) (m : W64) (up : W) (down : W) (n : Nat) : Bool :=
  (inSize ((udiv up 64#32).toNat + 1)) &&
  let guard : Nat := ((udiv up 64#32).toNat + 1)
  (inSize (n + guard)) &&
  let l : Nat := (n + guard)
  let h : List W64 := (limbs l)
  let r : List W64 := (limbs l)
  let d : List W64 := (limbs l)
  (asif_m64_pi_defined h l) &&
  let h := (asif_m64_pi h l)
  (asif_m64_shr_defined h l 1#32) &&
  let h := (asif_m64_shr h l 1#32)
  (asif_m64_dyadic_defined r m (down + 53#32) l) &&
  let r := (asif_m64_dyadic r m (down + 53#32) l)
  let q : W := 0#32
  loopD (fun k (d, r, q) =>
      let i : Nat := k
      let d := (asif_m64_copy d r l)
      let (_, r) := (asif_m64_add r d l)
      let d := (asif_m64_copy d r l)
      let (r1, d) := (asif_m64_sub d h l)
      let less : W64 := r1
      let q := (2#32 * q)
      let (r, q) :=
        cond (less == 0#64)
          (let r := (asif_m64_copy r d l)
          let q := (q + 1#32)
          (r, q))
          ((r, q))
      (d, r, q)
    ) (fun k (d, r, q) =>
      let i : Nat := k
      (asif_m64_copy_defined d r l) &&
      let d := (asif_m64_copy d r l)
      (asif_m64_add_defined r d l) &&
      let (_, r) := (asif_m64_add r d l)
      (asif_m64_copy_defined d r l) &&
      let d := (asif_m64_copy d r l)
      (asif_m64_sub_defined d h l) &&
      let (r2, d) := (asif_m64_sub d h l)
      let less : W64 := r2
      let q := (2#32 * q)
      cond (less == 0#64)
          ((asif_m64_copy_defined r d l))
          (true)
    ) up.toNat (d, r, q) &&
  let (d, r, q) := loop (fun k (d, r, q) =>
      let i : Nat := k
      let d := (asif_m64_copy d r l)
      let (_, r) := (asif_m64_add r d l)
      let d := (asif_m64_copy d r l)
      let (r1, d) := (asif_m64_sub d h l)
      let less : W64 := r1
      let q := (2#32 * q)
      let (r, q) :=
        cond (less == 0#64)
          (let r := (asif_m64_copy r d l)
          let q := (q + 1#32)
          (r, q))
          ((r, q))
      (d, r, q)
    ) up.toNat (d, r, q)
  (asif_m64_part_defined t r guard n)

def asif_m64_trig_side_defined (cosine : W) (m : W64) (up : W) (down : W) (ym : W64) (yk : W) (n : Nat) : Bool :=
  let t : List W64 := (limbs n)
  (asif_m64_quarter_defined t m up down n) &&
  let (r1, t) := (asif_m64_quarter t m up down n)
  let q : W := r1
  let other : W := ((q &&& 1#32) ^^^ (bit (cosine != 0#32)))
  (asif_m64_angle_side_defined other t ym yk n)

def asif_m64_atan2_side_defined (b : W64) (kb : W) (a : W64) (ka : W) (left : W) (ym : W64) (yk : W) (n : Nat) : Bool :=
  let t : List W64 := (limbs n)
  let s : List W64 := (limbs n)
  let c : List W64 := (limbs n)
  let o : List W64 := (limbs n)
  (asif_m64_dyadic_defined t ym yk n) &&
  let t := (asif_m64_dyadic t ym yk n)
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
  (cond (left != 0#32)
      ((asif_m64_add_defined o t n) &&
      let (_, o) := (asif_m64_add o t n)
      (asif_m64_add_defined c s n))
      ((asif_m64_add_defined o s n) &&
      let (_, o) := (asif_m64_add o s n)
      (asif_m64_add_defined c t n))) &&
  let (o, c) :=
    cond (left != 0#32)
      (let (_, o) := (asif_m64_add o t n)
      let (_, c) := (asif_m64_add c s n)
      (o, c))
      (let (_, o) := (asif_m64_add o s n)
      let (_, c) := (asif_m64_add c t n)
      (o, c))
  (asif_m64_order_defined o c n)

def asif_m64_sinpi_above_defined (fuel : Nat) (cosine : W) (m : W64) (k : W) (ym : W64) (yk : W) : Bool :=
  (inSize ((udiv yk 64#32).toNat + 5)) &&
  searchD (fun (n : Nat) =>
      let side : W := (asif_m64_sinpi_side cosine m k ym yk n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      (asif_m64_sinpi_side_defined cosine m k ym yk n)
    ) (fun go (n : Nat) =>
      cond (stops n)
          (true)
          (let n := (2 * n)
          go n)
    ) fuel ((udiv yk 64#32).toNat + 5)

def asif_m64_trig_above_defined (fuel : Nat) (cosine : W) (m : W64) (up : W) (down : W) (ym : W64) (yk : W) : Bool :=
  (inSize ((udiv yk 64#32).toNat + 5)) &&
  searchD (fun (n : Nat) =>
      let side : W := (asif_m64_trig_side cosine m up down ym yk n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      (asif_m64_trig_side_defined cosine m up down ym yk n)
    ) (fun go (n : Nat) =>
      cond (stops n)
          (true)
          (let n := (2 * n)
          go n)
    ) fuel ((udiv yk 64#32).toNat + 5)

def asif_m64_atan2_above_defined (fuel : Nat) (b : W64) (kb : W) (a : W64) (ka : W) (left : W) (ym : W64) (yk : W) : Bool :=
  (inSize ((udiv yk 64#32).toNat + 5)) &&
  searchD (fun (n : Nat) =>
      let side : W := (asif_m64_atan2_side b kb a ka left ym yk n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      (asif_m64_atan2_side_defined b kb a ka left ym yk n)
    ) (fun go (n : Nat) =>
      cond (stops n)
          (true)
          (let n := (2 * n)
          go n)
    ) fuel ((udiv yk 64#32).toNat + 5)

end AsIf.Math64
