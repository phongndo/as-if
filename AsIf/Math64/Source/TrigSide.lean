import AsIf.Math64.C
import AsIf.Math64.Source.Limbs

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/trig_side.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_part (r : List W64) (a : List W64) (low : Nat) (n : Nat) : List W64 :=
  let r := loop (fun k r =>
      let i : Nat := k
      let r := setNth r i (nth a (low + i))
      r
    ) n r
  r

def asif_m64_whole (r : List W64) (c : W64) (n : Nat) : List W64 :=
  let r := loop (fun k r =>
      let i : Nat := k
      let r := setNth r i 0#64
      r
    ) n r
  let r := setNth r (n - 1) c
  r

def asif_m64_dyadic (r : List W64) (c : W64) (k : W) (n : Nat) : List W64 :=
  let r := (asif_m64_whole r c n)
  let r := (asif_m64_shr r n k)
  r

def asif_m64_fixed_mul (r : List W64) (w : List W64) (a : List W64) (b : List W64) (n : Nat) : List W64 × List W64 :=
  let w := (asif_m64_mul w a b n)
  let r := (asif_m64_part r w (n - 1) n)
  (r, w)

def asif_m64_order (a : List W64) (b : List W64) (n : Nat) : W :=
  let d : List W64 := (limbs n)
  let d := (asif_m64_copy d a n)
  let (r1, d) := (asif_m64_sub d b n)
  let less : W64 := r1
  let d :=
    cond (less != 0#64)
      (let d := (asif_m64_copy d b n)
      let (_, d) := (asif_m64_sub d a n)
      d)
      (d)
  let far : W64 := 0#64
  let far := loop (fun k far =>
      let i : Nat := (1 + k)
      let far := (far ||| (nth d i))
      far
    ) (n - 1) far
  (cond (far == 0#64) 0#32 (cond (less == 0#64) 1#32 2#32))

def asif_m64_arctan (s : List W64) (q2 : W64) (terms : Nat) (n : Nat) : List W64 :=
  let t : List W64 := (limbs n)
  let s := (asif_m64_whole s 0#64 n)
  let (t, s) := loop (fun k (t, s) =>
      let i : Nat := k
      let t := (asif_m64_whole t 1#64 n)
      let t := (divSize t n ((2 * ((terms - 1) - i)) + 1))
      let (_, s) := (asif_m64_div_limb s n q2)
      let (_, t) := (asif_m64_sub t s n)
      let s := (asif_m64_copy s t n)
      (t, s)
    ) terms (t, s)
  s

def asif_m64_pi (p : List W64) (n : Nat) : List W64 :=
  let s : List W64 := (limbs n)
  let p := (asif_m64_arctan p 25#64 (14 * n) n)
  let (_, p) := (asif_m64_mul_limb p n 16#64)
  let (_, p) := (asif_m64_div_limb p n 5#64)
  let s := (asif_m64_arctan s 0xdf21#64 (5 * n) n)
  let (_, s) := (asif_m64_mul_limb s n 4#64)
  let (_, s) := (asif_m64_div_limb s n 239#64)
  let (_, p) := (asif_m64_sub p s n)
  p

def asif_m64_tail (w : List W64) (q : List W64) (e : Nat) (n : Nat) : List W64 :=
  let t : List W64 := (limbs n)
  let v : List W64 := (limbs (2 * n))
  let w := (asif_m64_whole w 1#64 n)
  let (t, v, w) := loop (fun k (t, v, w) =>
      let i : Nat := k
      let j : Nat := ((2 * (((12 * n) - 1) - i)) + e)
      let (t, v) := (asif_m64_fixed_mul t v w q n)
      let t := (divSize t n (j + 1))
      let t := (divSize t n (j + 2))
      let w := (asif_m64_whole w 1#64 n)
      let (_, w) := (asif_m64_sub w t n)
      (t, v, w)
    ) (12 * n) (t, v, w)
  w

def asif_m64_cos_rest (r : List W64) (t : List W64) (n : Nat) : List W64 :=
  let q : List W64 := (limbs n)
  let w : List W64 := (limbs n)
  let v : List W64 := (limbs (2 * n))
  let (q, v) := (asif_m64_fixed_mul q v t t n)
  let w := (asif_m64_tail w q 2 n)
  let (r, v) := (asif_m64_fixed_mul r v q w n)
  let (_, r) := (asif_m64_div_limb r n 2#64)
  r

def asif_m64_sin_rest (r : List W64) (t : List W64) (n : Nat) : List W64 :=
  let q : List W64 := (limbs n)
  let w : List W64 := (limbs n)
  let c : List W64 := (limbs n)
  let v : List W64 := (limbs (2 * n))
  let (q, v) := (asif_m64_fixed_mul q v t t n)
  let w := (asif_m64_tail w q 3 n)
  let (c, v) := (asif_m64_fixed_mul c v t q n)
  let (_, c) := (asif_m64_div_limb c n 6#64)
  let (r, v) := (asif_m64_fixed_mul r v c w n)
  r

def asif_m64_angle_side (cosine : W) (t : List W64) (ym : W64) (yk : W) (n : Nat) : W :=
  let a : List W64 := (limbs n)
  let b : List W64 := (limbs n)
  let y : List W64 := (limbs n)
  let y := (asif_m64_dyadic y ym yk n)
  let (a, b) :=
    cond (cosine != 0#32)
      (let a := (asif_m64_whole a 1#64 n)
      let b := (asif_m64_cos_rest b t n)
      (a, b))
      (let a := (asif_m64_copy a t n)
      let b := (asif_m64_sin_rest b t n)
      (a, b))
  let (_, b) := (asif_m64_add b y n)
  let side : W := (asif_m64_order a b n)
  side

def asif_m64_sinpi_side (cosine : W) (m : W64) (k : W) (ym : W64) (yk : W) (n : Nat) : W :=
  let t : List W64 := (limbs n)
  let t := (asif_m64_pi t n)
  let (_, t) := (asif_m64_mul_limb t n m)
  let t := (asif_m64_shr t n k)
  let side : W := (asif_m64_angle_side cosine t ym yk n)
  side

def asif_m64_quarter (t : List W64) (m : W64) (up : W) (down : W) (n : Nat) : W × List W64 :=
  let guard : Nat := ((udiv up 64#32).toNat + 1)
  let l : Nat := (n + guard)
  let h : List W64 := (limbs l)
  let r : List W64 := (limbs l)
  let d : List W64 := (limbs l)
  let h := (asif_m64_pi h l)
  let h := (asif_m64_shr h l 1#32)
  let r := (asif_m64_dyadic r m (down + 53#32) l)
  let q : W := 0#32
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
  let t := (asif_m64_part t r guard n)
  ((q &&& 3#32), t)

def asif_m64_trig_side (cosine : W) (m : W64) (up : W) (down : W) (ym : W64) (yk : W) (n : Nat) : W :=
  let t : List W64 := (limbs n)
  let (r1, t) := (asif_m64_quarter t m up down n)
  let q : W := r1
  let other : W := ((q &&& 1#32) ^^^ (bit (cosine != 0#32)))
  let side : W := (asif_m64_angle_side other t ym yk n)
  side

def asif_m64_atan2_side (b : W64) (kb : W) (a : W64) (ka : W) (left : W) (ym : W64) (yk : W) (n : Nat) : W :=
  let t : List W64 := (limbs n)
  let s : List W64 := (limbs n)
  let c : List W64 := (limbs n)
  let o : List W64 := (limbs n)
  let t := (asif_m64_dyadic t ym yk n)
  let s := (asif_m64_sin_rest s t n)
  let c := (asif_m64_cos_rest c t n)
  let o := (asif_m64_dyadic o b kb n)
  let (_, c) := (asif_m64_mul_limb c n b)
  let c := (asif_m64_shr c n kb)
  let (_, t) := (asif_m64_mul_limb t n a)
  let t := (asif_m64_shr t n ka)
  let (_, s) := (asif_m64_mul_limb s n a)
  let s := (asif_m64_shr s n ka)
  let (o, c) :=
    cond (left != 0#32)
      (let (_, o) := (asif_m64_add o t n)
      let (_, c) := (asif_m64_add c s n)
      (o, c))
      (let (_, o) := (asif_m64_add o s n)
      let (_, c) := (asif_m64_add c t n)
      (o, c))
  let side : W := (asif_m64_order o c n)
  side

def asif_m64_sinpi_above (fuel : Nat) (cosine : W) (m : W64) (k : W) (ym : W64) (yk : W) : Option (W) :=
  searchM (fun (n : Nat) =>
      let side : W := (asif_m64_sinpi_side cosine m k ym yk n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      let n := (2 * n)
      n
    ) fuel ((udiv yk 64#32).toNat + 5)

def asif_m64_trig_above (fuel : Nat) (cosine : W) (m : W64) (up : W) (down : W) (ym : W64) (yk : W) : Option (W) :=
  searchM (fun (n : Nat) =>
      let side : W := (asif_m64_trig_side cosine m up down ym yk n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      let n := (2 * n)
      n
    ) fuel ((udiv yk 64#32).toNat + 5)

def asif_m64_atan2_above (fuel : Nat) (b : W64) (kb : W) (a : W64) (ka : W) (left : W) (ym : W64) (yk : W) : Option (W) :=
  searchM (fun (n : Nat) =>
      let side : W := (asif_m64_atan2_side b kb a ka left ym yk n)
      cond (side != 0#32)
          (some (some (side &&& 1#32)))
        <|
      some none
    ) (fun (n : Nat) =>
      let n := (2 * n)
      n
    ) fuel ((udiv yk 64#32).toNat + 5)

end AsIf.Math64
