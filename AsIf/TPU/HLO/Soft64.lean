import AsIf.Math64.Source.Fma

/-!
Binary64 arithmetic on words with integer operations only, as the StableHLO texts of
`kernels/tpu/hlo` compute it: the definitions `SOFT` of `kernels/tpu/math64_hlo.py`, copied.
Nothing depends on the copy: `hlo_lift` proves that a function in a text equals its definition here.
Each one that stands for an operation of `AsIf.Math64` is proved equal to that operation for all
words, NaN bits included (`SoftSmall64`, `SoftQuotient64`, `SoftFused64`). The others are parts of
these.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def soft_nan (i : W64) : Bool := (BitVec.ult 0x7ff0000000000000#64 i)

def soft_term (i : W64) (s : W64) : Sterm :=
  let u : Sscaled := (asif_m64_normalize i)
  (Sterm.mk ((BitVec.setWidth 128 u.m) <<< 72) (u.e + 0x466#64) s)

def soft_product (i : W64) (j : W64) (s : W64) : Sterm :=
  let u : Sscaled := (asif_m64_normalize i)
  let v : Sscaled := (asif_m64_normalize j)
  (Sterm.mk (((BitVec.setWidth 128 u.m) * (BitVec.setWidth 128 v.m)) <<< 20) ((u.e + v.e) + 52#64) s)

def soft_sum (p : Sterm) (q : Sterm) : Sterm :=
  (cond (BitVec.ult p.e q.e) (asif_m64_add_odd q p) (asif_m64_add_odd p q))

def soft_store (r : Sterm) : W64 :=
  cond (r.m == 0#128)
      (0x0000000000000000#64)
    <|
  let n : W64 := ((asif_m64_zeros r.m) - 1#64)
  (r.s + (asif_m64_round_even (r.m <<< n.toNat) (r.e - n)))

def soft_add (x : W64) (y : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let j : W64 := (y &&& 0x7fffffffffffffff#64)
  let s : W64 := (x &&& 0x8000000000000000#64)
  let t : W64 := (y &&& 0x8000000000000000#64)
  cond ((soft_nan i) || (soft_nan j))
      (0x7ff8000000000000#64)
    <|
  cond (i == 0x7ff0000000000000#64)
      (cond ((j == 0x7ff0000000000000#64) && (s != t)) 0x7ff8000000000000#64 x)
    <|
  cond (j == 0x7ff0000000000000#64)
      (y)
    <|
  cond (i == 0#64)
      (cond (j == 0#64) (x &&& y) y)
    <|
  cond (j == 0#64)
      (x)
    <|
  (soft_store (soft_sum (soft_term i s) (soft_term j t)))

def soft_sub (x : W64) (y : W64) : W64 := (soft_add x (y ^^^ 0x8000000000000000#64))

def soft_mul (x : W64) (y : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let j : W64 := (y &&& 0x7fffffffffffffff#64)
  let s : W64 := ((x ^^^ y) &&& 0x8000000000000000#64)
  cond ((soft_nan i) || (soft_nan j))
      (0x7ff8000000000000#64)
    <|
  cond ((i == 0x7ff0000000000000#64) || (j == 0x7ff0000000000000#64))
      (cond ((i == 0#64) || (j == 0#64)) 0x7ff8000000000000#64 (s ||| 0x7ff0000000000000#64))
    <|
  cond ((i == 0#64) || (j == 0#64))
      (s)
    <|
  (soft_store (soft_product i j s))

def soft_fma (x : W64) (y : W64) (z : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let j : W64 := (y &&& 0x7fffffffffffffff#64)
  let l : W64 := (z &&& 0x7fffffffffffffff#64)
  let s : W64 := ((x ^^^ y) &&& 0x8000000000000000#64)
  let t : W64 := (z &&& 0x8000000000000000#64)
  cond (((soft_nan i) || (soft_nan j)) || (soft_nan l))
      (0x7ff8000000000000#64)
    <|
  cond ((i == 0x7ff0000000000000#64) || (j == 0x7ff0000000000000#64))
      (cond (((i == 0#64) || (j == 0#64)) || ((l == 0x7ff0000000000000#64) && (s != t)))
        0x7ff8000000000000#64 (s ||| 0x7ff0000000000000#64))
    <|
  cond (l == 0x7ff0000000000000#64)
      (z)
    <|
  cond ((i == 0#64) || (j == 0#64))
      (cond (l == 0#64) (s &&& t) z)
    <|
  let p : Sterm := (soft_product i j s)
  (soft_store (cond (l == 0#64) p (soft_sum p (soft_term l t))))

def soft_div (x : W64) (y : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let j : W64 := (y &&& 0x7fffffffffffffff#64)
  let s : W64 := ((x ^^^ y) &&& 0x8000000000000000#64)
  cond (((soft_nan i) || (soft_nan j)) || (((i == 0#64) && (j == 0#64)) || ((i == 0x7ff0000000000000#64) && (j == 0x7ff0000000000000#64))))
      (0x7ff8000000000000#64)
    <|
  cond ((i == 0x7ff0000000000000#64) || (j == 0#64))
      (s ||| 0x7ff0000000000000#64)
    <|
  cond ((i == 0#64) || (j == 0x7ff0000000000000#64))
      (s)
    <|
  let u : Sscaled := (asif_m64_normalize i)
  let v : Sscaled := (asif_m64_normalize j)
  let q : W64 := (cond (BitVec.ule v.m u.m) 1#64 0#64)
  let r : W64 := (cond (BitVec.ule v.m u.m) (u.m - v.m) u.m)
  let (q, r) := loop (fun k (q, r) =>
      let t : W64 := (r <<< 1)
      let b : Bool := (BitVec.ule v.m t)
      let q := (cond b ((q <<< 1) + 1#64) (q <<< 1))
      let r := (cond b (t - v.m) t)
      (q, r)
    ) 55 (q, r)
  let m : W64 := ((q <<< 1) ||| (cond (r == 0#64) 0#64 1#64))
  (soft_store (Sterm.mk ((BitVec.setWidth 128 m) <<< 69) ((u.e - v.e) + 2199#64) s))

def soft_sqrt (x : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  cond ((soft_nan i) || ((x != i) && (i != 0#64)))
      (0x7ff8000000000000#64)
    <|
  cond ((i == 0#64) || (i == 0x7ff0000000000000#64))
      (x)
    <|
  let u : Sscaled := (asif_m64_normalize i)
  let a : W64 := ((u.m <<< (u.e &&& 1#64).toNat) <<< 10)
  let q : W64 := 0#64
  let r : W64 := 0#64
  let (q, r, a) := loop (fun k (q, r, a) =>
      let r := ((r <<< 2) ||| (a >>> 62))
      let t : W64 := ((q <<< 2) ||| 1#64)
      let b : Bool := (BitVec.ule t r)
      let q := (cond b ((q <<< 1) + 1#64) (q <<< 1))
      let r := (cond b (r - t) r)
      let a := (a <<< 2)
      (q, r, a)
    ) 55 (q, r, a)
  let m : W64 := ((q <<< 1) ||| (cond (r == 0#64) 0#64 1#64))
  (asif_m64_round_even ((BitVec.setWidth 128 m) <<< 71) ((u.e >>> 1) + 1661#64))

def soft_key (x : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  (cond (x == i) (0x8000000000000000#64 + i) (0x8000000000000000#64 - i))

def soft_ordered (x : W64) (y : W64) : Bool :=
  (!((soft_nan (x &&& 0x7fffffffffffffff#64)) || (soft_nan (y &&& 0x7fffffffffffffff#64))))

def soft_lt (x : W64) (y : W64) : Bool := ((soft_ordered x y) && (BitVec.ult (soft_key x) (soft_key y)))

def soft_le (x : W64) (y : W64) : Bool := ((soft_ordered x y) && (BitVec.ule (soft_key x) (soft_key y)))

def soft_eq (x : W64) (y : W64) : Bool := ((soft_ordered x y) && ((soft_key x) == (soft_key y)))

def soft_rint (x : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let s : W64 := (x &&& 0x8000000000000000#64)
  cond (soft_nan i)
      (0x7ff8000000000000#64)
    <|
  cond (BitVec.ule 0x4330000000000000#64 i)
      (x)
    <|
  cond (BitVec.ule i 0x3fe0000000000000#64)
      (s)
    <|
  cond (BitVec.ult i 0x3ff0000000000000#64)
      (s ||| 0x3ff0000000000000#64)
    <|
  let n : W64 := (1075#64 - (i >>> 52))
  let q : W64 := (i >>> n.toNat)
  let r : W64 := (i - (q <<< n.toNat))
  let half : W64 := (1#64 <<< (n - 1#64).toNat)
  let q := (cond ((BitVec.ult half r) || ((r == half) && ((q &&& 1#64) != 0#64))) (q + 1#64) q)
  (s ||| (q <<< n.toNat))

def soft_to_i64 (x : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let e : W64 := (i >>> 52)
  let m : W64 := ((i &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let v : W64 := (cond (BitVec.ult e 1023#64) 0#64
    (cond (BitVec.ult e 1075#64) (m >>> (1075#64 - e).toNat) (m <<< (e - 1075#64).toNat)))
  (cond (x == i) v (0#64 - v))

def soft_to_i32 (x : W64) : W := (BitVec.setWidth 32 (soft_to_i64 x))

def soft_integer (v : W64) (s : W64) : W64 :=
  cond (v == 0#64)
      (0#64)
    <|
  let n : W64 := (BitVec.setWidth 64 (clzll v))
  (s + (asif_m64_round_even ((BitVec.setWidth 128 (v <<< n.toNat)) <<< 63) (2261#64 - n)))

def soft_of_u64 (v : W64) : W64 := (soft_integer v 0#64)

def soft_of_i64 (v : W64) : W64 :=
  let s : W64 := (v &&& 0x8000000000000000#64)
  (soft_integer (cond (s == 0#64) v (0#64 - v)) s)

def soft_of_u32 (v : W) : W64 := (soft_integer (BitVec.setWidth 64 v) 0#64)

def soft_of_i32 (v : W) : W64 := (soft_of_i64 (BitVec.signExtend 64 v))

def soft_widen (x : W) : W64 :=
  let i : W64 := (BitVec.setWidth 64 (x &&& 0x7fffffff#32))
  let s : W64 := ((BitVec.setWidth 64 (x &&& 0x80000000#32)) <<< 32)
  cond (BitVec.ult 0x7f800000#64 i)
      (0x7ff8000000000000#64)
    <|
  cond (i == 0x7f800000#64)
      (s ||| 0x7ff0000000000000#64)
    <|
  cond (i == 0#64)
      (s)
    <|
  cond (BitVec.ule 0x800000#64 i)
      (s ||| ((i <<< 29) + 0x3800000000000000#64))
    <|
  let n : W64 := ((BitVec.setWidth 64 (clzll i)) - 11#64)
  (s ||| (((925#64 - n) <<< 52) + (i <<< n.toNat)))

def soft_narrow (x : W64) : W :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let s : W := (BitVec.setWidth 32 ((x &&& 0x8000000000000000#64) >>> 32))
  cond (soft_nan i)
      (0x7fc00000#32)
    <|
  let e : W64 := (i >>> 52)
  cond (BitVec.ult e 872#64)
      (s)
    <|
  cond (BitVec.ule 1151#64 e)
      (s ||| 0x7f800000#32)
    <|
  let m : W64 := ((i &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let n : W64 := (cond (BitVec.ult e 897#64) (926#64 - e) 29#64)
  let b : W64 := (cond (BitVec.ult e 897#64) 0#64 (e - 897#64))
  let q : W64 := (m >>> n.toNat)
  let r : W64 := (m - (q <<< n.toNat))
  let half : W64 := (1#64 <<< (n - 1#64).toNat)
  let c : W64 := ((b <<< 23) + q)
  let c := (cond ((BitVec.ult half r) || ((r == half) && ((q &&& 1#64) != 0#64))) (c + 1#64) c)
  (s ||| (BitVec.setWidth 32 c))

end AsIf.Math64
