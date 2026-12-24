import AsIf.Math64.C

/-!
Binary32 arithmetic on words with integer operations only, as the StableHLO texts of
`kernels/tpu/hlo` compute it: the definitions `SOFT32` of `kernels/tpu/math64_hlo.py`, copied.
Nothing depends on the copy: `hlo_lift` proves that a function in a text equals its definition here.
Each one that stands for an operation of `AsIf.MathCore` is proved equal to that operation for all
words, NaN bits included (`SoftSmall32`, `SoftQuotient32`, `SoftFused32`). The others are parts of
these.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

structure Spart where
  m : W
  e : W
  deriving DecidableEq, Repr, Inhabited

def soft32_nan (i : W) : Bool := (BitVec.ult 0x7f800000#32 i)

def soft32_part (i : W) : Spart :=
  cond (BitVec.ult i 0x800000#32)
      ((Spart.mk i 1#32))
    <|
  (Spart.mk ((i &&& 0x7fffff#32) ||| 0x800000#32) (i >>> 23))

def soft32_odd (m : W) (s : W) : W :=
  cond (BitVec.ult 31#32 s)
      ((cond (m == 0#32) 0#32 1#32))
    <|
  let q : W := (m >>> s.toNat)
  (cond ((q <<< s.toNat) == m) q (q ||| 1#32))

def soft32_odd64 (m : W64) (s : W) : W64 :=
  cond (BitVec.ult 63#32 s)
      ((cond (m == 0#64) 0#64 1#64))
    <|
  let q : W64 := (m >>> s.toNat)
  (cond ((q <<< s.toNat) == m) q (q ||| 1#64))

def soft32_high (m : W64) : W :=
  let h : W := (BitVec.setWidth 32 (m >>> 32))
  (cond ((BitVec.setWidth 32 m) == 0#32) h (h ||| 1#32))

def soft32_store (m : W) (k : W) : W :=
  let z : W := (clz m)
  let n : W := (cond (BitVec.ult z k) z k)
  let v : W := (m <<< n.toNat)
  let q : W := (v >>> 8)
  let r : W := ((v &&& 255#32) + (q &&& 1#32))
  let c : W := (((k - n) <<< 23) + q)
  let c := (cond (BitVec.ult 128#32 r) (c + 1#32) c)
  (cond (BitVec.ult c 0x7f800000#32) c 0x7f800000#32)

def soft32_place (m : W) (k : W) : W :=
  let b : Bool := (BitVec.slt k 0#32)
  (soft32_store (cond b (soft32_odd m (0#32 - k)) m) (cond b 0#32 k))

def soft32_add (x : W) (y : W) : W :=
  let b : Bool := (BitVec.ult (x &&& 0x7fffffff#32) (y &&& 0x7fffffff#32))
  let g : W := (cond b y x)
  let l : W := (cond b x y)
  let i : W := (g &&& 0x7fffffff#32)
  cond (soft32_nan i)
      (0x7fc00000#32)
    <|
  cond (i == 0x7f800000#32)
      (cond ((g ^^^ l) == 0x80000000#32) 0x7fc00000#32 g)
    <|
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part (l &&& 0x7fffffff#32))
  let m : W := (u.m <<< 6)
  let t : W := (soft32_odd (v.m <<< 6) (u.e - v.e))
  let r : W := (cond (((g ^^^ l) &&& 0x80000000#32) == 0#32) (m + t) (m - t))
  cond (r == 0#32)
      ((g &&& l) &&& 0x80000000#32)
    <|
  ((g &&& 0x80000000#32) ||| (soft32_store r (u.e + 1#32)))

def soft32_sub (x : W) (y : W) : W := (soft32_add x (y ^^^ 0x80000000#32))

def soft32_mul (x : W) (y : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let j : W := (y &&& 0x7fffffff#32)
  let s : W := ((x ^^^ y) &&& 0x80000000#32)
  cond ((soft32_nan i) || (soft32_nan j))
      (0x7fc00000#32)
    <|
  cond ((i == 0x7f800000#32) || (j == 0x7f800000#32))
      (cond ((i == 0#32) || (j == 0#32)) 0x7fc00000#32 (s ||| 0x7f800000#32))
    <|
  cond ((i == 0#32) || (j == 0#32))
      (s)
    <|
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part j)
  let p : W64 := ((BitVec.setWidth 64 u.m) * (BitVec.setWidth 64 v.m))
  let n : W := (clzll p)
  (s ||| (soft32_place (soft32_high (p <<< n.toNat)) (((u.e + v.e) - 111#32) - n)))

def soft32_fma (x : W) (y : W) (z : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let j : W := (y &&& 0x7fffffff#32)
  let l : W := (z &&& 0x7fffffff#32)
  let s : W := ((x ^^^ y) &&& 0x80000000#32)
  let t : W := (z &&& 0x80000000#32)
  cond (((soft32_nan i) || (soft32_nan j)) || (soft32_nan l))
      (0x7fc00000#32)
    <|
  cond ((i == 0x7f800000#32) || (j == 0x7f800000#32))
      (cond (((i == 0#32) || (j == 0#32)) || ((l == 0x7f800000#32) && (s != t)))
        0x7fc00000#32 (s ||| 0x7f800000#32))
    <|
  cond (l == 0x7f800000#32)
      (z)
    <|
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part j)
  let w : Spart := (soft32_part l)
  let p : W64 := ((BitVec.setWidth 64 u.m) * (BitVec.setWidth 64 v.m))
  let n : W := ((clzll p) - 1#32)
  let e : W := (cond (p == 0#64) 0#32 (((u.e + v.e) + 145#32) - n))
  let f : W := (w.e + 256#32)
  let p := (p <<< n.toNat)
  let c : W64 := ((BitVec.setWidth 64 w.m) <<< 39)
  let b : Bool := (BitVec.ult e f)
  let g : W64 := (cond b c p)
  let o : W64 := (soft32_odd64 (cond b p c) (cond b (f - e) (e - f)))
  let k : W := (cond b f e)
  let less : Bool := (BitVec.ult g o)
  let r : W64 := (cond (s == t) (g + o) (cond less (o - g) (g - o)))
  let a : W := (cond ((s == t) || (b == less)) s t)
  cond (r == 0#64)
      (s &&& t)
    <|
  let n : W := (clzll r)
  (a ||| (soft32_place (soft32_high (r <<< n.toNat)) ((k - 256#32) - n)))

def soft32_div (x : W) (y : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let j : W := (y &&& 0x7fffffff#32)
  let s : W := ((x ^^^ y) &&& 0x80000000#32)
  cond (((soft32_nan i) || (soft32_nan j)) || ((i == j) && ((i == 0#32) || (i == 0x7f800000#32))))
      (0x7fc00000#32)
    <|
  cond ((i == 0x7f800000#32) || (j == 0#32))
      (s ||| 0x7f800000#32)
    <|
  cond ((i == 0#32) || (j == 0x7f800000#32))
      (s)
    <|
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part j)
  let g : W := (clz u.m)
  let l : W := (clz v.m)
  let a : W := (u.m <<< (g - 8#32).toNat)
  let d : W := (v.m <<< (l - 8#32).toNat)
  let b : Bool := (BitVec.ule d a)
  let q : W := (cond b 1#32 0#32)
  let r : W := (cond b (a - d) a)
  let (q, r) := loop (fun k (q, r) =>
      let t : W := (r <<< 1)
      let b : Bool := (BitVec.ule d t)
      let q := (cond b ((q <<< 1) + 1#32) (q <<< 1))
      let r := (cond b (t - d) t)
      (q, r)
    ) 26 (q, r)
  let m : W := ((q <<< 1) ||| (cond (r == 0#32) 0#32 1#32))
  (s ||| (soft32_place m (((u.e - g) + 130#32) - (v.e - l))))

def soft32_sqrt (x : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  cond ((soft32_nan i) || ((x != i) && (i != 0#32)))
      (0x7fc00000#32)
    <|
  cond ((i == 0#32) || (i == 0x7f800000#32))
      (x)
    <|
  let u : Spart := (soft32_part i)
  let n : W := (clz u.m)
  let e : W := ((u.e + 30#32) - n)
  let o : W := (e &&& 1#32)
  let a : W := (u.m <<< (n - o).toNat)
  let q : W := 0#32
  let r : W := 0#32
  let (q, r, a) := loop (fun k (q, r, a) =>
      let r := ((r <<< 2) ||| (a >>> 30))
      let t : W := ((q <<< 2) ||| 1#32)
      let b : Bool := (BitVec.ule t r)
      let q := (cond b ((q <<< 1) + 1#32) (q <<< 1))
      let r := (cond b (r - t) r)
      let a := (a <<< 2)
      (q, r, a)
    ) 27 (q, r, a)
  let m : W := ((q <<< 1) ||| (cond (r == 0#32) 0#32 1#32))
  (soft32_store m (((e + o) >>> 1) + 55#32))

def soft32_key (x : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  (cond (x == i) (0x80000000#32 + i) (0x80000000#32 - i))

def soft32_ordered (x : W) (y : W) : Bool :=
  (!((BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) || (BitVec.ult 0x7f800000#32 (y &&& 0x7fffffff#32))))

def soft32_lt (x : W) (y : W) : Bool := ((soft32_ordered x y) && (BitVec.ult (soft32_key x) (soft32_key y)))

def soft32_le (x : W) (y : W) : Bool := ((soft32_ordered x y) && (BitVec.ule (soft32_key x) (soft32_key y)))

def soft32_eq (x : W) (y : W) : Bool := ((soft32_ordered x y) && ((soft32_key x) == (soft32_key y)))

def soft32_rint (x : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let s : W := (x &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 i)
      (0x7fc00000#32)
    <|
  cond (BitVec.ule 0x4b000000#32 i)
      (x)
    <|
  cond (BitVec.ule i 0x3f000000#32)
      (s)
    <|
  cond (BitVec.ult i 0x3f800000#32)
      (s ||| 0x3f800000#32)
    <|
  let n : W := (150#32 - (i >>> 23))
  let q : W := (i >>> n.toNat)
  let r : W := (i - (q <<< n.toNat))
  let half : W := (1#32 <<< (n - 1#32).toNat)
  let q := (cond ((BitVec.ult half r) || ((r == half) && ((q &&& 1#32) != 0#32))) (q + 1#32) q)
  (s ||| (q <<< n.toNat))

def soft32_floor (x : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let s : W := (x &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 i)
      (0x7fc00000#32)
    <|
  cond ((BitVec.ule 0x4b000000#32 i) || (i == 0#32))
      (x)
    <|
  cond (BitVec.ult i 0x3f800000#32)
      (cond (s == 0#32) 0#32 0xbf800000#32)
    <|
  let n : W := (150#32 - (i >>> 23))
  let q : W := (i >>> n.toNat)
  let q := (cond ((s != 0#32) && ((q <<< n.toNat) != i)) (q + 1#32) q)
  (s ||| (q <<< n.toNat))

def soft32_to_i32 (x : W) : W :=
  let e : W := ((x &&& 0x7fffffff#32) >>> 23)
  let m : W := ((x &&& 0x7fffff#32) ||| 0x800000#32)
  let v : W := (cond (BitVec.ult e 150#32) (m >>> (150#32 - e).toNat) (m <<< (e - 150#32).toNat))
  (cond ((x &&& 0x80000000#32) == 0#32) v (0#32 - v))

def soft32_of_u32 (v : W) : W := (cond (v == 0#32) 0#32 (soft32_store v 157#32))

def soft32_of_i32 (v : W) : W :=
  let s : W := (v &&& 0x80000000#32)
  (s ||| (soft32_of_u32 (cond (s == 0#32) v (0#32 - v))))

end AsIf.Math64
