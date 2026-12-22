import AsIf.MathCore.C

/-! Written by `tests/oracle/lean_core.py` from `kernels/x86_64/math_core_cr.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.MathCore

def asif_df_fast2sum (a : W) (b : W) : DF :=
  let s : W := (fadd a b)
  let e : W := (fsub b (fsub s a))
  let r : DF := (DF.mk s e)
  r

def asif_df_2sum (a : W) (b : W) : DF :=
  let s : W := (fadd a b)
  let v : W := (fsub s a)
  let e : W := (fadd (fsub a (fsub s v)) (fsub b v))
  let r : DF := (DF.mk s e)
  r

def asif_df_2prod (a : W) (b : W) : DF :=
  let p : W := (fmul a b)
  let e : W := (fmaf a b (fneg p))
  let r : DF := (DF.mk p e)
  r

def asif_df_add (a : DF) (b : DF) : DF :=
  let s : DF := (asif_df_2sum a.hi b.hi)
  let t : DF := (asif_df_2sum a.lo b.lo)
  let s := { s with lo := (fadd s.lo t.hi) }
  let s := (asif_df_fast2sum s.hi s.lo)
  let s := { s with lo := (fadd s.lo t.lo) }
  (asif_df_fast2sum s.hi s.lo)

def asif_df_add_f (a : DF) (b : W) : DF :=
  let s : DF := (asif_df_2sum a.hi b)
  let s := { s with lo := (fadd s.lo a.lo) }
  (asif_df_fast2sum s.hi s.lo)

def asif_df_mul (a : DF) (b : DF) : DF :=
  let p : DF := (asif_df_2prod a.hi b.hi)
  let p := { p with lo := (fmaf a.hi b.lo (fmaf a.lo b.hi p.lo)) }
  (asif_df_fast2sum p.hi p.lo)

def asif_df_mul_f (a : DF) (b : W) : DF :=
  let p : DF := (asif_df_2prod a.hi b)
  let p := { p with lo := (fmaf a.lo b p.lo) }
  (asif_df_fast2sum p.hi p.lo)

def asif_df_div (a : DF) (b : DF) : DF :=
  let q1 : W := (fdiv a.hi b.hi)
  let p1 : DF := (asif_df_mul_f b q1)
  let r1 : DF := (asif_df_add a (DF.mk (fneg p1.hi) (fneg p1.lo)))
  let q2 : W := (fdiv r1.hi b.hi)
  let p2 : DF := (asif_df_mul_f b q2)
  let r2 : DF := (asif_df_add r1 (DF.mk (fneg p2.hi) (fneg p2.lo)))
  let q3 : W := (fdiv r2.hi b.hi)
  let s : DF := (asif_df_fast2sum q1 q2)
  (asif_df_add_f s q3)

def asif_mc_up64 (word : W) : W :=
  let a : W := (word &&& 0x7fffffff#32)
  cond (a == 0#32)
      (word)
    <|
  cond (BitVec.ule 0x800000#32 a)
      ((word + (64#32 <<< 23)))
    <|
  let shift : W := ((clz a) - 8#32)
  (((word &&& 0x80000000#32) ||| ((65#32 - shift) <<< 23)) ||| ((a <<< shift.toNat) &&& 0x7fffff#32))

def asif_mc_scale_df_pow2 (v : DF) (k : W) : W :=
  let h : W := v.hi
  let l : W := v.lo
  let (l, h) :=
    cond (BitVec.ult (h &&& 0x7fffffff#32) (l &&& 0x7fffffff#32))
      (let tmp : W := l
      let l := h
      let h := tmp
      (l, h))
      ((l, h))
  let e : W := ((h &&& 0x7fffffff#32) >>> 23)
  cond (e == 255#32)
      ((fadd v.hi v.lo))
    <|
  cond ((h &&& 0x7fffffff#32) == 0#32)
      ((h &&& l))
    <|
  let next1 := fun (h, l, v, e) =>
    let sign : W := (h &&& 0x80000000#32)
    cond (BitVec.sle (255#32 - e) k)
        ((sign ||| 0x7f800000#32))
      <|
    cond (BitVec.sle k ((-24#32) - e))
        (sign)
      <|
    let e := (e + k)
    let frac : W := (h &&& 0x7fffff#32)
    cond (BitVec.slt 0#32 e)
        (((sign ||| (e <<< 23)) ||| frac))
      <|
    let m : W := (0x800000#32 ||| frac)
    let shift : W := (1#32 - e)
    let q : W := (m >>> shift.toNat)
    let rem : W := (m - (q <<< shift.toNat))
    let mid : W := (1#32 <<< (shift - 1#32).toNat)
    let up : W := (cond ((l &&& 0x7fffffff#32) == 0#32) (q &&& 1#32) (1#32 ^^^ ((l ^^^ h) >>> 31)))
    let q :=
      cond ((BitVec.ult mid rem) || ((rem == mid) && (up != 0)))
        (let q := (q + 1#32)
        q)
        (q)
    (sign ||| q)
  cond ((BitVec.slt e 50#32) || (BitVec.ule 25#32 ((l &&& 0x7fffffff#32) >>> 23)))
      (let offset : W := 0#32
      let (offset, h, l) :=
        cond (BitVec.slt e 50#32)
          (let offset := 64#32
          let h := (asif_mc_up64 h)
          let l := (asif_mc_up64 l)
          (offset, h, l))
          (let (offset, h, l) :=
            cond (e == 254#32)
              (let offset := (-1#32)
              let h := (h - (1#32 <<< 23))
              let l := (l - (1#32 <<< 23))
              (offset, h, l))
              ((offset, h, l))
          (offset, h, l))
      let v := (asif_df_fast2sum h l)
      let h := v.hi
      cond ((h &&& 0x7fffffff#32) == 0#32)
          (v.hi)
        <|
      let l := v.lo
      let e := (((h &&& 0x7fffffff#32) >>> 23) - offset)
      next1 (h, l, v, e))
    <|
  next1 (h, l, v, e)

def ASIF_EXP2_HI : List W := [0x3f800000#32, 0x3f8164d2#32, 0x3f82cd87#32, 0x3f843a29#32,
  0x3f85aac3#32, 0x3f871f62#32, 0x3f88980f#32, 0x3f8a14d5#32, 0x3f8b95c2#32, 0x3f8d1adf#32,
  0x3f8ea43a#32, 0x3f9031dc#32, 0x3f91c3d3#32, 0x3f935a2b#32, 0x3f94f4f0#32, 0x3f96942d#32,
  0x3f9837f0#32, 0x3f99e046#32, 0x3f9b8d3a#32, 0x3f9d3eda#32, 0x3f9ef532#32, 0x3fa0b051#32,
  0x3fa27043#32, 0x3fa43516#32, 0x3fa5fed7#32, 0x3fa7cd94#32, 0x3fa9a15b#32, 0x3fab7a3a#32,
  0x3fad583f#32, 0x3faf3b79#32, 0x3fb123f6#32, 0x3fb311c4#32, 0x3fb504f3#32, 0x3fb6fd92#32,
  0x3fb8fbaf#32, 0x3fbaff5b#32, 0x3fbd08a4#32, 0x3fbf179a#32, 0x3fc12c4d#32, 0x3fc346cd#32,
  0x3fc5672a#32, 0x3fc78d75#32, 0x3fc9b9be#32, 0x3fcbec15#32, 0x3fce248c#32, 0x3fd06334#32,
  0x3fd2a81e#32, 0x3fd4f35b#32, 0x3fd744fd#32, 0x3fd99d16#32, 0x3fdbfbb8#32, 0x3fde60f5#32,
  0x3fe0ccdf#32, 0x3fe33f89#32, 0x3fe5b907#32, 0x3fe8396a#32, 0x3feac0c7#32, 0x3fed4f30#32,
  0x3fefe4ba#32, 0x3ff28177#32, 0x3ff5257d#32, 0x3ff7d0df#32, 0x3ffa83b3#32, 0x3ffd3e0c#32]

def ASIF_EXP2_LO : List W := [0x00000000#32, 0xb1c43fd0#32, 0xb34ea7a9#32, 0xb2f14c87#32,
  0x334f9891#32, 0xb352c2e6#32, 0xb37eda4b#32, 0x336a92de#32, 0xb260aba1#32, 0x3336fcb7#32,
  0xb3697465#32, 0x330628cd#32, 0x33675624#32, 0x32bc4f9c#32, 0xb32e0212#32, 0x32dc8061#32,
  0x33231b71#32, 0xb359be90#32, 0xb30c5563#32, 0xb331a601#32, 0x33412342#32, 0x31fb9715#32,
  0x30c3125a#32, 0xb323ec33#32, 0xb32c9d5e#32, 0xb3162d36#32, 0xb3162b08#32, 0xb314ad82#32,
  0xb22deaf6#32, 0xb3252deb#32, 0xb37c5aa8#32, 0x32154889#32, 0x32cfe77a#32, 0xb266b974#32,
  0x330ec5f7#32, 0xb31bd983#32, 0xb3414fe8#32, 0xb3130b1a#32, 0xb2d6663e#32, 0xb2976da2#32,
  0x320aa837#32, 0xb2dd5119#32, 0xb37323a2#32, 0xb006c6c2#32, 0x3228fc24#32, 0xb2944353#32,
  0xb35c1daa#32, 0xb3286024#32, 0xb2d4a58a#32, 0xb2f61d41#32, 0xb3504a1c#32, 0xb37b43e3#32,
  0xb21eab59#32, 0x33657d15#32, 0xb2441be6#32, 0x33207898#32, 0xb24116de#32, 0x3276cca1#32,
  0xb348464a#32, 0x32f167ff#32, 0x32292436#32, 0x336615a2#32, 0xb2923758#32, 0x31cf486c#32]

def ASIF_HARD_EXP2 : List (List W) := [[0x33b8aa3b#32, 0x3f800001#32], [0x37e338eb#32,
  0x3f80009d#32], [0x383ecb1d#32, 0x3f800109#32], [0x3a0b4316#32, 0x3f800c11#32], [0x3b429d37#32,
  0x3f804385#32], [0x3b53aa14#32, 0x3f804971#32], [0x3c02a9ad#32, 0x3f80b5a3#32], [0x3dc9abe2#32,
  0x3f890ab5#32], [0xb338aa3c#32, 0x3f7fffff#32], [0xb4fdea14#32, 0x3f7ffffb#32], [0xb5160a52#32,
  0x3f7ffff9#32], [0xb63b8cf0#32, 0x3f7fffdf#32], [0xb8d3d026#32, 0x3f7ffb69#32], [0xbcf3a937#32,
  0x3f7ac6b1#32]]

def ASIF_BLOOM1_EXP2 : W64 := 0x40040008300808d2#64

def ASIF_BLOOM2_EXP2 : W64 := 0x801000100022d610#64

def asif_exp2_df_core (x : W) : DF × W :=
  let out_k : W := default
  let kf : W := (rintf (fmul x 0x42800000#32))
  let ki : W := (toInt kf)
  let r : W := (fmaf kf (fneg 0x3c800000#32) x)
  let j : W := (ki &&& 63#32)
  let out_k := ((ki - j).sshiftRight 6)
  let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
  let p_hi_tail : W := (fmaf r 0x39218489#32 0x3aaec3ff#32)
  let p_hi_tail := (fmaf r p_hi_tail 0x3c1d955b#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul r p_hi_tail))
  let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul_f p r))
  let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul_f p r))
  let p := (asif_df_mul_f p r)
  ((asif_df_add T (asif_df_mul T p)), out_k)

def as_if_exp2f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (0x3f800000#32)
    <|
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond (BitVec.ult 0x7f800000#32 ax)
          ((fadd x x))
        <|
      (cond ((ux &&& 0x80000000#32) != 0) 0x00000000#32 x))
    <|
  cond (fle 0x43000000#32 x)
      (0x7f800000#32)
    <|
  cond (fle x (fneg 0x43160000#32))
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x33000000#32)
      ((fadd 0x3f800000#32 x))
    <|
  let next1 := fun _ =>
    let k : W := 0#32
    let (r2, k) := (asif_exp2_df_core x)
    let v : DF := r2
    (asif_mc_scale_df_pow2 v k)
  cond ((((ASIF_BLOOM1_EXP2 >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_EXP2 >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_EXP2 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_EXP2 _hi) 1#32)) none) 14
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_LOG2_INVC : List W := [0x3f800000#32, 0x3f7c0000#32, 0x3f780000#32, 0x3f750000#32,
  0x3f710000#32, 0x3f6d0000#32, 0x3f6a0000#32, 0x3f670000#32, 0x3f640000#32, 0x3f600000#32,
  0x3f5d0000#32, 0x3f5a0000#32, 0x3f580000#32, 0x3f550000#32, 0x3f520000#32, 0x3f4f0000#32,
  0x3f4d0000#32, 0x3f4a0000#32, 0x3f480000#32, 0x3f450000#32, 0x3f430000#32, 0x3f410000#32,
  0x3f3f0000#32, 0x3f3c0000#32, 0x3f3a0000#32, 0x3f380000#32, 0x3f360000#32, 0x3f340000#32,
  0x3f320000#32, 0x3f300000#32, 0x3f2e0000#32, 0x3f2c0000#32, 0x3f2b0000#32, 0x3f290000#32,
  0x3f270000#32, 0x3f250000#32, 0x3f240000#32, 0x3f220000#32, 0x3f210000#32, 0x3f1f0000#32,
  0x3f1e0000#32, 0x3f1c0000#32, 0x3f1b0000#32, 0x3f190000#32, 0x3f180000#32, 0x3f160000#32,
  0x3f150000#32, 0x3f140000#32, 0x3f120000#32, 0x3f110000#32, 0x3f100000#32, 0x3f0e0000#32,
  0x3f0d0000#32, 0x3f0c0000#32, 0x3f0b0000#32, 0x3f0a0000#32, 0x3f090000#32, 0x3f070000#32,
  0x3f060000#32, 0x3f050000#32, 0x3f040000#32, 0x3f030000#32, 0x3f020000#32, 0x3f010000#32,
  0x3f000000#32]

def ASIF_LOG2_HI : List W := [0x00000000#32, 0x3cba1f74#32, 0x3d3b9ca6#32, 0x3d81c3f8#32,
  0x3db26713#32, 0x3de3da94#32, 0x3e04bf1c#32, 0x3e17cf19#32, 0x3e2b1ee1#32, 0x3e4544c0#32,
  0x3e593012#32, 0x3e6d6117#32, 0x3e7afec5#32, 0x3e87d424#32, 0x3e924e69#32, 0x3e9cef47#32,
  0x3ea41b2f#32, 0x3eaefee8#32, 0x3eb6587b#32, 0x3ec1826d#32, 0x3ec90c00#32, 0x3ed0a979#32,
  0x3ed85b40#32, 0x3ee40cee#32, 0x3eebf360#32, 0x3ef3efb0#32, 0x3efc0257#32, 0x3f0215ea#32,
  0x3f063655#32, 0x3f0a62b0#32, 0x3f0e9b41#32, 0x3f12e050#32, 0x3f15079e#32, 0x3f195ff7#32,
  0x3f1dc58e#32, 0x3f2238b5#32, 0x3f247779#32, 0x3f28ff97#32, 0x3f2b4908#32, 0x3f2fe6e7#32,
  0x3f323b6d#32, 0x3f36efe1#32, 0x3f394fe9#32, 0x3f3e1bd5#32, 0x3f4087d3#32, 0x3f456c23#32,
  0x3f47e492#32, 0x3f4a6144#32, 0x3f4f67a8#32, 0x3f51f17a#32, 0x3f547fcc#32, 0x3f59aa2c#32,
  0x3f5c465d#32, 0x3f5ee74f#32, 0x3f618d14#32, 0x3f6437be#32, 0x3f66e75f#32, 0x3f6c55d0#32,
  0x3f6f14c7#32, 0x3f71d903#32, 0x3f74a296#32, 0x3f777197#32, 0x3f7a461a#32, 0x3f7d2036#32,
  0x3f800000#32]

def ASIF_LOG2_LO : List W := [0x00000000#32, 0x2fc3e6ab#32, 0x309d958d#32, 0xb086af2c#32,
  0x31406715#32, 0x31370f1c#32, 0x31ce6065#32, 0x31d5bfdd#32, 0x319ffacb#32, 0x31abfbd3#32,
  0x3197d534#32, 0xb1c1bbe3#32, 0x319063e3#32, 0x2f8966a2#32, 0x32313cd7#32, 0x30aacfb8#32,
  0x31d2baf3#32, 0xb261151f#32, 0x32065c8f#32, 0xb273ee03#32, 0x32124dd4#32, 0xb23d67e5#32,
  0xb230b97f#32, 0x313517f9#32, 0x322bc358#32, 0xb0d63aa6#32, 0x320d0cd0#32, 0x32b9a7ca#32,
  0x32f0c559#32, 0x32fe68b0#32, 0x3296b525#32, 0x320c77d6#32, 0x31d01c17#32, 0x31dc3b9a#32,
  0x3251f4de#32, 0x31b02099#32, 0xb259d0ce#32, 0x31c0852f#32, 0x316cda53#32, 0x319c9f77#32,
  0xb26a4cdf#32, 0x32a78fc6#32, 0x3256e0f9#32, 0xb2dd8180#32, 0xb2e409a0#32, 0x32cf369a#32,
  0x32c89ac8#32, 0xb2b6d3b2#32, 0x32bf43f1#32, 0x32ac43f6#32, 0xb2e7ef5a#32, 0x326c3a8f#32,
  0xb23aa95c#32, 0xb1cda79e#32, 0xb18bfd2e#32, 0xb2815b57#32, 0xb2dc8c67#32, 0x320b6039#32,
  0x32c0bac1#32, 0xb2b90aab#32, 0x328a7102#32, 0x31abb330#32, 0x32bd1e97#32, 0xb1b6ef08#32,
  0x00000000#32]

def ASIF_HARD_LOG2 : List (List W) := [[0x2fd54996#32, 0xc1fa1b55#32], [0x30554996#32,
  0xc1f21b55#32], [0x30d54996#32, 0xc1ea1b55#32], [0x31554996#32, 0xc1e21b55#32], [0x31d54996#32,
  0xc1da1b55#32], [0x32554996#32, 0xc1d21b55#32], [0x32d54996#32, 0xc1ca1b55#32], [0x33554996#32,
  0xc1c21b55#32], [0x33d54996#32, 0xc1ba1b55#32], [0x34554996#32, 0xc1b21b55#32], [0x34d54996#32,
  0xc1aa1b55#32], [0x35554996#32, 0xc1a21b55#32], [0x35d54996#32, 0xc19a1b55#32], [0x36554996#32,
  0xc1921b55#32], [0x36d54996#32, 0xc18a1b55#32], [0x37554996#32, 0xc1821b55#32], [0x37ffc006#32,
  0xc17005c5#32], [0x387fc006#32, 0xc16005c5#32], [0x38ffc006#32, 0xc15005c5#32], [0x397fc006#32,
  0xc14005c5#32], [0x39ffc006#32, 0xc13005c5#32], [0x3a7fc006#32, 0xc12005c5#32], [0x3affc006#32,
  0xc11005c5#32], [0x3b7fc006#32, 0xc10005c5#32], [0x3f7e3274#32, 0xbc270e8b#32], [0x43ffc006#32,
  0x410ffa3b#32], [0x447fc006#32, 0x411ffa3b#32], [0x44ffc006#32, 0x412ffa3b#32], [0x457fc006#32,
  0x413ffa3b#32], [0x45ffc006#32, 0x414ffa3b#32], [0x467fc006#32, 0x415ffa3b#32], [0x46ffc006#32,
  0x416ffa3b#32], [0x477fc006#32, 0x417ffa3b#32], [0x47d54996#32, 0x4185e4ab#32], [0x48554996#32,
  0x418de4ab#32], [0x48d54996#32, 0x4195e4ab#32], [0x49554996#32, 0x419de4ab#32], [0x49d54996#32,
  0x41a5e4ab#32], [0x4a554996#32, 0x41ade4ab#32], [0x4ad54996#32, 0x41b5e4ab#32], [0x4b554996#32,
  0x41bde4ab#32], [0x4bd54996#32, 0x41c5e4ab#32], [0x4c554996#32, 0x41cde4ab#32], [0x4cd54996#32,
  0x41d5e4ab#32], [0x4d554996#32, 0x41dde4ab#32], [0x4dd54996#32, 0x41e5e4ab#32], [0x4e554996#32,
  0x41ede4ab#32], [0x4ed54996#32, 0x41f5e4ab#32], [0x4f554996#32, 0x41fde4ab#32]]

def ASIF_BLOOM1_LOG2 : List W64 := [0x9001040031a00208#64, 0x860008d001040028#64,
  0x0438008200045800#64, 0x085120022c004340#64]

def ASIF_BLOOM2_LOG2 : List W64 := [0x2a808000020aa0ac#64, 0x1105602000004048#64,
  0x0206415415000010#64, 0x040080882b055010#64]

def as_if_log2f_cr (x : W) : W :=
  let ux : W := x
  cond ((ux &&& 0x7fffffff#32) == 0#32)
      (0xff800000#32)
    <|
  cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32))
      ((fadd x x))
    <|
  cond ((ux &&& 0x80000000#32) != 0)
      (0x7fc00000#32)
    <|
  cond (ux == 0x7f800000#32)
      (x)
    <|
  let next1 := fun _ =>
    let e : W := ((ux >>> 23) - 127#32)
    let (ux, e) :=
      cond (BitVec.ult ux 0x800000#32)
        (let lz : W := ((clz ux) - 8#32)
        let ux := ((127#32 <<< 23) ||| ((ux <<< lz.toNat) &&& 0x7fffff#32))
        let e := ((-126#32) - lz)
        (ux, e))
        ((ux, e))
    let mant : W := (ux &&& 0x7fffff#32)
    cond (mant == 0#32)
        ((ofInt e))
      <|
    let m : W := (0x3f800000#32 ||| mant)
    let j : W := ((mant + 0x10000#32) >>> 17)
    let invc : W := (at1 ASIF_LOG2_INVC j)
    let prod : DF := (asif_df_2prod m invc)
    let z : DF := (asif_df_add_f prod (fneg 0x3f800000#32))
    let zh : W := z.hi
    let p_tail : W := (fmaf zh 0x3e530bb1#32 0xbe76384f#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3e93bb63#32 0xb2710640#32) (fmul zh p_tail))
    let p := (asif_df_add (DF.mk 0xbeb8aa3b#32 0xb1a57060#32) (asif_df_mul p z))
    let p := (asif_df_add (DF.mk 0x3ef6384f#32 0xb1717f01#32) (asif_df_mul p z))
    let p := (asif_df_add (DF.mk 0xbf38aa3b#32 0xb2257060#32) (asif_df_mul p z))
    let p := (asif_df_add (DF.mk 0x3fb8aa3b#32 0x32a57060#32) (asif_df_mul p z))
    let p := (asif_df_mul p z)
    let L : DF := (DF.mk (at1 ASIF_LOG2_HI j) (at1 ASIF_LOG2_LO j))
    let frac : DF := (asif_df_add L p)
    let sum : DF := (asif_df_add_f frac (ofInt e))
    (fadd sum.hi sum.lo)
  cond (((((at64 ASIF_BLOOM1_LOG2 ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_LOG2 ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOG2 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOG2 _hi) 1#32)) none) 49
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_TWO_OVER_PI_WORDS : List W := [0x00000000#32, 0xa2f9836e#32, 0x4e441529#32, 0xfc2757d1#32,
  0xf534ddc0#32, 0xdb629599#32, 0x3c439041#32, 0xfe5163ab#32, 0xdebbc561#32, 0xb7246e25#32]

def ASIF_SIN64_HI : List W := [0x00000000#32, 0x3d48fb30#32, 0x3dc8bd36#32, 0x3e164083#32,
  0x3e47c5c2#32, 0x3e78cfcc#32, 0x3e94a031#32, 0x3eac7cd4#32, 0x3ec3ef15#32, 0x3edae880#32,
  0x3ef15aea#32, 0x3f039c3d#32, 0x3f0e39da#32, 0x3f187fc0#32, 0x3f226799#32, 0x3f2beb4a#32,
  0x3f3504f3#32, 0x3f3daef9#32, 0x3f45e403#32, 0x3f4d9f02#32, 0x3f54db31#32, 0x3f5b941a#32,
  0x3f61c598#32, 0x3f676bd8#32, 0x3f6c835e#32, 0x3f710908#32, 0x3f74fa0b#32, 0x3f7853f8#32,
  0x3f7b14be#32, 0x3f7d3aac#32, 0x3f7ec46d#32, 0x3f7fb10f#32, 0x3f800000#32]

def ASIF_SIN64_LO : List W := [0x00000000#32, 0xb0ef227f#32, 0xb07592f5#32, 0x31e8e614#32,
  0xb0e5967d#32, 0xb11bd41d#32, 0x326d59f0#32, 0xb2254e02#32, 0x31d5d52c#32, 0x321e15cc#32,
  0xb1ff2139#32, 0xb25ba002#32, 0xb24a32e7#32, 0xb1c7a3f3#32, 0x322123bb#32, 0xb2b73136#32,
  0x324fe77a#32, 0x319aabec#32, 0x32b15174#32, 0x327e70e8#32, 0x3290ea1a#32, 0x32232dc8#32,
  0xb2e7f425#32, 0xb2bc3389#32, 0x32f328d4#32, 0x321ed0dd#32, 0xb2939d22#32, 0xb20db9e5#32,
  0x32ff75cb#32, 0xb0f75ae9#32, 0x31f44949#32, 0x31de5b5f#32, 0x80000000#32]

def ASIF_COS64_HI : List W := [0x3f800000#32, 0x3f7fb10f#32, 0x3f7ec46d#32, 0x3f7d3aac#32,
  0x3f7b14be#32, 0x3f7853f8#32, 0x3f74fa0b#32, 0x3f710908#32, 0x3f6c835e#32, 0x3f676bd8#32,
  0x3f61c598#32, 0x3f5b941a#32, 0x3f54db31#32, 0x3f4d9f02#32, 0x3f45e403#32, 0x3f3daef9#32,
  0x3f3504f3#32, 0x3f2beb4a#32, 0x3f226799#32, 0x3f187fc0#32, 0x3f0e39da#32, 0x3f039c3d#32,
  0x3ef15aea#32, 0x3edae880#32, 0x3ec3ef15#32, 0x3eac7cd4#32, 0x3e94a031#32, 0x3e78cfcc#32,
  0x3e47c5c2#32, 0x3e164083#32, 0x3dc8bd36#32, 0x3d48fb30#32, 0x80000000#32]

def ASIF_COS64_LO : List W := [0x00000000#32, 0x31de5b5f#32, 0x31f44949#32, 0xb0f75ae9#32,
  0x32ff75cb#32, 0xb20db9e5#32, 0xb2939d22#32, 0x321ed0dd#32, 0x32f328d4#32, 0xb2bc3389#32,
  0xb2e7f425#32, 0x32232dc8#32, 0x3290ea1a#32, 0x327e70e8#32, 0x32b15174#32, 0x319aabec#32,
  0x324fe77a#32, 0xb2b73136#32, 0x322123bb#32, 0xb1c7a3f3#32, 0xb24a32e7#32, 0xb25ba002#32,
  0xb1ff2139#32, 0x321e15cc#32, 0x31d5d52c#32, 0xb2254e02#32, 0x326d59f0#32, 0xb11bd41d#32,
  0xb0e5967d#32, 0x31e8e614#32, 0xb07592f5#32, 0xb0ef227f#32, 0x80000000#32]

def ASIF_HARD_SIN : List (List W) := [[0x3a852018#32, 0x3a852017#32], [0x3dcf5597#32,
  0x3dcefaf9#32], [0x3ef3830f#32, 0x3eea6f45#32], [0x3fa0fa4e#32, 0x3f738cb1#32], [0x42d44528#32,
  0xbf20c9a7#32], [0x4605b1c7#32, 0xbf7343e3#32], [0x46199998#32, 0xbeb1fa5d#32], [0x47b6f08f#32,
  0x3f7ea48f#32], [0x4967cb9b#32, 0x3ec9df85#32], [0x4a987933#32, 0xbf70f319#32], [0x4df947f3#32,
  0xbf1f1f91#32], [0x4f45dcab#32, 0x3f3539dd#32], [0x4fb56937#32, 0xbf7ffcb7#32], [0x509b1e93#32,
  0xbedfccf9#32], [0x55a209a0#32, 0x3f1770a1#32], [0x55cafb2a#32, 0xbf7e7a17#32], [0x55da572e#32,
  0x3d9ed773#32], [0x59c871da#32, 0x3f4e12f9#32], [0x5af484be#32, 0xbf60d313#32], [0x5cdaa4f7#32,
  0x3f7108db#32], [0x60c7295d#32, 0xbdf2fc63#32], [0x616d8730#32, 0x3f67ef01#32], [0x61dfc847#32,
  0xbf0094df#32], [0x6201be80#32, 0x3d9d0aa3#32], [0x6446cec0#32, 0xbf6995bd#32], [0x653cee8f#32,
  0x3f30df39#32], [0x6652a0dc#32, 0x3f388139#32], [0x67a8ecf0#32, 0xbf69a8f9#32], [0x67a9242b#32,
  0xbf7fab81#32], [0x6a3f60ff#32, 0xbf79ee5f#32], [0x6d734599#32, 0xbf5b5135#32], [0x6dcea82e#32,
  0x3f40f5e1#32], [0x6e649053#32, 0xbedf21a7#32], [0x729085ef#32, 0xbf348b3d#32], [0x73243f06#32,
  0x3e943a84#32], [0x7400c9ec#32, 0x3f063923#32], [0x774b032f#32, 0xbf02e931#32], [0x7970a79d#32,
  0x3f4207c3#32], [0x7a817b08#32, 0x3e1b493e#32], [0x7bcebcdd#32, 0xbe26a9af#32], [0x7c44fbdc#32,
  0x3f59e9c1#32], [0x7c5d6b82#32, 0x3ea0ddcf#32], [0x7f2a2ca7#32, 0x3efdc03d#32], [0x7f58cad9#32,
  0xbf315ecf#32]]

def ASIF_BLOOM1_SIN : List W64 := [0x41000910c0a00200#64, 0x0200488101224420#64,
  0x0080400930000c68#64, 0xb000200000083080#64]

def ASIF_BLOOM2_SIN : List W64 := [0x5100400003990208#64, 0x00ea409000940000#64,
  0x0046140050204060#64, 0x0001320840004000#64]

def ASIF_HARD_COS : List (List W) := [[0x3a0f1bbd#32, 0x3f7ffffd#32], [0x3a544395#32,
  0x3f7ffffb#32], [0x3b434e12#32, 0x3f7fffb5#32], [0x3faa2672#32, 0x3e74e5b3#32], [0x4010a4bf#32,
  0xbf22cea3#32], [0x4215bfe0#32, 0x3f774807#32], [0x42378db8#32, 0xbea87a07#32], [0x424790ce#32,
  0x3f6e4c01#32], [0x46ec2f8d#32, 0xbf794cdd#32], [0x4b511330#32, 0x3f0effc7#32], [0x4c46d929#32,
  0xbd293d05#32], [0x4e5b65ff#32, 0xbf62075d#32], [0x5027962c#32, 0x3f19e651#32], [0x52d9d3fe#32,
  0xbf5e187b#32], [0x52f88494#32, 0x3f5c5971#32], [0x53f91a52#32, 0xbe66756d#32], [0x543f6e04#32,
  0x3f0f0187#32], [0x5922aa80#32, 0x3f08aebf#32], [0x59ed0bd3#32, 0xbf7b5771#32], [0x5a1a3626#32,
  0xbf5fdc79#32], [0x5a8c921b#32, 0x3f5ea913#32], [0x5b23d967#32, 0xbef9727d#32], [0x5bae7209#32,
  0xbe11d727#32], [0x5d173a7d#32, 0xbf7ff3bf#32], [0x5da7ab87#32, 0xbf73e8cb#32], [0x5df96a14#32,
  0x3f37deef#32], [0x5f18b878#32, 0x3f7f14bb#32], [0x6115cb11#32, 0x3f78142f#32], [0x647a941f#32,
  0x3f60eed7#32], [0x64933b14#32, 0x3d4bf754#32], [0x6598fdb5#32, 0xbf3d75bd#32], [0x6978e912#32,
  0xbd769ca5#32], [0x699f1bf1#32, 0xbf6de4e7#32], [0x69b7b0b9#32, 0xbf6b9c0b#32], [0x71874a79#32,
  0xbf45a449#32], [0x731b0e98#32, 0xbe1089c5#32], [0x7343aee0#32, 0x3efb655b#32], [0x75da4c95#32,
  0x3f7aeabb#32], [0x7908cd73#32, 0x3f798bb5#32], [0x79f953b7#32, 0x3f6a411b#32], [0x7a38ab34#32,
  0x3f7b3195#32], [0x7c75f2a4#32, 0xbe61ec6f#32], [0x7d378aef#32, 0x3d98150f#32], [0x7db91687#32,
  0x3edfe26d#32], [0x7dbeb31d#32, 0xbf4fbafd#32], [0x7e82fea4#32, 0xbe0d7da7#32]]

def ASIF_BLOOM1_COS : List W64 := [0x1000a4525411d000#64, 0x0013000020250002#64,
  0x0000192800023802#64, 0x4a2002b000000060#64]

def ASIF_BLOOM2_COS : List W64 := [0x01040000a804048a#64, 0x11484a08c01a0800#64,
  0x0000000880001010#64, 0x0600822142a80c00#64]

def asif_mc_payne_hanek (x : W) : W × DF :=
  let out_r : DF := default
  let ux : W := x
  let sign : W := (ux >>> 31)
  let e : W := ((((ux >>> 23) &&& 255#32) - 127#32) - 23#32)
  let m : W := ((ux &&& 0x7fffff#32) ||| 0x800000#32)
  let b_idx : W := (e + 30#32)
  let wi : W := (b_idx.sshiftRight 5)
  let bs : W := (b_idx &&& 31#32)
  let w : List W := [0#32, 0#32, 0#32, 0#32, 0#32]
  let w := loop (fun k w =>
      let i : W := BitVec.ofNat 32 k
      let w := put w i (cond (BitVec.slt (wi + i) 10#32) (at1 ASIF_TWO_OVER_PI_WORDS (wi + i)) 0#32)
      w
    ) 5 w
  let p : List W := List.replicate 4 0
  let p := loop (fun k p =>
      let i : W := BitVec.ofNat 32 k
      let p := put p i (cond (bs == 0#32) (at1 w i) (((at1 w i) <<< bs.toNat) ||| ((at1 w (i + 1#32)) >>> (32#32 - bs).toNat)))
      p
    ) 4 p
  let carry : W64 := (BitVec.signExtend 64 0#32)
  let acc : List W := List.replicate 5 0
  let (acc, carry) := loop (fun k (acc, carry) =>
      let i : W := 3#32 - BitVec.ofNat 32 k
      let prod : W64 := (((BitVec.setWidth 64 (at1 p i)) * (BitVec.setWidth 64 m)) + carry)
      let acc := put acc (i + 1#32) (BitVec.setWidth 32 prod)
      let carry := (prod >>> 32)
      (acc, carry)
    ) 4 (acc, carry)
  let acc := put acc 0#32 (BitVec.setWidth 32 carry)
  let q : W := (((at1 acc 1#32) >>> 30) &&& 3#32)
  let frac64 : W64 := ((((BitVec.setWidth 64 ((at1 acc 1#32) &&& 0x3fffffff#32)) <<< 34) ||| ((BitVec.setWidth 64 (at1 acc 2#32)) <<< 2)) ||| (BitVec.setWidth 64 ((at1 acc 3#32) >>> 30)))
  let neg_r : W := 0#32
  let (q, frac64, neg_r) :=
    cond ((frac64 >>> 63) != 0)
      (let q := ((q + 1#32) &&& 3#32)
      let frac64 := ((~~~frac64) + 1#64)
      let neg_r := 1#32
      (q, frac64, neg_r))
      ((q, frac64, neg_r))
  let (q, neg_r) :=
    cond (sign != 0)
      (let q := ((4#32 - q) &&& 3#32)
      let neg_r := (neg_r ^^^ 1#32)
      (q, neg_r))
      ((q, neg_r))
  let fhi_u : W := (BitVec.setWidth 32 (frac64 >>> 32))
  let flo_u : W := (BitVec.setWidth 32 frac64)
  let a0 : W := (fmul (ofUInt (fhi_u >>> 16)) 0x37800000#32)
  let a1 : W := (fmul (ofUInt (fhi_u &&& 0xffff#32)) 0x2f800000#32)
  let a2 : W := (fmul (ofUInt (flo_u >>> 16)) 0x27800000#32)
  let a3 : W := (fmul (ofUInt (flo_u &&& 0xffff#32)) 0x1f800000#32)
  let fdf : DF := (asif_df_add (asif_df_fast2sum a0 a1) (asif_df_fast2sum a2 a3))
  let fdf :=
    cond (neg_r != 0)
      (let fdf := { fdf with hi := (fneg fdf.hi) }
      let fdf := { fdf with lo := (fneg fdf.lo) }
      fdf)
      (fdf)
  let pio2 : DF := (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)
  let r : DF := (asif_df_mul fdf pio2)
  let out_r := (asif_df_add_f r (fmul fdf.hi 0xa6f72ced#32))
  (q, out_r)

def asif_mc_trig_reduce (x : W) : W × DF :=
  let out_r : DF := default
  let ax : W := (x &&& 0x7fffffff#32)
  cond (BitVec.ult ax 0x3f490fdb#32)
      (let out_r := { out_r with hi := x }
      let out_r := { out_r with lo := 0x00000000#32 }
      (0#32, out_r))
    <|
  cond (BitVec.ule 0x47000000#32 ax)
      (let (r1, out_r) := (asif_mc_payne_hanek x)
      (r1, out_r))
    <|
  let kf : W := (rintf (fmul x 0x3f22f983#32))
  let ki : W := (toInt kf)
  let p0 : DF := (asif_df_2prod (fneg kf) 0x3fc90fdb#32)
  let p1 : DF := (asif_df_2prod (fneg kf) 0xb33bbd2e#32)
  let p2 : W := (fmul (fneg kf) 0xa6f72ced#32)
  let r : DF := (asif_df_add_f p0 x)
  let r := (asif_df_add r p1)
  let r := (asif_df_add_f r p2)
  let out_r := r
  ((ki &&& 3#32), out_r)

def asif_mc_sincos_reduced (r : DF) : DF × DF :=
  let out_s : DF := default
  let out_c : DF := default
  let jf : W := (rintf (fmul r.hi 0x41a2f983#32))
  let j : W := (toInt jf)
  let neg_j : W := 0#32
  let (j, neg_j) :=
    cond (BitVec.slt j 0#32)
      (let j := (-j)
      let neg_j := 1#32
      (j, neg_j))
      ((j, neg_j))
  let j :=
    cond (BitVec.slt 32#32 j)
      (let j := 32#32
      j)
      (j)
  let jstep : DF := (asif_df_mul_f (DF.mk 0x3d490fdb#32 0xb0bbbd2e#32) (fneg jf))
  let d : DF := (asif_df_add r jstep)
  let d2 : DF := (asif_df_mul d d)
  let sp : DF := (asif_df_add_f (DF.mk 0x3c088889#32 0xafeeeeef#32) (fmul d2.hi 0xb9500d01#32))
  let sp := (asif_df_add (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (asif_df_mul sp d2))
  let sd : DF := (asif_df_add d (asif_df_mul (asif_df_mul d d2) sp))
  let cp : DF := (asif_df_add_f (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (fmul d2.hi 0xbab60b61#32))
  let cp := (asif_df_add (DF.mk 0xbf000000#32 0#32) (asif_df_mul cp d2))
  let cd : DF := (asif_df_add (DF.mk 0x3f800000#32 0x00000000#32) (asif_df_mul d2 cp))
  let sj : DF := (DF.mk (at1 ASIF_SIN64_HI j) (at1 ASIF_SIN64_LO j))
  let cj : DF := (DF.mk (at1 ASIF_COS64_HI j) (at1 ASIF_COS64_LO j))
  let sj :=
    cond (neg_j != 0)
      (let sj := { sj with hi := (fneg sj.hi) }
      let sj := { sj with lo := (fneg sj.lo) }
      sj)
      (sj)
  let out_s := (asif_df_add (asif_df_mul sj cd) (asif_df_mul cj sd))
  let out_c := (asif_df_add (asif_df_mul cj cd) (asif_df_mul (DF.mk (fneg sj.hi) (fneg sj.lo)) sd))
  (out_s, out_c)

def as_if_sinf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      ((fsub x x))
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (x)
    <|
  let next1 := fun _ =>
    let r : DF := default
    let sv : DF := default
    let cv : DF := default
    let (r2, r) := (asif_mc_trig_reduce ax)
    let q : W := r2
    let (sv, cv) := (asif_mc_sincos_reduced r)
    let res : DF := (cond ((q &&& 1#32) != 0) cv sv)
    let v : W := (fadd res.hi res.lo)
    let v :=
      cond ((q &&& 2#32) != 0)
        (let v := (fneg v)
        v)
        (v)
    (v ^^^ sign)
  cond (((((at64 ASIF_BLOOM1_SIN ((ax * 0x9e3779b1#32) >>> 30)) >>> (((ax * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_SIN ((ax * 0x85ebca6b#32) >>> 30)) >>> (((ax * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_SIN _hi) 0#32)) (some (sign ^^^ (at1 (at2 ASIF_HARD_SIN _hi) 1#32))) none) 44
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_cosf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      ((fsub x x))
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (0x3f800000#32)
    <|
  let next1 := fun _ =>
    let r : DF := default
    let sv : DF := default
    let cv : DF := default
    let (r2, r) := (asif_mc_trig_reduce ax)
    let q : W := r2
    let (sv, cv) := (asif_mc_sincos_reduced r)
    let res : DF := (cond ((q &&& 1#32) != 0) sv cv)
    let v : W := (fadd res.hi res.lo)
    (cond ((q == 1#32) || (q == 2#32)) (fneg v) v)
  cond (((((at64 ASIF_BLOOM1_COS ((ax * 0x9e3779b1#32) >>> 30)) >>> (((ax * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_COS ((ax * 0x85ebca6b#32) >>> 30)) >>> (((ax * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_COS _hi) 0#32)) (some (at1 (at2 ASIF_HARD_COS _hi) 1#32)) none) 46
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_sincosf_cr (x : W) : W × W :=
  let out_s : W := default
  let out_c : W := default
  let out_s := (as_if_sinf_cr x)
  let out_c := (as_if_cosf_cr x)
  (out_s, out_c)

def ASIF_HARD_TANH : List (List W) := [[0x3ac37de2#32, 0x3ac37dd9#32]]

def ASIF_BLOOM1_TANH : W64 := 0x0000000800000000#64

def ASIF_BLOOM2_TANH : W64 := 0x0004000000000000#64

def as_if_tanhf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ule 0x41102cb4#32 ax)
      ((sign ||| 0x3f800000#32))
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (x)
    <|
  let next1 := fun _ =>
    let fx : W := ax
    let out_mag : W := default
    let out_mag :=
      cond (BitVec.ult ax 0x3e000000#32)
        (let xdf : DF := (DF.mk fx 0x00000000#32)
        let x2 : DF := (asif_df_2prod fx fx)
        let x2h : W := x2.hi
        let pt : W := (fmaf x2h 0xbabed1b2#32 0x3b6b69e8#32)
        let pt := (fmaf x2h pt 0xbc11371b#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3cb327a4#32 0x3002c110#32) (fmul x2h pt))
        let p := (asif_df_add (DF.mk 0xbd5d0dd1#32 0x300bc8bd#32) (asif_df_mul p x2))
        let p := (asif_df_add (DF.mk 0x3e088889#32 0xb1eeeeef#32) (asif_df_mul p x2))
        let p := (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p x2))
        let res : DF := (asif_df_add xdf (asif_df_mul (asif_df_mul xdf x2) p))
        let out_mag := (fadd res.hi res.lo)
        out_mag)
        (let t : DF := (asif_df_mul_f (DF.mk 0x4038aa3b#32 0x33257060#32) fx)
        let kf : W := (rintf (fmul t.hi 0x42800000#32))
        let ki : W := (toInt kf)
        let r : DF := (asif_df_add_f t (fmul (fneg kf) 0x3c800000#32))
        let j : W := (ki &&& 63#32)
        let k : W := ((ki - j).sshiftRight 6)
        let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
        let rh : W := r.hi
        let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
        let pt := (fmaf rh pt 0x3c1d955b#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
        let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
        let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
        let p := (asif_df_mul p r)
        let e2 : DF := (asif_df_add T (asif_df_mul T p))
        let sc : W := ((k + 127#32) <<< 23)
        let e2 := { e2 with hi := (fmul e2.hi sc) }
        let e2 := { e2 with lo := (fmul e2.lo sc) }
        let num : DF := (asif_df_add_f e2 (fneg 0x3f800000#32))
        let den : DF := (asif_df_add_f e2 0x3f800000#32)
        let q : DF := (asif_df_div num den)
        let out_mag := (fadd q.hi q.lo)
        out_mag)
    (sign ||| out_mag)
  cond ((((ASIF_BLOOM1_TANH >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_TANH >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_TANH _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_TANH _hi) 1#32))) none) 1
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_ERF0_HI : List W := [0x3f906ebb#32, 0xbec093a3#32, 0x3de71791#32, 0xbcdc1672#32,
  0x3bab2de7#32, 0xba6016da#32, 0x38fcd193#32, 0xb77a692e#32, 0x35dcf365#32, 0xb42fba17#32,
  0x327e62b9#32]

def ASIF_ERF0_LO : List W := [0xb37bd649#32, 0xb230379e#32, 0xb0bf7a84#32, 0x306d774b#32,
  0xaf7195ac#32, 0xa90170b1#32, 0x2c79b89b#32, 0xa9f830bb#32, 0xa80e6b97#32, 0xa7c43e72#32,
  0x23449838#32]

def ASIF_ERF_SEG_M : List W := [0x3f400000#32, 0x3fa00000#32, 0x3fe00000#32, 0x40100000#32,
  0x40300000#32, 0x40500000#32, 0x40700000#32]

def ASIF_ERF_SEG_HI : List (List W) := [[0x3f360e4c#32, 0x3f249721#32, 0xbef6e2b2#32, 0x3cdb742d#32,
  0x3e1a4daf#32, 0xbd5a150c#32, 0xbcdc23d4#32, 0x3c97056c#32, 0x3b16f057#32, 0xbb81ffed#32,
  0x392eb1de#32, 0x3a1fe43b#32], [0x3f6c432f#32, 0x3e723298#32, 0xbe975f9f#32, 0x3e2b8e81#32,
  0xbbc9d4d3#32, 0xbd4140e7#32, 0x3cae7ff6#32, 0x3b6da249#32, 0xbbbaadb5#32, 0x3a65e0a5#32,
  0x3a4d67cc#32, 0xb9a46e89#32], [0x3f7c9684#32, 0x3d582a98#32, 0xbdbd2545#32, 0x3db8a462#32,
  0xbd4506d3#32, 0x3bd9112c#32, 0x3c12d9dc#32, 0xbbc6888d#32, 0x3a3f24ca#32, 0x3a6a76c1#32,
  0xb9e16e7a#32, 0xb711e8ac#32], [0x3f7fa024#32, 0x3bea0a1d#32, 0xbc83a5b0#32, 0x3cb1f7b1#32,
  0xbc9c54c2#32, 0x3c2e9d8c#32, 0xbb3e572f#32, 0xba2fc195#32, 0x3a830b3f#32, 0xb9c1a6d0#32,
  0xb7833f1f#32, 0x388808f5#32], [0x3f7ff968#32, 0x3a19b066#32, 0xbad3528d#32, 0x3b34e7a3#32,
  0xbb558614#32, 0x3b349acb#32, 0xbad93ab2#32, 0x3a295b27#32, 0xb8baa326#32, 0xb89570a4#32,
  0x3865bf95#32, 0xb780ae30#32], [0x3f7fffb8#32, 0x37f4daf4#32, 0xb8c6f1e7#32, 0x394d5245#32,
  0xb9963eb0#32, 0x39a48527#32, 0xb98a2a17#32, 0x39323fa9#32, 0xb8ab47b8#32, 0x37d970cb#32,
  0xb60452f2#32, 0xb647051d#32], [0x3f7ffffe#32, 0x356c9b8f#32, 0xb65dd1d6#32, 0x3705b53e#32,
  0xb76837ac#32, 0x379a1b5f#32, 0xb7a1abee#32, 0x378886e4#32, 0xb73aaea5#32, 0x36cd01a0#32,
  0xb62fc6c4#32, 0x354d2979#32]]

def ASIF_ERF_SEG_LO : List (List W) := [[0xb2a62f18#32, 0x32d78d2e#32, 0xb186c5a3#32, 0xb06148ae#32,
  0x31c00fc7#32, 0xb0218835#32, 0xafc6c5b9#32, 0x305c7492#32, 0xae84a8b6#32, 0xaeb58ae9#32,
  0x2c0cdb7b#32, 0x2de50be4#32], [0xb24ea83e#32, 0xb1246931#32, 0x314d6408#32, 0xb0e8a9db#32,
  0xae9a0215#32, 0xafe8ee96#32, 0xb03c51b0#32, 0x2e1d1388#32, 0x2f0258f7#32, 0x2d9e4168#32,
  0x2d61d3a3#32, 0x2bc60751#32], [0xb28072aa#32, 0x2fc88417#32, 0xb02ed38c#32, 0xb02a379e#32,
  0x3082a2a5#32, 0x2ea5c706#32, 0xaff1b7eb#32, 0xaf69194c#32, 0x2dd579d8#32, 0x2d527cbf#32,
  0x2d47fe75#32, 0xaab88684#32], [0xb29fce64#32, 0x2f1dfe99#32, 0xb079133c#32, 0xaebefa0c#32,
  0x307e6e03#32, 0xaefc0878#32, 0xae429fdd#32, 0x2d956de8#32, 0x2dcc333c#32, 0x2d46b831#32,
  0xaa25e171#32, 0x2c692ea1#32], [0xb21f7585#32, 0x2dd23d87#32, 0x2dbd78bd#32, 0x2e5a015d#32,
  0x2ed63e8a#32, 0xad74b916#32, 0xae7f60b2#32, 0xad1b4f4c#32, 0xac7a62e4#32, 0x2bfd33e6#32,
  0xab3a0f9e#32, 0xab375744#32], [0xb2413035#32, 0x2b500e07#32, 0x2c5b73bc#32, 0xab66b7d6#32,
  0x2c77fc27#32, 0xad21eb8b#32, 0x2d7fd298#32, 0x2c982c32#32, 0x2c429dff#32, 0xab6954b1#32,
  0x28a333c6#32, 0x2905961d#32], [0x31bc5c79#32, 0x27bfef27#32, 0xa92658a1#32, 0xaaf20666#32,
  0x2ac19635#32, 0xab76b526#32, 0xaa529394#32, 0x2b07e65f#32, 0x2a2c4364#32, 0x2a06f84b#32,
  0xa9851f41#32, 0x28667752#32]]

def ASIF_HARD_ERF : List (List W) := [[0x36aea466#32, 0x36c51007#32], [0x370cc9df#32,
  0x371edce5#32], [0x39c0057d#32, 0x39d8ac49#32], [0x3aa60e18#32, 0x3abb5f7a#32], [0x3f043a75#32,
  0x3f08eed3#32]]

def ASIF_BLOOM1_ERF : W64 := 0x0100010000200082#64

def ASIF_BLOOM2_ERF : W64 := 0x1000011000020080#64

def as_if_erff_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ule 0x407b3878#32 ax)
      ((sign ||| 0x3f800000#32))
    <|
  let next1 := fun _ =>
    let fx : W := ax
    let out_mag : W := default
    let next2 := fun out_mag =>
      (sign ||| out_mag)
    cond (BitVec.ult ax 0x3f000000#32)
        (cond (BitVec.ult ax 0x33000000#32)
            (let k_shift : W := default
            let sx : W := default
            let (sx, k_shift) :=
              cond (BitVec.ult ax 0x800000#32)
                (let lz : W := ((clz ax) - 8#32)
                let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
                let k_shift := ((-126#32) - lz)
                (sx, k_shift))
                (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
                let k_shift := ((ax >>> 23) - 127#32)
                (sx, k_shift))
            let p : DF := (asif_df_mul_f (DF.mk (at1 ASIF_ERF0_HI 0#32) (at1 ASIF_ERF0_LO 0#32)) sx)
            (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
          <|
        let x2 : DF := (asif_df_2prod fx fx)
        let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
        let p := loop (fun k p =>
            let i : W := 9#32 - BitVec.ofNat 32 k
            let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p x2))
            p
          ) 10 p
        let res : DF := (asif_df_mul_f p fx)
        let out_mag := (fadd res.hi res.lo)
        next2 out_mag)
      <|
    let seg : W := ((toInt (fmul fx 0x40000000#32)) - 1#32)
    let seg :=
      cond (BitVec.slt seg 0#32)
        (let seg := 0#32
        seg)
        (seg)
    let seg :=
      cond (BitVec.slt 6#32 seg)
        (let seg := 6#32
        seg)
        (seg)
    let u : W := (fsub fx (at1 ASIF_ERF_SEG_M seg))
    let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
    let p := loop (fun k p =>
        let i : W := 10#32 - BitVec.ofNat 32 k
        let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul_f p u))
        p
      ) 11 p
    let out_mag := (fadd p.hi p.lo)
    next2 out_mag
  cond ((((ASIF_BLOOM1_ERF >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ERF >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_ERF _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_ERF _hi) 1#32))) none) 5
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SIGMOID : List (List W) := [[0x3e8dffaf#32, 0x3f11a30f#32], [0xbda363f4#32,
  0x3ef5cb23#32], [0xbf1964d0#32, 0x3eb584b1#32], [0xc156defc#32, 0x35c5759a#32], [0xc233e0f0#32,
  0x1f0b578e#32], [0xc236e4b4#32, 0x1e832866#32], [0xc27d58d9#32, 0x11c550d9#32], [0xc29749e5#32,
  0x08e9aaa0#32], [0xc2abb454#32, 0x018d2f96#32], [0xc2ac0052#32, 0x01736c63#32], [0xc2b27dd9#32,
  0x0012f7ef#32], [0xc2b2e798#32, 0x000f6dce#32]]

def ASIF_BLOOM1_SIGMOID : W64 := 0x1000801024298c00#64

def ASIF_BLOOM2_SIGMOID : W64 := 0x50102003c0020082#64

def asif_mc_rto_add3 (hi : W) (lo : W) (corr : W) : W :=
  let t : DF := (asif_df_2sum lo corr)
  let t :=
    cond (!(feq t.lo 0x00000000#32))
      (let ut : W := t.hi
      let (ut, t) :=
        cond (((ut &&& 1#32) == 0#32) && ((ut &&& 0x7fffffff#32) != 0#32))
          (let ut :=
            cond ((flt 0x00000000#32 t.hi) == (flt 0x00000000#32 t.lo))
              (let ut := (ut + 1#32)
              ut)
              (let ut := (ut - 1#32)
              ut)
          let t := { t with hi := ut }
          (ut, t))
          ((ut, t))
      t)
      (t)
  (fadd hi t.hi)

def as_if_sigmoidf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0x3f000000#32)
    <|
  cond (fle 0x418c0000#32 x)
      (0x3f800000#32)
    <|
  cond (fle x (fneg 0x42d00000#32))
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x3d800000#32)
      (cond (BitVec.ult ax 0x33800000#32)
          (0x3f000000#32)
        <|
      let s : DF := (asif_df_2sum 0x3f000000#32 (fmul x 0x3e800000#32))
      let x2 : DF := (asif_df_2prod x x)
      let x3 : DF := (asif_df_mul_f x2 x)
      let poly : W := (fmaf x2.hi 0x37b327a4#32 0xb95d0dd1#32)
      let p : DF := (asif_df_add_f (DF.mk 0x3b088889#32 0xaeeeeeef#32) (fmul x2.hi poly))
      let p := (asif_df_add (DF.mk 0xbcaaaaab#32 0x302aaaab#32) (asif_df_mul p x2))
      let corr : DF := (asif_df_mul p x3)
      let s2 : DF := (asif_df_2sum s.lo corr.hi)
      let tail : W := (fadd s2.lo corr.lo)
      (asif_mc_rto_add3 s.hi s2.hi tail))
    <|
  let next1 := fun _ =>
    let t : DF := (asif_df_mul_f (DF.mk 0x3fb8aa3b#32 0x32a57060#32) (fneg x))
    let kf : W := (rintf (fmul t.hi 0x42800000#32))
    let ki : W := (toInt kf)
    let r : DF := (asif_df_add_f t (fmul (fneg kf) 0x3c800000#32))
    let j : W := (ki &&& 63#32)
    let k : W := ((ki - j).sshiftRight 6)
    let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
    let rh : W := r.hi
    let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
    let pt := (fmaf rh pt 0x3c1d955b#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
    let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
    let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
    let p := (asif_df_mul p r)
    let em : DF := (asif_df_add T (asif_df_mul T p))
    cond (BitVec.slt k 25#32)
        (let sc : W := ((k + 127#32) <<< 23)
        let e : DF := (DF.mk (fmul em.hi sc) (fmul em.lo sc))
        let den : DF := (asif_df_add_f e 0x3f800000#32)
        let q : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) den)
        (fadd q.hi q.lo))
      <|
    let den : DF := em
    let den :=
      cond (BitVec.sle k 60#32)
        (let inv_sc : W := ((127#32 - k) <<< 23)
        let den := (asif_df_add_f em inv_sc)
        den)
        (den)
    let q : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) den)
    (asif_mc_scale_df_pow2 q (-k))
  cond ((((ASIF_BLOOM1_SIGMOID >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_SIGMOID >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_SIGMOID _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SIGMOID _hi) 1#32)) none) 12
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SILU : List (List W) := [[0x4126277f#32, 0x4126262f#32], [0xc0a8fb13#32,
  0xbcdb094a#32], [0xc12f3d14#32, 0xb9492799#32], [0xc18a55b4#32, 0xb50f8663#32], [0xc1b50689#32,
  0xb1676fa8#32], [0xc1ee41a0#32, 0xac73de8c#32], [0xc1f88f23#32, 0xab8c5e24#32], [0xc273f884#32,
  0x96750334#32], [0xc297c994#32, 0x8bd7ee98#32]]

def ASIF_BLOOM1_SILU : W64 := 0x1000a00810800080#64

def ASIF_BLOOM2_SILU : W64 := 0x40020010c800a004#64

def as_if_siluf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sign : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sign != 0) 0x80000000#32 x))
    <|
  cond (fle 0x418c0000#32 x)
      (x)
    <|
  cond (fle x (fneg 0x42de0000#32))
      (0x80000000#32)
    <|
  cond (BitVec.ult ax 0x1000000#32)
      (let half : W := (ax >>> 1)
      let half :=
        cond (((ax &&& 1#32) != 0#32) && (sign == 0#32))
          (let half := (half + 1#32)
          half)
          (half)
      (sign ||| half))
    <|
  cond (BitVec.ult ax 0x33800000#32)
      ((fmul x 0x3f000000#32))
    <|
  cond (BitVec.ult ax 0x3d800000#32)
      (let x2 : DF := (asif_df_2prod x x)
      let q2 : DF := (DF.mk (fmul x2.hi 0x3e800000#32) (fmul x2.lo 0x3e800000#32))
      let s : DF := (asif_df_2sum (fmul x 0x3f000000#32) q2.hi)
      let x4 : DF := (asif_df_mul x2 x2)
      let poly : W := (fmaf x2.hi 0x37b327a4#32 0xb95d0dd1#32)
      let p : DF := (asif_df_add_f (DF.mk 0x3b088889#32 0xaeeeeeef#32) (fmul x2.hi poly))
      let p := (asif_df_add (DF.mk 0xbcaaaaab#32 0x302aaaab#32) (asif_df_mul p x2))
      let corr : DF := (asif_df_mul p x4)
      let t1 : DF := (asif_df_2sum s.lo q2.lo)
      let t2 : DF := (asif_df_2sum t1.hi corr.hi)
      let tail : W := (fadd (fadd t1.lo t2.lo) corr.lo)
      (asif_mc_rto_add3 s.hi t2.hi tail))
    <|
  let next1 := fun _ =>
    let t : DF := (asif_df_mul_f (DF.mk 0x3fb8aa3b#32 0x32a57060#32) (fneg x))
    let kf : W := (rintf (fmul t.hi 0x42800000#32))
    let ki : W := (toInt kf)
    let r : DF := (asif_df_add_f t (fmul (fneg kf) 0x3c800000#32))
    let j : W := (ki &&& 63#32)
    let k : W := ((ki - j).sshiftRight 6)
    let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
    let rh : W := r.hi
    let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
    let pt := (fmaf rh pt 0x3c1d955b#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
    let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
    let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
    let p := (asif_df_mul p r)
    let em : DF := (asif_df_add T (asif_df_mul T p))
    cond (BitVec.slt k 25#32)
        (let sc : W := ((k + 127#32) <<< 23)
        let e : DF := (DF.mk (fmul em.hi sc) (fmul em.lo sc))
        let den : DF := (asif_df_add_f e 0x3f800000#32)
        let q : DF := (asif_df_div (DF.mk x 0x00000000#32) den)
        (fadd q.hi q.lo))
      <|
    let den : DF := em
    let den :=
      cond (BitVec.sle k 60#32)
        (let inv_sc : W := ((127#32 - k) <<< 23)
        let den := (asif_df_add_f em inv_sc)
        den)
        (den)
    let q : DF := (asif_df_div (DF.mk x 0x00000000#32) den)
    (asif_mc_scale_df_pow2 q (-k))
  cond ((((ASIF_BLOOM1_SILU >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_SILU >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_SILU _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SILU _hi) 1#32)) none) 9
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_ZERFCX_HI : List W := [0x3f0aa879#32, 0xbeb06c9b#32, 0xbffee019#32, 0xc0b72e59#32,
  0xc1093e30#32, 0xbebd5b56#32, 0x41a88dbc#32, 0x41527afb#32, 0xc28212c3#32, 0xc234beae#32,
  0x438327f3#32, 0x4288f607#32, 0xc4816593#32, 0x432cacc5#32]

def ASIF_ZERFCX_LO : List W := [0x3276f698#32, 0xb11fc386#32, 0x32fb0caa#32, 0xb2895e0f#32,
  0xb437e0e5#32, 0x3251fd63#32, 0xb56cec52#32, 0xb3de1979#32, 0x3648df1c#32, 0xb4dbc8ce#32,
  0xb7614f7d#32, 0xb5a21bf6#32, 0x38422257#32, 0x36a6b1e8#32]

def ASIF_HARD_GELU : List (List W) := [[0xbfeff58d#32, 0xbd6992a5#32], [0xbff8122b#32,
  0xbd50d7a4#32], [0xbffa2f0c#32, 0xbd4ab04b#32], [0xc02fe332#32, 0xbc06e45a#32], [0xc0925885#32,
  0xb7382e06#32], [0xc09f7c81#32, 0xb5d05f47#32], [0xc1092947#32, 0xa44807e4#32], [0xc1159aa2#32,
  0x9f410b7e#32], [0xc122c946#32, 0x997e88b6#32], [0xc1231a84#32, 0x994ffc9e#32], [0xc127be2a#32,
  0x97262089#32]]

def ASIF_BLOOM1_GELU : W64 := 0x0e0000008c040880#64

def ASIF_BLOOM2_GELU : W64 := 0x8080160040384010#64

def asif_exp_df_scaled (arg : DF) : DF × W :=
  let out_k : W := default
  let t : DF := (asif_df_mul (DF.mk 0x3fb8aa3b#32 0x32a57060#32) arg)
  let kf : W := (rintf (fmul t.hi 0x42800000#32))
  let ki : W := (toInt kf)
  let r : DF := (asif_df_add_f t (fmul (fneg kf) 0x3c800000#32))
  let j : W := (ki &&& 63#32)
  let out_k := ((ki - j).sshiftRight 6)
  let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
  let rh : W := r.hi
  let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
  let pt := (fmaf rh pt 0x3c1d955b#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
  let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
  let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
  let p := (asif_df_mul p r)
  ((asif_df_add T (asif_df_mul T p)), out_k)

def as_if_geluf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sign : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sign != 0) 0x80000000#32 x))
    <|
  cond (fle 0x40b00000#32 x)
      (x)
    <|
  cond (fle x (fneg 0x4169999a#32))
      (0x80000000#32)
    <|
  cond (BitVec.ult ax 0x1000000#32)
      (let half : W := (ax >>> 1)
      let half :=
        cond (((ax &&& 1#32) != 0#32) && (sign == 0#32))
          (let half := (half + 1#32)
          half)
          (half)
      (sign ||| half))
    <|
  cond (BitVec.ult ax 0x33000000#32)
      ((fmul x 0x3f000000#32))
    <|
  let next1 := fun _ =>
    let inv_s2 : DF := (DF.mk 0x3f3504f3#32 0x324fe77a#32)
    let fx : W := ax
    let z : DF := (asif_df_mul_f inv_s2 fx)
    cond (BitVec.ult ax 0x3f3504f3#32)
        (let z2 : DF := (asif_df_mul z z)
        let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
        let p := loop (fun k p =>
            let i : W := 9#32 - BitVec.ofNat 32 k
            let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p z2))
            p
          ) 10 p
        let erf_z : DF := (asif_df_mul p z)
        let hx : W := (fmul x 0x3f000000#32)
        let delta : DF := (asif_df_mul_f erf_z (fmul fx 0x3f000000#32))
        let s : DF := (asif_df_2sum hx delta.hi)
        (asif_mc_rto_add3 s.hi s.lo delta.lo))
      <|
    cond ((sign == 0#32) || (BitVec.ult ax 0x4007c5db#32))
        (let seg : W := ((toInt (fmul z.hi 0x40000000#32)) - 1#32)
        let seg :=
          cond (BitVec.slt seg 0#32)
            (let seg := 0#32
            seg)
            (seg)
        let seg :=
          cond (BitVec.slt 6#32 seg)
            (let seg := 6#32
            seg)
            (seg)
        let u : DF := (asif_df_add_f z (fneg (at1 ASIF_ERF_SEG_M seg)))
        let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
        let p := loop (fun k p =>
            let i : W := 10#32 - BitVec.ofNat 32 k
            let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul p u))
            p
          ) 11 p
        let factor : DF := (cond (sign != 0) (asif_df_add_f (DF.mk (fneg p.hi) (fneg p.lo)) 0x3f800000#32) (asif_df_add_f p 0x3f800000#32))
        let res : DF := (asif_df_mul_f factor (fmul x 0x3f000000#32))
        (fadd res.hi res.lo))
      <|
    let zp2 : DF := (asif_df_add_f z 0x40000000#32)
    let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) zp2)
    let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
    let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
    let gp := loop (fun k gp =>
        let i : W := 12#32 - BitVec.ofNat 32 k
        let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
        gp
      ) 13 gp
    let x2 : DF := (asif_df_2prod fx fx)
    let neg_half_x2 : DF := (DF.mk (fmul (fneg 0x3f000000#32) x2.hi) (fmul (fneg 0x3f000000#32) x2.lo))
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled neg_half_x2)
    let em : DF := r2
    let mag : DF := (asif_df_mul (asif_df_mul inv_s2 gp) em)
    let signed_val : DF := (DF.mk (fneg mag.hi) (fneg mag.lo))
    (asif_mc_scale_df_pow2 signed_val k)
  cond ((((ASIF_BLOOM1_GELU >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_GELU >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_GELU _hi) 0#32)) (some (at1 (at2 ASIF_HARD_GELU _hi) 1#32)) none) 11
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_EXP : List (List W) := [[0x33800000#32, 0x3f800001#32], [0x383a3ef1#32,
  0x3f800175#32], [0x39c6be5b#32, 0x3f800c6d#32], [0x39e5bb1d#32, 0x3f800e5d#32], [0x40315b33#32,
  0x417fa47d#32], [0x41902323#32, 0x4c7ecea8#32], [0x41cbf87b#32, 0x51dc50be#32], [0x41f77c01#32,
  0x55c62a65#32], [0x426c57df#32, 0x6a177625#32], [0x4288942b#32, 0x70b7a4c5#32], [0x428a94c5#32,
  0x7179e419#32], [0x429675e7#32, 0x75b96184#32], [0xbae0e25c#32, 0x3f7f8fa7#32], [0xbbf0edf1#32,
  0x3f7e1fe9#32], [0xbce017bb#32, 0x3f79178f#32], [0xbf81eadf#32, 0x3eb98dc1#32], [0xc13d6631#32,
  0x36f28e33#32], [0xc16912cd#32, 0x34fd331b#32], [0xc176581c#32, 0x345cf162#32], [0xc1c2873d#32,
  0x2df2161b#32], [0xc1f64b8c#32, 0x293fdc20#32], [0xc233e0f0#32, 0x1f0b578e#32], [0xc236e4b4#32,
  0x1e832866#32], [0xc27d58d9#32, 0x11c550d9#32], [0xc29749e5#32, 0x08e9aaa0#32], [0xc2abb454#32,
  0x018d2f96#32], [0xc2ac0052#32, 0x01736c63#32], [0xc2b27dd9#32, 0x0012f7ef#32], [0xc2b2e798#32,
  0x000f6dce#32]]

def ASIF_BLOOM1_EXP : List W64 := [0x4004010008004020#64, 0x0010000000400004#64,
  0x5040482028040000#64, 0x000e250000880100#64]

def ASIF_BLOOM2_EXP : List W64 := [0x0010002010080090#64, 0xc804000000022480#64,
  0x001008000008004c#64, 0x3804400000000820#64]

def as_if_expf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (0x3f800000#32)
    <|
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond (BitVec.ult 0x7f800000#32 ax)
          ((fadd x x))
        <|
      (cond ((ux &&& 0x80000000#32) != 0) 0x00000000#32 x))
    <|
  cond ((ux == 0x42b17218#32) || (flt 0x42b17218#32 x))
      (0x7f800000#32)
    <|
  cond (fle x (fneg 0x42d00000#32))
      (0x00000000#32)
    <|
  cond ((BitVec.ult ax 0x33000000#32) || (ux == 0xb3000000#32))
      (0x3f800000#32)
    <|
  let next1 := fun _ =>
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
    let v : DF := r2
    (asif_mc_scale_df_pow2 v k)
  cond (((((at64 ASIF_BLOOM1_EXP ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_EXP ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_EXP _hi) 0#32)) (some (at1 (at2 ASIF_HARD_EXP _hi) 1#32)) none) 29
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LOG : List (List W) := [[0x03d2f29f#32, 0xc2a55b2d#32], [0x0b265d7b#32,
  0xc291095f#32], [0x0f61ff63#32, 0xc2855565#32], [0x111c87f8#32, 0xc28085df#32], [0x1344cd4b#32,
  0xc2750a2b#32], [0x13b2d101#32, 0xc272a687#32], [0x145cb6d4#32, 0xc26f092f#32], [0x16a57ea8#32,
  0xc262531b#32], [0x16c5ee7a#32, 0xc2619bd4#32], [0x18b06f2a#32, 0xc256fa6f#32], [0x195a8a50#32,
  0xc253597d#32], [0x1a21db87#32, 0xc24f0163#32], [0x1b1cdfa8#32, 0xc24995d9#32], [0x1b81ab52#32,
  0xc2479316#32], [0x1dc9bc00#32, 0xc23ab763#32], [0x1dc9e7c1#32, 0xc23ab685#32], [0x1e0b6c02#32,
  0xc2396beb#32], [0x1e9977ac#32, 0xc23643d9#32], [0x22925ad4#32, 0xc220462d#32], [0x2423c085#32,
  0xc21781d1#32], [0x2758eec4#32, 0xc205bf23#32], [0x29e6126b#32, 0xc1ef4c02#32], [0x29fd22f8#32,
  0xc1ee8859#32], [0x2e018902#32, 0xc1c1fc5f#32], [0x3031622e#32, 0xc1a94a4d#32], [0x39c31348#32,
  0xc0fcaf65#32], [0x39c7b1f9#32, 0xc0fbefa7#32], [0x3c413d3a#32, 0xc08e158f#32], [0x3fa66c0b#32,
  0x3e8665f9#32], [0x3fd364d7#32, 0x3f006ef3#32], [0x4056ee45#32, 0x3f9b103b#32], [0x41178feb#32,
  0x400fe5e7#32], [0x41e3b2af#32, 0x40564f1d#32], [0x46067543#32, 0x4110f651#32], [0x464d5b2b#32,
  0x4117bcf1#32], [0x4665a9a6#32, 0x41198725#32], [0x46ca6c75#32, 0x41229929#32], [0x4c5d65a5#32,
  0x418f034b#32], [0x4ca8a9ee#32, 0x419261b3#32], [0x4e85f412#32, 0x41a6b811#32], [0x5a9007c2#32,
  0x42163117#32], [0x5be9c85f#32, 0x421daca7#32], [0x5caffb5e#32, 0x42221563#32], [0x5d8b2d5b#32,
  0x4226b0b1#32], [0x64e27fa3#32, 0x424f7453#32], [0x65d890d3#32, 0x4254d1f9#32], [0x69230aaa#32,
  0x426717bf#32], [0x6d1f23eb#32, 0x427d2d35#32], [0x6e7054f2#32, 0x42822f73#32], [0x6f31a8ec#32,
  0x42845a89#32], [0x710d528d#32, 0x428970f1#32], [0x7405dee8#32, 0x4291a68d#32], [0x74661451#32,
  0x4292bbd3#32], [0x74896a73#32, 0x429316d3#32], [0x793d0b73#32, 0x42a03429#32], [0x7a708b30#32,
  0x42a3754b#32]]

def ASIF_BLOOM1_LOG : List W64 := [0x11100066e2a48048#64, 0x00848501c2601911#64,
  0x072009015888c002#64, 0x0000980000900080#64]

def ASIF_BLOOM2_LOG : List W64 := [0xd020b04c02004011#64, 0x0028028080240880#64,
  0xa030c13922021001#64, 0xc000480000111096#64]

def as_if_logf_cr (x : W) : W :=
  let ux : W := x
  cond ((ux &&& 0x7fffffff#32) == 0#32)
      (0xff800000#32)
    <|
  cond (BitVec.ult 0x7f800000#32 ux)
      ((cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32)) (fadd x x) 0x7fc00000#32))
    <|
  cond (ux == 0x7f800000#32)
      (x)
    <|
  cond (ux == 0x3f800000#32)
      (0x00000000#32)
    <|
  cond ((BitVec.ule 0x3f7c0000#32 ux) && (BitVec.ule ux 0x3f820000#32))
      (let u : W := (fsub x 0x3f800000#32)
      let udf : DF := (DF.mk u 0x00000000#32)
      let u2 : DF := (asif_df_2prod u u)
      let pt : W := (fmaf u 0x3e124925#32 0xbe2aaaab#32)
      let pt := (fmaf u pt 0x3e4ccccd#32)
      let p : DF := (asif_df_add_f (DF.mk 0xbe800000#32 0x00000000#32) (fmul u pt))
      let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul_f p u))
      let p := (asif_df_add (DF.mk 0xbf000000#32 0x00000000#32) (asif_df_mul_f p u))
      let corr : DF := (asif_df_mul p u2)
      let s : DF := (asif_df_2sum udf.hi corr.hi)
      (asif_mc_rto_add3 s.hi s.lo corr.lo))
    <|
  let next1 := fun _ =>
    let e : W := ((ux >>> 23) - 127#32)
    let (ux, e) :=
      cond (BitVec.ult ux 0x800000#32)
        (let lz : W := ((clz ux) - 8#32)
        let ux := ((127#32 <<< 23) ||| ((ux <<< lz.toNat) &&& 0x7fffff#32))
        let e := ((-126#32) - lz)
        (ux, e))
        (let ux := ((127#32 <<< 23) ||| (ux &&& 0x7fffff#32))
        (ux, e))
    let m : W := ux
    let idx : W := (((ux - 0x3f800000#32) + 0x10000#32) >>> 17)
    let invc : W := (at1 ASIF_LOG2_INVC idx)
    let z : DF := (asif_df_add_f (asif_df_2prod m invc) (fneg 0x3f800000#32))
    let T : DF := (DF.mk (at1 ASIF_LOG2_HI idx) (at1 ASIF_LOG2_LO idx))
    let e_plus_T : DF := (asif_df_add_f T (ofInt e))
    let zh : W := z.hi
    let pt : W := (fmaf zh 0x3de38e39#32 0xbe000000#32)
    let pt := (fmaf zh pt 0x3e124925#32)
    let pt := (fmaf zh pt 0xbe2aaaab#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (fmul zh pt))
    let p := (asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul p z))
    let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p z))
    let p := (asif_df_add (DF.mk 0xbf000000#32 0x00000000#32) (asif_df_mul p z))
    let lnz : DF := (asif_df_add z (asif_df_mul p (asif_df_mul z z)))
    let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
    let res : DF := (asif_df_add (asif_df_mul e_plus_T ln2) lnz)
    let res := (asif_df_add_f res (fmul e_plus_T.hi 0xa4ca86c4#32))
    (fadd res.hi res.lo)
  cond (((((at64 ASIF_BLOOM1_LOG ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_LOG ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOG _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOG _hi) 1#32)) none) 56
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_ATAN8_HI : List W := [0x00000000#32, 0x3dfeadd5#32, 0x3e7adbb0#32, 0x3eb7b0ca#32,
  0x3eed6338#32, 0x3f0f005d#32, 0x3f24bc7d#32, 0x3f38053e#32, 0x3f490fdb#32]

def ASIF_ATAN8_LO : List W := [0x00000000#32, 0xb0aa7a12#32, 0xb15a6fe4#32, 0x30f26f78#32,
  0x31ac376a#32, 0x32bdefeb#32, 0x31c9a7b8#32, 0x322f08c6#32, 0xb2bbbd2e#32]

def ASIF_HARD_ATAN : List (List W) := [[0x3d8d6b23#32, 0x3d8d31c3#32], [0x3dbb6ac7#32,
  0x3dbae583#32], [0x3e242361#32, 0x3e22c0f5#32], [0x3ee06db1#32, 0x3ed38381#32], [0x40357f1d#32,
  0x3f9dab29#32], [0x40f91ad2#32, 0x3fb8b567#32], [0x4309084e#32, 0x3fc820bb#32], [0x43d8ed1a#32,
  0x3fc8c453#32], [0x4a2367a3#32, 0x3fc90fd7#32], [0x4ae1e272#32, 0x3fc90fd9#32], [0x4c700518#32,
  0x3fc90fdb#32]]

def ASIF_BLOOM1_ATAN : W64 := 0x0180200d08800006#64

def ASIF_BLOOM2_ATAN : W64 := 0x0048890050840022#64

def as_if_atanf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (x)
    <|
  cond (BitVec.ule 0x4d000000#32 ax)
      ((sign ||| 0x3fc90fdb#32))
    <|
  let next1 := fun _ =>
    let fx : W := ax
    let recip : W := 0#32
    let t : DF := default
    let (recip, t) :=
      cond (flt 0x3f800000#32 fx)
        (let recip := 1#32
        let t := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
        (recip, t))
        (let t := (DF.mk fx 0x00000000#32)
        (recip, t))
    let k : W := (toInt (rintf (fmul t.hi 0x41000000#32)))
    let k :=
      cond (BitVec.slt k 0#32)
        (let k := 0#32
        k)
        (k)
    let k :=
      cond (BitVec.slt 8#32 k)
        (let k := 8#32
        k)
        (k)
    let ck : W := (fmul (ofInt k) 0x3e000000#32)
    let u : DF := default
    let u :=
      cond (k == 0#32)
        (let u := t
        u)
        (let num : DF := (asif_df_add_f t (fneg ck))
        let den : DF := (asif_df_add_f (asif_df_mul_f t ck) 0x3f800000#32)
        let u := (asif_df_div num den)
        u)
    let u2 : DF := (asif_df_mul u u)
    let u2h : W := u2.hi
    let pt : W := (fmaf u2h 0x3d9d89d9#32 0xbdba2e8c#32)
    let pt := (fmaf u2h pt 0x3de38e39#32)
    let p : DF := (asif_df_add_f (DF.mk 0xbe124925#32 0x31db6db7#32) (fmul u2h pt))
    let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul p u2))
    let p := (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p u2))
    let at_u : DF := (asif_df_add u (asif_df_mul (asif_df_mul u u2) p))
    let at_t : DF := (cond (k == 0#32) at_u (asif_df_add (DF.mk (at1 ASIF_ATAN8_HI k) (at1 ASIF_ATAN8_LO k)) at_u))
    let res : DF := default
    let res :=
      cond (recip != 0)
        (let pi2 : DF := (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)
        let res := (asif_df_add pi2 (DF.mk (fneg at_t.hi) (fneg at_t.lo)))
        res)
        (let res := at_t
        res)
    let out_mag : W := (fadd res.hi res.lo)
    (sign ||| out_mag)
  cond ((((ASIF_BLOOM1_ATAN >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ATAN >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_ATAN _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_ATAN _hi) 1#32))) none) 11
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def asif_asin_poly_df (t : DF) : DF :=
  let th : W := t.hi
  let pt : W := (fmaf th 0x3ceb9596#32 0xbc735554#32)
  let pt := (fmaf th pt 0x3c8e8c4a#32)
  let pt := (fmaf th pt 0x3bb2d4e2#32)
  let pt := (fmaf th pt 0x3c292106#32)
  let pt := (fmaf th pt 0x3c3c1329#32)
  let pt := (fmaf th pt 0x3c64e784#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3c8e269b#32 0xaf41aaf8#32) (fmul th pt))
  let p := (asif_df_add (DF.mk 0x3cb745d9#32 0xaf5f7d98#32) (asif_df_mul p t))
  let p := (asif_df_add (DF.mk 0x3cf8e38e#32 0x2eed8312#32) (asif_df_mul p t))
  let p := (asif_df_add (DF.mk 0x3d36db6e#32 0xb091ce0f#32) (asif_df_mul p t))
  let p := (asif_df_add (DF.mk 0x3d99999a#32 0xb14ccd13#32) (asif_df_mul p t))
  let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul p t))
  p

def asif_sqrt_df (z : W) : DF :=
  let sh : W := (sqrtf z)
  let r : W := (fmaf (fneg sh) sh z)
  let sl : W := (fdiv r (fmul 0x40000000#32 sh))
  (asif_df_2sum sh sl)

def ASIF_HARD_ASIN : List (List W) := [[0x39e89768#32, 0x39e89769#32], [0x3d07959c#32,
  0x3d079bf3#32], [0x3d09bf86#32, 0x3d09c62d#32], [0x3d17817c#32, 0x3d178a55#32], [0x3f083a1a#32,
  0x3f0fa5b2#32]]

def ASIF_BLOOM1_ASIN : W64 := 0x8000140000002000#64

def ASIF_BLOOM2_ASIN : W64 := 0x0101090000800000#64

def as_if_asinf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult 0x3f800000#32 ax)
      (0x7fc00000#32)
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (x)
    <|
  cond (ax == 0x3f800000#32)
      ((sign ||| 0x3fc90fdb#32))
    <|
  let next1 := fun _ =>
    let a : W := ax
    let res : DF := default
    let res :=
      cond (BitVec.ule ax 0x3f000000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let a3 : DF := (asif_df_mul_f a2 a)
        let p : DF := (asif_asin_poly_df a2)
        let res := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
        res)
        (let z : W := (fmul (fsub 0x3f800000#32 a) 0x3f000000#32)
        let s : DF := (asif_sqrt_df z)
        let p : DF := (asif_asin_poly_df (DF.mk z 0x00000000#32))
        let s3 : DF := (asif_df_mul_f s z)
        let q : DF := (asif_df_add s (asif_df_mul s3 p))
        let twoq : DF := (DF.mk (fmul 0x40000000#32 q.hi) (fmul 0x40000000#32 q.lo))
        let pi2 : DF := (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)
        let res := (asif_df_add pi2 (DF.mk (fneg twoq.hi) (fneg twoq.lo)))
        res)
    (sign ||| (fadd res.hi res.lo))
  cond ((((ASIF_BLOOM1_ASIN >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ASIN >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_ASIN _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_ASIN _hi) 1#32))) none) 5
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_ACOS : List (List W) := [[0x328885a3#32, 0x3fc90fdb#32], [0x39826222#32,
  0x3fc907b5#32], [0x39827222#32, 0x3fc907b3#32], [0x3a3b4910#32, 0x3fc8f871#32], [0x3db6ec75#32,
  0x3fbd9d2b#32], [0x3e0b7255#32, 0x3fb793a7#32], [0x3f016902#32, 0x3f8539c1#32], [0xb3ddde97#32,
  0x3fc90fdb#32], [0xbd56bd25#32, 0x3fcfc68d#32], [0xbe6dff37#32, 0x3fe7160b#32]]

def ASIF_BLOOM1_ACOS : W64 := 0x0842000029208202#64

def ASIF_BLOOM2_ACOS : W64 := 0x410004010a00a022#64

def as_if_acosf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult 0x3f800000#32 ax)
      (0x7fc00000#32)
    <|
  cond (ax == 0x3f800000#32)
      ((cond (sign != 0) 0x40490fdb#32 0x00000000#32))
    <|
  cond (BitVec.ult ax 0x32000000#32)
      (0x3fc90fdb#32)
    <|
  let next1 := fun _ =>
    let a : W := ax
    let pi2 : DF := (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)
    cond (BitVec.ule ax 0x3f000000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let a3 : DF := (asif_df_mul_f a2 a)
        let p : DF := (asif_asin_poly_df a2)
        let s : DF := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
        let res : DF := (cond (sign != 0) (asif_df_add pi2 s) (asif_df_add pi2 (DF.mk (fneg s.hi) (fneg s.lo))))
        (fadd res.hi res.lo))
      <|
    let z : W := (fmul (fsub 0x3f800000#32 a) 0x3f000000#32)
    let s : DF := (asif_sqrt_df z)
    let p : DF := (asif_asin_poly_df (DF.mk z 0x00000000#32))
    let s3 : DF := (asif_df_mul_f s z)
    let q : DF := (asif_df_add s (asif_df_mul s3 p))
    let twoq : DF := (DF.mk (fmul 0x40000000#32 q.hi) (fmul 0x40000000#32 q.lo))
    cond (!(sign != 0))
        ((fadd twoq.hi twoq.lo))
      <|
    let pi : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
    let res : DF := (asif_df_add pi (DF.mk (fneg twoq.hi) (fneg twoq.lo)))
    (fadd res.hi res.lo)
  cond ((((ASIF_BLOOM1_ACOS >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ACOS >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_ACOS _hi) 0#32)) (some (at1 (at2 ASIF_HARD_ACOS _hi) 1#32)) none) 10
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SINH : List (List W) := [[0x3a1285ff#32, 0x3a1285ff#32], [0x3b36aa1f#32,
  0x3b36aa2f#32], [0x3d09c4d8#32, 0x3d09cb7f#32], [0x411a649f#32, 0x45f26c32#32], [0x41902323#32,
  0x4bfecea8#32], [0x41cbf87b#32, 0x515c50be#32], [0x41f77c01#32, 0x55462a65#32], [0x426c57df#32,
  0x69977625#32], [0x4288942b#32, 0x7037a4c5#32], [0x428a94c5#32, 0x70f9e419#32], [0x429675e7#32,
  0x75396184#32]]

def ASIF_BLOOM1_SINH : W64 := 0x0820024028009018#64

def ASIF_BLOOM2_SINH : W64 := 0x0806001010802311#64

def as_if_sinhf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (x)
    <|
  cond (BitVec.ule 0x42b2d4fd#32 ax)
      ((sign ||| 0x7f800000#32))
    <|
  let next1 := fun _ =>
    let a : W := ax
    cond (BitVec.ule ax 0x3f000000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let a3 : DF := (asif_df_mul_f a2 a)
        let t : W := a2.hi
        let pt : W := (fmaf t 0x2f309231#32 0x32d7322b#32)
        let pt := (fmaf t pt 0x3638ef1d#32)
        let p : DF := (asif_df_add_f (DF.mk 0x39500d01#32 0xac3fcbfd#32) (fmul t pt))
        let p := (asif_df_add (DF.mk 0x3c088889#32 0xafeeeeef#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul p a2))
        let res : DF := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
        (sign ||| (fadd res.hi res.lo)))
      <|
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk a 0x00000000#32))
    let em : DF := r2
    cond (BitVec.ule 0x41900000#32 ax)
        (let mag : W := (asif_mc_scale_df_pow2 em (k - 1#32))
        (sign ||| mag))
      <|
    let inv_em : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) em)
    let s2k : W := ((127#32 - (2#32 * k)) <<< 23)
    let e_neg : DF := (DF.mk (fmul (fneg inv_em.hi) s2k) (fmul (fneg inv_em.lo) s2k))
    let diff : DF := (asif_df_add em e_neg)
    let mag : W := (asif_mc_scale_df_pow2 diff (k - 1#32))
    (sign ||| mag)
  cond ((((ASIF_BLOOM1_SINH >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_SINH >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_SINH _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_SINH _hi) 1#32))) none) 11
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_COSH : List (List W) := [[0x40604499#32, 0x4185234b#32], [0x4142a7c2#32,
  0x47bba1e5#32], [0x414c0f15#32, 0x4828dbdd#32], [0x41902323#32, 0x4bfecea8#32], [0x41cbf87b#32,
  0x515c50be#32], [0x41f77c01#32, 0x55462a65#32], [0x426c57df#32, 0x69977625#32], [0x4288942b#32,
  0x7037a4c5#32], [0x428a94c5#32, 0x70f9e419#32], [0x429675e7#32, 0x75396184#32]]

def ASIF_BLOOM1_COSH : W64 := 0x0820024002081808#64

def ASIF_BLOOM2_COSH : W64 := 0x0806041010102018#64

def as_if_coshf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  cond (BitVec.ule 0x42b2d4fd#32 ax)
      (0x7f800000#32)
    <|
  let next1 := fun _ =>
    let a : W := ax
    cond (BitVec.ule ax 0x3f000000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let t : W := a2.hi
        let pt : W := (fmaf t 0x310f76c7#32 0x3493f27e#32)
        let pt := (fmaf t pt 0x37d00d01#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3ab60b61#32 0xae13e93f#32) (fmul t pt))
        let p := (asif_df_add (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul p a2))
        let delta : DF := (asif_df_mul a2 p)
        let s : DF := (asif_df_2sum 0x3f800000#32 delta.hi)
        (asif_mc_rto_add3 s.hi s.lo delta.lo))
      <|
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk a 0x00000000#32))
    let em : DF := r2
    cond (BitVec.ule 0x41900000#32 ax)
        ((asif_mc_scale_df_pow2 em (k - 1#32)))
      <|
    let inv_em : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) em)
    let s2k : W := ((127#32 - (2#32 * k)) <<< 23)
    let e_neg : DF := (DF.mk (fmul inv_em.hi s2k) (fmul inv_em.lo s2k))
    let sum : DF := (asif_df_add em e_neg)
    (asif_mc_scale_df_pow2 sum (k - 1#32))
  cond ((((ASIF_BLOOM1_COSH >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_COSH >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_COSH _hi) 0#32)) (some (at1 (at2 ASIF_HARD_COSH _hi) 1#32)) none) 10
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def asif_log_df (y : DF) (e_extra : W) : DF :=
  let uy : W := y.hi
  let e_y : W := ((uy >>> 23) - 127#32)
  let e : W := (e_y + e_extra)
  let um : W := ((uy &&& 0x7fffff#32) ||| 0x3f800000#32)
  let mh : W := um
  let ml : W := default
  let ml :=
    cond (BitVec.slt 100#32 e_y)
      (let ml := (fmul (fmul y.lo ((127#32 - 100#32) <<< 23)) ((127#32 - (e_y - 100#32)) <<< 23))
      ml)
      (let ml :=
        cond (BitVec.slt e_y (-100#32))
          (let ml := (fmul (fmul y.lo ((127#32 + 100#32) <<< 23)) ((127#32 - (e_y + 100#32)) <<< 23))
          ml)
          (let ml := (fmul y.lo ((127#32 - e_y) <<< 23))
          ml)
      ml)
  let m : DF := (DF.mk mh ml)
  let idx : W := (((um - 0x3f800000#32) + 0x10000#32) >>> 17)
  let invc : W := default
  let T : DF := default
  let (invc, T) :=
    cond (idx == 64#32)
      (let invc := 0x3f000000#32
      let T := { T with hi := 0x3f800000#32 }
      let T := { T with lo := 0x00000000#32 }
      (invc, T))
      (let invc := (at1 ASIF_LOG2_INVC idx)
      let T := { T with hi := (at1 ASIF_LOG2_HI idx) }
      let T := { T with lo := (at1 ASIF_LOG2_LO idx) }
      (invc, T))
  let z : DF := (asif_df_add_f (asif_df_mul_f m invc) (fneg 0x3f800000#32))
  let eT : DF := (asif_df_add_f T (ofInt e))
  let zh : W := z.hi
  let pt : W := (fmaf zh 0x3de38e39#32 0xbe000000#32)
  let pt := (fmaf zh pt 0x3e124925#32)
  let pt := (fmaf zh pt 0xbe2aaaab#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (fmul zh pt))
  let p := (asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0xbf000000#32 0x00000000#32) (asif_df_mul p z))
  let lnz : DF := (asif_df_add z (asif_df_mul p (asif_df_mul z z)))
  let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
  let res : DF := (asif_df_add (asif_df_mul eT ln2) lnz)
  (asif_df_add_f res (fmul eT.hi 0xa4ca86c4#32))

def asif_sqrt_df2 (z : DF) : DF :=
  let sh : W := (sqrtf z.hi)
  let r : W := (fadd (fmaf (fneg sh) sh z.hi) z.lo)
  let sl : W := (fdiv r (fmul 0x40000000#32 sh))
  (asif_df_2sum sh sl)

def ASIF_HARD_ASINH : List (List W) := [[0x3a5352c8#32, 0x3a5352c7#32], [0x3afea8e9#32,
  0x3afea8df#32], [0x3c09d03d#32, 0x3c09cfd3#32], [0x3f09ffa1#32, 0x3f04100b#32], [0x3fe1a91f#32,
  0x3faa8959#32], [0x4041409b#32, 0x3fe98d07#32], [0x41202dbb#32, 0x403ff513#32], [0x415765cf#32,
  0x4052d7cb#32], [0x42eb3bb2#32, 0x40aebd33#32], [0x492b0ca7#32, 0x41627223#32], [0x493b6170#32,
  0x4163e7a7#32], [0x49b08c63#32, 0x416e0ae1#32], [0x4bdd65a5#32, 0x418f034b#32], [0x4c28a9ee#32,
  0x419261b3#32], [0x4e05f412#32, 0x41a6b811#32], [0x5a1007c2#32, 0x42163117#32], [0x5b69c85f#32,
  0x421daca7#32], [0x5c2ffb5e#32, 0x42221563#32], [0x5d0b2d5b#32, 0x4226b0b1#32], [0x64627fa3#32,
  0x424f7453#32], [0x655890d3#32, 0x4254d1f9#32], [0x68a30aaa#32, 0x426717bf#32], [0x6c9f23eb#32,
  0x427d2d35#32], [0x6df054f2#32, 0x42822f73#32], [0x6eb1a8ec#32, 0x42845a89#32], [0x708d528d#32,
  0x428970f1#32], [0x7385dee8#32, 0x4291a68d#32], [0x73e61451#32, 0x4292bbd3#32], [0x74096a73#32,
  0x429316d3#32], [0x78bd0b73#32, 0x42a03429#32], [0x79f08b30#32, 0x42a3754b#32]]

def ASIF_BLOOM1_ASINH : W64 := 0x890b44c6710ee190#64

def ASIF_BLOOM2_ASINH : W64 := 0x6948e8aece0619d6#64

def as_if_asinhf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (x)
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (x)
    <|
  let next1 := fun _ =>
    let a : W := ax
    cond (BitVec.ule ax 0x3f000000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let a3 : DF := (asif_df_mul_f a2 a)
        let t : W := a2.hi
        let pt : W := (fmaf t 0x3af71fec#32 0xbba399f3#32)
        let pt := (fmaf t pt 0x3bf9c491#32)
        let pt := (fmaf t pt 0xbc1d2577#32)
        let pt := (fmaf t pt 0x3c3cd86e#32)
        let pt := (fmaf t pt 0xbc64c1dc#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3c8e2704#32 0xb050c924#32) (fmul t pt))
        let p := (asif_df_add (DF.mk 0xbcb745cd#32 0xb034638f#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3cf8e38e#32 0x2f6fb809#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0xbd36db6e#32 0x3092a4ca#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3d99999a#32 0xb14ccd0a#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (asif_df_mul p a2))
        let res : DF := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
        (sign ||| (fadd res.hi res.lo)))
      <|
    cond (BitVec.ult ax 0x47800000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let rad : DF := (asif_df_add_f a2 0x3f800000#32)
        let rt : DF := (asif_sqrt_df2 rad)
        let y : DF := (asif_df_add_f rt a)
        let res : DF := (asif_log_df y 0#32)
        (sign ||| (fadd res.hi res.lo)))
      <|
    let res : DF := (asif_log_df (DF.mk a 0x00000000#32) 1#32)
    let res :=
      cond (BitVec.ult ax 0x4c800000#32)
        (let inv_a : W := (fdiv 0x3f800000#32 a)
        let res := (asif_df_add_f res (fmul (fmul 0x3e800000#32 inv_a) inv_a))
        res)
        (res)
    (sign ||| (fadd res.hi res.lo))
  cond ((((ASIF_BLOOM1_ASINH >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ASINH >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_ASINH _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_ASINH _hi) 1#32))) none) 31
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_ATANH : List (List W) := [[0x39b89ba2#32, 0x39b89ba3#32], [0x3ad637eb#32,
  0x3ad637f7#32], [0x3aeafd43#32, 0x3aeafd53#32], [0x3b06f2f9#32, 0x3b06f305#32], [0x3dcd9576#32,
  0x3dce4751#32]]

def ASIF_BLOOM1_ATANH : W64 := 0xc020003000000000#64

def ASIF_BLOOM2_ATANH : W64 := 0x0010000800200004#64

def as_if_atanhf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult 0x3f800000#32 ax)
      (0x7fc00000#32)
    <|
  cond (ax == 0x3f800000#32)
      ((sign ||| 0x7f800000#32))
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (x)
    <|
  let next1 := fun _ =>
    let a : W := ax
    cond (BitVec.ule ax 0x3e800000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let a3 : DF := (asif_df_mul_f a2 a)
        let t : W := a2.hi
        let pt : W := (fmaf t 0x3d8bda39#32 0x3d690c3d#32)
        let pt := (fmaf t pt 0x3d88c9ee#32)
        let pt := (fmaf t pt 0x3d9d8767#32)
        let pt := (fmaf t pt 0x3dba2e99#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3de38e39#32 0xb10e3f7c#32) (fmul t pt))
        let p := (asif_df_add (DF.mk 0x3e124925#32 0xb1db2af9#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccd1d#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p a2))
        let res : DF := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
        (sign ||| (fadd res.hi res.lo)))
      <|
    let num : DF := (asif_df_2sum 0x3f800000#32 a)
    let den : DF := (asif_df_2sum 0x3f800000#32 (fneg a))
    let q : DF := (asif_df_div num den)
    let lg : DF := (asif_log_df q 0#32)
    let mag : W := (fmul 0x3f000000#32 (fadd lg.hi lg.lo))
    (sign ||| mag)
  cond ((((ASIF_BLOOM1_ATANH >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ATANH >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_ATANH _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_ATANH _hi) 1#32))) none) 5
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_EXPM1 : List (List W) := [[0x3dc252dd#32, 0x3dcbd76b#32], [0x3f0923fe#32,
  0x3f356a4b#32], [0x40315b33#32, 0x416fa47d#32], [0x41c4d97b#32, 0x5134ec3e#32], [0x426c57df#32,
  0x6a177625#32], [0x4288942b#32, 0x70b7a4c5#32], [0x428a94c5#32, 0x7179e419#32], [0x429675e7#32,
  0x75b96184#32], [0xbf2106a5#32, 0xbeef0ad1#32]]

def ASIF_BLOOM1_EXPM1 : W64 := 0x080502000200020a#64

def ASIF_BLOOM2_EXPM1 : W64 := 0x8806000800400012#64

def as_if_expm1f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond ((BitVec.ule 0xc18aa123#32 ux) && (BitVec.ule ux 0xff800000#32))
      ((fneg 0x3f800000#32))
    <|
  cond ((BitVec.ule 0x42b17218#32 ux) && (BitVec.ule ux 0x7f800000#32))
      (0x7f800000#32)
    <|
  cond (BitVec.ult ax 0x33000000#32)
      (x)
    <|
  let next1 := fun _ =>
    cond (BitVec.ule ax 0x3e800000#32)
        (let x2 : DF := (asif_df_2prod x x)
        let pt : W := (fmaf x 0x3493f27e#32 0x3638ef1d#32)
        let pt := (fmaf x pt 0x37d00d01#32)
        let p : DF := (asif_df_add_f (DF.mk 0x39500d01#32 0xac3fcbfd#32) (fmul x pt))
        let p := (asif_df_add (DF.mk 0x3ab60b61#32 0xae13e93f#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3c088889#32 0xafeeeeef#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul_f p x))
        let delta : DF := (asif_df_mul x2 p)
        let s : DF := (asif_df_2sum x delta.hi)
        (asif_mc_rto_add3 s.hi s.lo delta.lo))
      <|
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
    let em : DF := r2
    let em :=
      cond (BitVec.slt k 55#32)
        (let neg_inv_sc : W := (fneg ((127#32 - k) <<< 23))
        let em := (asif_df_add_f em neg_inv_sc)
        em)
        (em)
    (asif_mc_scale_df_pow2 em k)
  cond ((((ASIF_BLOOM1_EXPM1 >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_EXPM1 >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_EXPM1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_EXPM1 _hi) 1#32)) none) 9
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LOG1P : List (List W) := [[0x35400003#32, 0x353fffff#32], [0x3710001b#32,
  0x370ffff3#32], [0x3ddbfec3#32, 0x3dd0f671#32], [0x3e99b02c#32, 0x3e8665f9#32], [0x3efd81ad#32,
  0x3ecdeee1#32], [0x3f26c9ae#32, 0x3f006ef3#32], [0x4016ee45#32, 0x3f9b103b#32], [0x41078feb#32,
  0x400fe5e7#32], [0x41dbb2af#32, 0x40564f1d#32], [0x46067143#32, 0x4110f651#32], [0x464d572b#32,
  0x4117bcf1#32], [0x4665a5a6#32, 0x41198725#32], [0x46ca6a75#32, 0x41229929#32], [0x4e599333#32,
  0x41a50de3#32], [0x50da4bf6#32, 0x41c0ce7f#32], [0x50e0323f#32, 0x41c1051d#32], [0x52fa32c0#32,
  0x41d8141b#32], [0x53fc4834#32, 0x41e33c39#32], [0x5a9007c2#32, 0x42163117#32], [0x5be9c85f#32,
  0x421daca7#32], [0x5caffb5e#32, 0x42221563#32], [0x5d8b2d5b#32, 0x4226b0b1#32], [0x64e27fa3#32,
  0x424f7453#32], [0x65d890d3#32, 0x4254d1f9#32], [0x69230aaa#32, 0x426717bf#32], [0x6d1f23eb#32,
  0x427d2d35#32], [0x6e7054f2#32, 0x42822f73#32], [0x6f31a8ec#32, 0x42845a89#32], [0x710d528d#32,
  0x428970f1#32], [0x7405dee8#32, 0x4291a68d#32], [0x74661451#32, 0x4292bbd3#32], [0x74896a73#32,
  0x429316d3#32], [0x793d0b73#32, 0x42a03429#32], [0x7a708b30#32, 0x42a3754b#32], [0xb53ffffd#32,
  0xb5400001#32], [0xb70fffe5#32, 0xb710000d#32], [0xbb0ec8c4#32, 0xbb0ef0a5#32]]

def ASIF_BLOOM1_LOG1P : W64 := 0x0c237090b99c42bd#64

def ASIF_BLOOM2_LOG1P : W64 := 0x483ba8d53472894b#64

def as_if_log1pf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ult 0xbf800000#32 ux)
      (0x7fc00000#32)
    <|
  cond (ux == 0xbf800000#32)
      (0xff800000#32)
    <|
  cond (ux == 0x7f800000#32)
      (x)
    <|
  cond (BitVec.ult ax 0x33000000#32)
      (x)
    <|
  let next1 := fun _ =>
    cond (BitVec.ule ax 0x3e000000#32)
        (let x2 : DF := (asif_df_2prod x x)
        let pt : W := (fmaf x 0xbd924925#32 0x3d9d89d9#32)
        let pt := (fmaf x pt 0xbdaaaaab#32)
        let pt := (fmaf x pt 0x3dba2e8c#32)
        let pt := (fmaf x pt 0xbdcccccd#32)
        let pt := (fmaf x pt 0x3de38e39#32)
        let p : DF := (asif_df_add_f (DF.mk 0xbe000000#32 0x00000000#32) (fmul x pt))
        let p := (asif_df_add (DF.mk 0x3e124925#32 0xb1db6db7#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk (fneg 0x3f000000#32) 0x00000000#32) (asif_df_mul_f p x))
        let delta : DF := (asif_df_mul x2 p)
        let s : DF := (asif_df_2sum x delta.hi)
        (asif_mc_rto_add3 s.hi s.lo delta.lo))
      <|
    let y : DF := (cond (BitVec.ule 0x7f000000#32 ax) (DF.mk x 0x00000000#32) (asif_df_2sum 0x3f800000#32 x))
    let res : DF := (asif_log_df y 0#32)
    (fadd res.hi res.lo)
  cond ((((ASIF_BLOOM1_LOG1P >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOG1P >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOG1P _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOG1P _hi) 1#32)) none) 37
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_EXP10 : List (List W) := [[0x32de5bd9#32, 0x3f800001#32], [0x34d07615#32,
  0x3f800007#32], [0x35b1311f#32, 0x3f800019#32], [0x3806f3b7#32, 0x3f80026d#32], [0x412fec63#32,
  0x51b838db#32], [0x41415453#32, 0x538cf5dd#32], [0x414496db#32, 0x53e15748#32], [0x416f5583#32,
  0x584e97fd#32], [0x417d7f60#32, 0x59c64406#32], [0x418f3822#32, 0x5d315b72#32], [0x41bbba0e#32,
  0x6677991d#32], [0x41f43bf0#32, 0x722ac8a9#32], [0x420bf42d#32, 0x79960826#32], [0xb25e5bd9#32,
  0x3f7fffff#32], [0xb3fa2756#32, 0x3f7ffffb#32], [0xb54609d8#32, 0x3f7fffe3#32], [0xb7d171cd#32,
  0x3f7ffc3b#32], [0xb84783d4#32, 0x3f7ff8d3#32], [0xbe65ffbc#32, 0x3f18a089#32], [0xc00833b0#32,
  0x3bf3f263#32], [0xc126f431#32, 0x2e21accb#32], [0xc17d4e91#32, 0x2529dee6#32], [0xc1b0feb4#32,
  0x1ab593ee#32], [0xc1bd071c#32, 0x183603f4#32], [0xc1fb9698#32, 0x0b38da77#32], [0xc216f2ca#32,
  0x00c779de#32], [0xc2349e35#32, 0x00000001#32]]

def ASIF_BLOOM1_EXP10 : W64 := 0x09d404a8032030fc#64

def ASIF_BLOOM2_EXP10 : W64 := 0x908b14c8a2443038#64

def as_if_exp10f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond ((BitVec.ule 0x421a209b#32 ux) && (BitVec.ule ux 0x7f800000#32))
      (0x7f800000#32)
    <|
  cond ((BitVec.ult 0xc2349e35#32 ux) && (BitVec.ule ux 0xff800000#32))
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x32000000#32)
      (0x3f800000#32)
    <|
  let next1 := fun _ =>
    let z : DF := (asif_df_mul_f (DF.mk 0x40549a78#32 0x33979a37#32) x)
    let kf : W := (rintf (fmul z.hi 0x42800000#32))
    let ki : W := (toInt kf)
    let k : W := (ki.sshiftRight 6)
    let j : W := (ki &&& 63#32)
    let r : DF := (asif_df_add_f z (fmul (fneg kf) 0x3c800000#32))
    let rh : W := r.hi
    let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
    let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
    let pt := (fmaf rh pt 0x3c1d955b#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
    let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
    let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
    let p := (asif_df_mul p r)
    let v : DF := (asif_df_add T (asif_df_mul T p))
    (asif_mc_scale_df_pow2 v k)
  cond ((((ASIF_BLOOM1_EXP10 >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_EXP10 >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_EXP10 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_EXP10 _hi) 1#32)) none) 27
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LOG10 : List (List W) := [[0x0197b60d#32, 0xc2150401#32], [0x0436b84d#32,
  0xc20eac07#32], [0x058ecd6a#32, 0xc20b7ce1#32], [0x0a4d4ce8#32, 0xc2000527#32], [0x0ab667dd#32,
  0xc1fe0af5#32], [0x0abbc6e4#32, 0xc1fdf125#32], [0x0bc5f5df#32, 0xc1f8f127#32], [0x0c6ab89d#32,
  0xc1f5f125#32], [0x0cb01343#32, 0xc1f48857#32], [0x0efeee7a#32, 0xc1e99d23#32], [0x10b88aec#32,
  0xc1e11a7d#32], [0x10d168c9#32, 0xc1e0aa0d#32], [0x120b93dc#32, 0xc1dad957#32], [0x13ae78d3#32,
  0xc1d2d957#32], [0x13b57a47#32, 0xc1d2b653#32], [0x15964dc5#32, 0xc1c9bbed#32], [0x16e5a608#32,
  0xc1c371e1#32], [0x188f87c5#32, 0xc1bb71e1#32], [0x18b64096#32, 0xc1ba9d71#32], [0x1944e975#32,
  0xc1b7f01f#32], [0x1bade731#32, 0xc1ac5419#32], [0x1e21dd95#32, 0xc1a08959#32], [0x1eac122f#32,
  0xc19dea75#32], [0x245c3ce7#32, 0xc1829157#32], [0x260b1d0e#32, 0xc1750fdb#32], [0x262ca79a#32,
  0xc1738f9c#32], [0x2b1b73f9#32, 0xc144201d#32], [0x2bb4e779#32, 0xc13e4161#32], [0x2f149212#32,
  0xc11de885#32], [0x3301703c#32, 0xc0f0ab2f#32], [0x33b5ebfc#32, 0xc0e24e31#32], [0x344bcd43#32,
  0xc0d71819#32], [0x34a1cc4b#32, 0xc0d0ab2f#32], [0x356366fb#32, 0xc0c24e31#32], [0x3dc1ec57#32,
  0xbf83089b#32], [0x3e381471#32, 0xbf3ecb91#32], [0x3f5fde1b#32, 0xbd6e9637#32], [0x3f76963b#32,
  0xbc8548d2#32], [0x3f786092#32, 0xbc57179e#32], [0x3f7ffcfd#32, 0xb7a76ca3#32], [0x427a28e9#32,
  0x3fe5e87d#32], [0x42da5020#32, 0x40026f67#32], [0x43079cce#32, 0x40087799#32], [0x44887214#32,
  0x40426f67#32], [0x452f9e51#32, 0x405cb757#32], [0x5374f20f#32, 0x41405a3b#32], [0x5454fe3f#32,
  0x414903a1#32], [0x54fdbb27#32, 0x414f0bf9#32], [0x55aa06f1#32, 0x4155e5e7#32], [0x55c7116b#32,
  0x4156fe69#32], [0x575e626b#32, 0x4166367f#32], [0x5d249129#32, 0x418ef58f#32], [0x5d610fe9#32,
  0x41900c01#32], [0x5f3315a3#32, 0x4198e2cb#32], [0x5fc1d68d#32, 0x419b91b7#32], [0x607be3ab#32,
  0x419ee339#32], [0x6307980c#32, 0x41ab2f6e#32], [0x63ce2f36#32, 0x41af0cb5#32], [0x6617abaf#32,
  0x41ba0625#32], [0x69d4545a#32, 0x41cc0cf1#32], [0x6a581bf5#32, 0x41ce8525#32], [0x6ae18cbf#32,
  0x41d113af#32], [0x711016a5#32, 0x41eed3bd#32], [0x7d594696#32, 0x421506a5#32], [0x7f6362e7#32,
  0x4219ebe5#32]]

def ASIF_BLOOM1_LOG10 : List W64 := [0xa088320600400800#64, 0xd4098339c2200a0c#64,
  0x05004b09c8484008#64, 0x1902c07080180030#64]

def ASIF_BLOOM2_LOG10 : List W64 := [0x4022248280083088#64, 0x82c0e80217400040#64,
  0x2530c1a820028805#64, 0x28402ca240002900#64]

def as_if_log10f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0xff800000#32)
    <|
  cond (BitVec.ule 0x80000000#32 ux)
      (0x7fc00000#32)
    <|
  cond (ux == 0x7f800000#32)
      (x)
    <|
  cond (ux == 0x3f800000#32)
      (0x00000000#32)
    <|
  let next1 := fun _ =>
    let e : W := ((ux >>> 23) - 127#32)
    let (ux, e) :=
      cond (BitVec.ult ux 0x800000#32)
        (let lz : W := ((clz ux) - 8#32)
        let ux := ((127#32 <<< 23) ||| ((ux <<< lz.toNat) &&& 0x7fffff#32))
        let e := ((-126#32) - lz)
        (ux, e))
        ((ux, e))
    let mant : W := (ux &&& 0x7fffff#32)
    let m : W := (0x3f800000#32 ||| mant)
    let j : W := ((mant + 0x10000#32) >>> 17)
    let invc : W := (at1 ASIF_LOG2_INVC j)
    let prod : DF := (asif_df_2prod m invc)
    let z : DF := (asif_df_add_f prod (fneg 0x3f800000#32))
    let zh : W := z.hi
    let pt : W := (fmaf zh 0x3e530bb1#32 0xbe76384f#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3e93bb63#32 0xb2710640#32) (fmul zh pt))
    let p := (asif_df_add (DF.mk 0xbeb8aa3b#32 0xb1a57060#32) (asif_df_mul p z))
    let p := (asif_df_add (DF.mk 0x3ef6384f#32 0xb1717f01#32) (asif_df_mul p z))
    let p := (asif_df_add (DF.mk 0xbf38aa3b#32 0xb2257060#32) (asif_df_mul p z))
    let p := (asif_df_add (DF.mk 0x3fb8aa3b#32 0x32a57060#32) (asif_df_mul p z))
    let p := (asif_df_mul p z)
    let L : DF := (DF.mk (at1 ASIF_LOG2_HI j) (at1 ASIF_LOG2_LO j))
    let frac : DF := (asif_df_add L p)
    let sum : DF := (asif_df_add_f frac (ofInt e))
    let res : DF := (asif_df_mul sum (DF.mk 0x3e9a209b#32 0xb2760860#32))
    (fadd res.hi res.lo)
  cond (((((at64 ASIF_BLOOM1_LOG10 ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_LOG10 ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOG10 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOG10 _hi) 1#32)) none) 65
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_ACOSH : List (List W) := [[0x3f803b30#32, 0x3d76265f#32], [0x41b5b653#32,
  0x40743387#32], [0x41fc3f4d#32, 0x40849a89#32], [0x4243b73e#32, 0x4092ab4f#32], [0x42afb693#32,
  0x40a566fb#32], [0x43cee7aa#32, 0x40d6fe61#32], [0x43db811a#32, 0x40d8e2a1#32], [0x4559f1c7#32,
  0x410d9981#32], [0x4708c6ec#32, 0x413281bf#32], [0x47c01e27#32, 0x41430886#32], [0x4c28a9ee#32,
  0x419261b3#32], [0x4e05f412#32, 0x41a6b811#32], [0x5a1007c2#32, 0x42163117#32], [0x5b69c85f#32,
  0x421daca7#32], [0x5c2ffb5e#32, 0x42221563#32], [0x5d0b2d5b#32, 0x4226b0b1#32], [0x64627fa3#32,
  0x424f7453#32], [0x655890d3#32, 0x4254d1f9#32], [0x68a30aaa#32, 0x426717bf#32], [0x6c9f23eb#32,
  0x427d2d35#32], [0x6df054f2#32, 0x42822f73#32], [0x6eb1a8ec#32, 0x42845a89#32], [0x708d528d#32,
  0x428970f1#32], [0x7385dee8#32, 0x4291a68d#32], [0x73e61451#32, 0x4292bbd3#32], [0x74096a73#32,
  0x429316d3#32], [0x78bd0b73#32, 0x42a03429#32], [0x79f08b30#32, 0x42a3754b#32]]

def ASIF_BLOOM1_ACOSH : W64 := 0xe1402286318ae090#64

def ASIF_BLOOM2_ACOSH : W64 := 0xe12860aac2241114#64

def as_if_acoshf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond ((BitVec.ult ux 0x3f800000#32) || (BitVec.ult 0x7f800000#32 ux))
      (0x7fc00000#32)
    <|
  cond (ux == 0x3f800000#32)
      (0x00000000#32)
    <|
  cond (ux == 0x7f800000#32)
      (x)
    <|
  let next1 := fun _ =>
    cond (BitVec.ule 0x47800000#32 ux)
        (let res : DF := (asif_log_df (DF.mk x 0x00000000#32) 1#32)
        let res :=
          cond (BitVec.ult ux 0x4c800000#32)
            (let inv_x : W := (fdiv 0x3f800000#32 x)
            let res := (asif_df_add_f res (fmul (fmul (fneg 0x3e800000#32) inv_x) inv_x))
            res)
            (res)
        (fadd res.hi res.lo))
      <|
    cond (BitVec.ult ux 0x40000000#32)
        (let t : W := (fsub x 0x3f800000#32)
        let xp1 : DF := (asif_df_2sum x 0x3f800000#32)
        let d2 : DF := (asif_df_mul_f xp1 t)
        let s : DF := (asif_sqrt_df2 d2)
        let u : DF := (asif_df_add_f s t)
        cond (flt u.hi 0x3d800000#32)
            (let uh : W := u.hi
            let pt : W := (fmaf uh 0xbe000000#32 0x3e124925#32)
            let pt := (fmaf uh pt 0xbe2aaaab#32)
            let p : DF := (asif_df_add_f (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (fmul uh pt))
            let p := (asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul p u))
            let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p u))
            let p := (asif_df_add (DF.mk 0xbf000000#32 0x00000000#32) (asif_df_mul p u))
            let res : DF := (asif_df_add u (asif_df_mul p (asif_df_mul u u)))
            (fadd res.hi res.lo))
          <|
        let y : DF := (asif_df_add_f u 0x3f800000#32)
        let res : DF := (asif_log_df y 0#32)
        (fadd res.hi res.lo))
      <|
    let x2 : DF := (asif_df_2prod x x)
    let rad : DF := (asif_df_add_f x2 (fneg 0x3f800000#32))
    let rt : DF := (asif_sqrt_df2 rad)
    let y : DF := (asif_df_add_f rt x)
    let res : DF := (asif_log_df y 0#32)
    (fadd res.hi res.lo)
  cond ((((ASIF_BLOOM1_ACOSH >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ACOSH >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_ACOSH _hi) 0#32)) (some (at1 (at2 ASIF_HARD_ACOSH _hi) 1#32)) none) 28
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_TAN : List (List W) := [[0x3e19205e#32, 0x3e1a4733#32], [0x408174dd#32,
  0x3fa29b31#32], [0x43f683ab#32, 0xbe510ed9#32], [0x48632aa3#32, 0xbf4f824b#32], [0x4872b9fa#32,
  0xc12f32dd#32], [0x4c0a82a3#32, 0xbffd2655#32], [0x4d7913ba#32, 0x3ee7dbf8#32], [0x505b24ec#32,
  0xbf8fd6df#32], [0x520b67a9#32, 0xbfaa3e32#32], [0x575852f8#32, 0xbfc0e1da#32], [0x577b61e6#32,
  0xbf7727ad#32], [0x57ddad01#32, 0x3e9f5671#32], [0x5a848ab9#32, 0xc0ea3967#32], [0x5ba19165#32,
  0xbf7e6aa9#32], [0x5d5873ae#32, 0x3ea6bfed#32], [0x5ef23c3f#32, 0x3ffd27c1#32], [0x613d28d9#32,
  0x3ec05657#32], [0x6187688a#32, 0x3db012f5#32], [0x61fe289f#32, 0xbcb3073d#32], [0x65eb435b#32,
  0xbfbcdfaf#32], [0x670d6012#32, 0xc05d70d7#32], [0x6a70270c#32, 0xc18c93aa#32], [0x6e398443#32,
  0xbf48c503#32], [0x77b68a9f#32, 0x3f1716e5#32], [0x783b4e9c#32, 0xc0eafe9d#32], [0x7945a734#32,
  0x3fbd2b95#32], [0x79c42c65#32, 0x3fa2e336#32], [0x7a98d2c2#32, 0x3f4aef73#32], [0x7c9c3490#32,
  0x3f309e83#32], [0x7dae7426#32, 0x3f4ac6db#32]]

def ASIF_BLOOM1_TAN : W64 := 0x20579830023c6613#64

def ASIF_BLOOM2_TAN : W64 := 0x4cc04d080673a729#64

def as_if_tanf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      ((fsub x x))
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (x)
    <|
  let next1 := fun _ =>
    let r : DF := default
    let sv : DF := default
    let cv : DF := default
    let (r2, r) := (asif_mc_trig_reduce ax)
    let q : W := r2
    let (sv, cv) := (asif_mc_sincos_reduced r)
    let res : DF := (cond ((q &&& 1#32) != 0) (asif_df_div (DF.mk (fneg cv.hi) (fneg cv.lo)) sv) (asif_df_div sv cv))
    let v : W := (fadd res.hi res.lo)
    (v ^^^ sign)
  cond ((((ASIF_BLOOM1_TAN >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_TAN >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_TAN _hi) 0#32)) (some (sign ^^^ (at1 (at2 ASIF_HARD_TAN _hi) 1#32))) none) 30
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_ERFC : List (List W) := [[0x3fac815a#32, 0x3d681349#32], [0x3faf0760#32,
  0x3d59a537#32], [0x3fdf148b#32, 0x3c60a9c3#32], [0x40991821#32, 0x2d691bc0#32], [0x410ca417#32,
  0x05bc9701#32], [0xb76c9f62#32, 0x3f800085#32]]

def ASIF_BLOOM1_ERFC : W64 := 0x0308005002000000#64

def ASIF_BLOOM2_ERFC : W64 := 0x0004804000804040#64

def as_if_erfcf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sign : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0x3f800000#32)
    <|
  cond ((sign != 0) && (BitVec.ule 0x40800000#32 ax))
      (0x40000000#32)
    <|
  cond ((!(sign != 0)) && (BitVec.ule 0x41220000#32 ax))
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x32800000#32)
      (0x3f800000#32)
    <|
  let next1 := fun _ =>
    let fx : W := ax
    cond (BitVec.ult ax 0x3f000000#32)
        (let x2 : DF := (asif_df_2prod fx fx)
        let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
        let p := loop (fun k p =>
            let i : W := 9#32 - BitVec.ofNat 32 k
            let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p x2))
            p
          ) 10 p
        let erf_x : DF := (asif_df_mul_f p x)
        let neg_erf : DF := (DF.mk (fneg erf_x.hi) (fneg erf_x.lo))
        let s : DF := (asif_df_2sum 0x3f800000#32 neg_erf.hi)
        (asif_mc_rto_add3 s.hi s.lo neg_erf.lo))
      <|
    cond ((sign != 0#32) || (BitVec.ult ax 0x3fc00000#32))
        (let seg : W := ((toInt (fmul fx 0x40000000#32)) - 1#32)
        let seg :=
          cond (BitVec.slt seg 0#32)
            (let seg := 0#32
            seg)
            (seg)
        let seg :=
          cond (BitVec.slt 6#32 seg)
            (let seg := 6#32
            seg)
            (seg)
        let u : W := (fsub fx (at1 ASIF_ERF_SEG_M seg))
        let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
        let p := loop (fun k p =>
            let i : W := 10#32 - BitVec.ofNat 32 k
            let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul_f p u))
            p
          ) 11 p
        let res : DF := (cond (sign != 0) (asif_df_add_f p 0x3f800000#32) (asif_df_add_f (DF.mk (fneg p.hi) (fneg p.lo)) 0x3f800000#32))
        (fadd res.hi res.lo))
      <|
    let xp2 : DF := (asif_df_2sum fx 0x40000000#32)
    let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) xp2)
    let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
    let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
    let gp := loop (fun k gp =>
        let i : W := 12#32 - BitVec.ofNat 32 k
        let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
        gp
      ) 13 gp
    let erfcx_v : DF := (asif_df_div gp (DF.mk fx 0x00000000#32))
    let x2 : DF := (asif_df_2prod fx fx)
    let neg_x2 : DF := (DF.mk (fneg x2.hi) (fneg x2.lo))
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled neg_x2)
    let em : DF := r2
    let mag : DF := (asif_df_mul erfcx_v em)
    (asif_mc_scale_df_pow2 mag k)
  cond ((((ASIF_BLOOM1_ERFC >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ERFC >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_ERFC _hi) 0#32)) (some (at1 (at2 ASIF_HARD_ERFC _hi) 1#32)) none) 6
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SINPI : List (List W) := [[0x364d79e0#32, 0x3721616b#32], [0x375d7857#32,
  0x382df133#32], [0x386acaf6#32, 0x393867e5#32], [0x3cc90961#32, 0x3d9dbcc9#32], [0x3d273e15#32,
  0x3e02fdf7#32], [0x3d80c8a4#32, 0x3e48fad5#32]]

def ASIF_BLOOM1_SINPI : W64 := 0x0c00404000000101#64

def ASIF_BLOOM2_SINPI : W64 := 0x2000200808000024#64

def as_if_sinpif_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      ((fsub x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ule 0x4b000000#32 ax)
      (sign)
    <|
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x33000000#32)
        (let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
        let p : DF := (asif_df_mul_f pi_df sx)
        (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
      <|
    let a : W := ax
    let kf : W := (rintf (fmul a 0x40000000#32))
    let q : W := ((toInt kf) &&& 3#32)
    let t : W := (fsub a (fmul 0x3f000000#32 kf))
    cond (feq t 0x00000000#32)
        (cond ((q &&& 1#32) == 0#32)
            (sign)
          <|
        ((sign ^^^ (cond ((q &&& 2#32) != 0) 0x80000000#32 0#32)) ^^^ 0x3f800000#32))
      <|
    let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
    let r : DF := (asif_df_mul_f pi_df t)
    let r := (asif_df_add_f r (fmul t 0xa7772ced#32))
    let sv : DF := default
    let cv : DF := default
    let (sv, cv) := (asif_mc_sincos_reduced r)
    let res : DF := (cond ((q &&& 1#32) != 0) cv sv)
    let v : W := (fadd res.hi res.lo)
    let v :=
      cond ((q &&& 2#32) != 0)
        (let v := (fneg v)
        v)
        (v)
    (v ^^^ sign)
  cond ((((ASIF_BLOOM1_SINPI >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_SINPI >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_SINPI _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_SINPI _hi) 1#32))) none) 6
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_COSPI : List (List W) := [[0x390d23e4#32, 0x3f7fffff#32], [0x398721a7#32,
  0x3f7ffffb#32], [0x3edfcdd7#32, 0x3e48fad5#32]]

def ASIF_BLOOM1_COSPI : W64 := 0x1000000000000820#64

def ASIF_BLOOM2_COSPI : W64 := 0x0000008200100000#64

def as_if_cospif_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      ((fsub x x))
    <|
  cond (BitVec.ule 0x4b800000#32 ax)
      (0x3f800000#32)
    <|
  cond (BitVec.ule 0x4b000000#32 ax)
      ((cond ((ax &&& 1#32) != 0) (fneg 0x3f800000#32) 0x3f800000#32))
    <|
  cond (BitVec.ult ax 0x38800000#32)
      (0x3f800000#32)
    <|
  let next1 := fun _ =>
    let a : W := ax
    let kf : W := (rintf (fmul a 0x40000000#32))
    let q : W := ((toInt kf) &&& 3#32)
    let t : W := (fsub a (fmul 0x3f000000#32 kf))
    cond (feq t 0x00000000#32)
        (cond ((q &&& 1#32) != 0)
            (0x00000000#32)
          <|
        (cond ((q &&& 2#32) != 0) (fneg 0x3f800000#32) 0x3f800000#32))
      <|
    let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
    let r : DF := (asif_df_mul_f pi_df t)
    let sv : DF := default
    let cv : DF := default
    let (sv, cv) := (asif_mc_sincos_reduced r)
    cond (q == 0#32)
        ((fadd cv.hi cv.lo))
      <|
    cond (q == 1#32)
        ((fneg (fadd sv.hi sv.lo)))
      <|
    cond (q == 2#32)
        ((fneg (fadd cv.hi cv.lo)))
      <|
    (fadd sv.hi sv.lo)
  cond ((((ASIF_BLOOM1_COSPI >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_COSPI >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_COSPI _hi) 0#32)) (some (at1 (at2 ASIF_HARD_COSPI _hi) 1#32)) none) 3
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_TANPI : List (List W) := [[0x34145060#32, 0x34e8f895#32], [0x344a79fe#32,
  0x351f0652#32], [0x37c8dd2a#32, 0x389dc217#32], [0x37fb3117#32, 0x38c54919#32], [0x3980c199#32,
  0x3a4a3ff7#32], [0x3bd91ee5#32, 0x3caa8d03#32], [0x3d68fef2#32, 0x3e38f7c0#32], [0x3ebb6201#32,
  0x400eeb19#32]]

def ASIF_BLOOM1_TANPI : W64 := 0x5000018000204900#64

def ASIF_BLOOM2_TANPI : W64 := 0x0020069820020000#64

def as_if_tanpif_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      ((fsub x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ule 0x4b800000#32 ax)
      (sign)
    <|
  cond (BitVec.ule 0x4b000000#32 ax)
      ((sign ^^^ ((ax &&& 1#32) <<< 31)))
    <|
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x33000000#32)
        (let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
        let p : DF := (asif_df_mul_f pi_df sx)
        (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
      <|
    let a : W := ax
    let kf : W := (rintf (fmul a 0x40000000#32))
    let q : W := ((toInt kf) &&& 3#32)
    let t : W := (fsub a (fmul 0x3f000000#32 kf))
    cond (feq t 0x00000000#32)
        (cond ((q &&& 1#32) == 0#32)
            ((sign ^^^ (cond ((q &&& 2#32) != 0) 0x80000000#32 0#32)))
          <|
        ((sign ^^^ (cond ((q &&& 2#32) != 0) 0x80000000#32 0#32)) ^^^ 0x7f800000#32))
      <|
    let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
    let r : DF := (asif_df_mul_f pi_df t)
    let sv : DF := default
    let cv : DF := default
    let (sv, cv) := (asif_mc_sincos_reduced r)
    let res : DF := (cond ((q &&& 1#32) != 0) (asif_df_div (DF.mk (fneg cv.hi) (fneg cv.lo)) sv) (asif_df_div sv cv))
    let v : W := (fadd res.hi res.lo)
    (v ^^^ sign)
  cond ((((ASIF_BLOOM1_TANPI >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_TANPI >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_TANPI _hi) 0#32)) (some (sign ^^^ (at1 (at2 ASIF_HARD_TANPI _hi) 1#32))) none) 8
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_cbrtf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ule 0x7f800000#32 ax)
      ((fadd x x))
    <|
  let e_unbiased : W := default
  let mant : W := default
  let (mant, e_unbiased) :=
    cond (BitVec.ult ax 0x800000#32)
      (let lz : W := ((clz ax) - 8#32)
      let mant := ((ax <<< lz.toNat) &&& 0x7fffff#32)
      let e_unbiased := ((-126#32) - lz)
      (mant, e_unbiased))
      (let mant := (ax &&& 0x7fffff#32)
      let e_unbiased := ((ax >>> 23) - 127#32)
      (mant, e_unbiased))
  let es : W := (e_unbiased + 150#32)
  let q : W := ((es * 0xaaab#32).sshiftRight 17)
  let r : W := (es - (3#32 * q))
  let uz : W := (0x3f800000#32 ||| mant)
  let z : W := uz
  let X : W := (uz + (r <<< 23))
  let z2 : W := (fmul z z)
  let z4 : W := (fmul z2 z2)
  let p01 : W := (fmaf 0x3f71988a#32 z 0x3ee5b47d#32)
  let p23 : W := (fmaf 0x3ec01356#32 z 0xbf27b293#32)
  let p45 : W := (fmaf 0x3cf1a313#32 z 0xbe0e972b#32)
  let p46 : W := (fmaf 0xbb312a6b#32 z2 p45)
  let yz : W := (fmaf p46 z4 (fmaf p23 z2 p01))
  let esc : W := (cond (r == 0#32) 0x3f800000#32 (cond (r == 1#32) 0x3fa14518#32 0x3fcb2ff5#32))
  let y : W := (fmul yz esc)
  let y2_hi : W := (fmul y y)
  let y2_lo : W := (fmaf y y (fneg y2_hi))
  let y3_hi : W := (fmul y2_hi y)
  let y3_lo : W := (fmaf y2_lo y (fmaf y2_hi y (fneg y3_hi)))
  let res : W := (fadd (fsub y3_hi X) y3_lo)
  let inv : W := (fdiv 0x3f800000#32 (fmul 0x40400000#32 y2_hi))
  let delta1 : W := (fmul res inv)
  let res_h : W := (fmaf (fmul (fmul 0x40400000#32 y) delta1) delta1 res)
  let yf : W := (fmaf (fneg res_h) inv y)
  let out_u : W := (yf + ((q - 50#32) <<< 23))
  (out_u ||| sign)

def as_if_rsqrtf_cr (x : W) : W :=
  let ux : W := x
  cond (ux == 0#32)
      (0x7f800000#32)
    <|
  cond (ux == 0x80000000#32)
      (0xff800000#32)
    <|
  cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32))
      ((fadd x x))
    <|
  cond ((ux &&& 0x80000000#32) != 0)
      (0x7fc00000#32)
    <|
  cond (ux == 0x7f800000#32)
      (0x00000000#32)
    <|
  let e : W := default
  let mant : W := default
  let (mant, e) :=
    cond (BitVec.ult ux 0x800000#32)
      (let lz : W := ((clz ux) - 8#32)
      let mant := ((ux <<< lz.toNat) &&& 0x7fffff#32)
      let e := ((-126#32) - lz)
      (mant, e))
      (let mant := (ux &&& 0x7fffff#32)
      let e := ((ux >>> 23) - 127#32)
      (mant, e))
  let k : W := (cond (BitVec.sle 0#32 e) (e.sshiftRight 1) (-(((-e) + 1#32).sshiftRight 1)))
  let odd : W := (e - (2#32 * k))
  let ua : W := (((127#32 + odd) <<< 23) ||| mant)
  let a : W := ua
  let y : W := (0x5f375a86#32 - (ua >>> 1))
  let ha : W := (fmul 0x3f000000#32 a)
  let y := (fmul y (fmaf (fneg ha) (fmul y y) 0x3fc00000#32))
  let y := (fmul y (fmaf (fneg ha) (fmul y y) 0x3fc00000#32))
  let y2_hi : W := (fmul y y)
  let y2_lo : W := (fmaf y y (fneg y2_hi))
  let ay2_hi : W := (fmul a y2_hi)
  let ay2_lo : W := (fmaf a y2_lo (fmaf a y2_hi (fneg ay2_hi)))
  let r : W := (fsub (fsub 0x3f800000#32 ay2_hi) ay2_lo)
  let y := (fmaf (fmul 0x3f000000#32 y) r y)
  let p_hi : W := (fmul y y)
  let p_lo : W := (fmaf y y (fneg p_hi))
  let q_hi : W := (fmul a p_hi)
  let q_lo : W := (fmaf a p_lo (fmaf a p_hi (fneg q_hi)))
  let res : W := (fadd (fsub q_hi 0x3f800000#32) q_lo)
  let yu : W := y
  let y :=
    cond (flt 0x00000000#32 res)
      (let yn : W := (yu - 1#32)
      let h : W := (fmul 0x3f000000#32 (fsub y yn))
      let s_hi : W := (fmul yn yn)
      let s_lo : W := (fmaf yn yn (fneg s_hi))
      let c1 : W := (fmul (fmul 0x40000000#32 yn) h)
      let t_hi : W := (fadd s_hi c1)
      let t_lo : W := (fadd (fadd (fadd (fsub s_hi t_hi) c1) s_lo) (fmul h h))
      let am_hi : W := (fmul a t_hi)
      let am_lo : W := (fmaf a t_lo (fmaf a t_hi (fneg am_hi)))
      let rm : W := (fadd (fsub am_hi 0x3f800000#32) am_lo)
      let y :=
        cond ((flt 0x00000000#32 rm) || ((feq rm 0x00000000#32) && ((yu &&& 1#32) != 0)))
          (let y := yn
          y)
          (y)
      y)
      (let y :=
        cond (flt res 0x00000000#32)
          (let yp : W := (yu + 1#32)
          let h : W := (fmul 0x3f000000#32 (fsub yp y))
          let s_hi : W := (fmul y y)
          let s_lo : W := (fmaf y y (fneg s_hi))
          let c1 : W := (fmul (fmul 0x40000000#32 y) h)
          let t_hi : W := (fadd s_hi c1)
          let t_lo : W := (fadd (fadd (fadd (fsub s_hi t_hi) c1) s_lo) (fmul h h))
          let am_hi : W := (fmul a t_hi)
          let am_lo : W := (fmaf a t_lo (fmaf a t_hi (fneg am_hi)))
          let rm : W := (fadd (fsub am_hi 0x3f800000#32) am_lo)
          let y :=
            cond ((flt rm 0x00000000#32) || ((feq rm 0x00000000#32) && ((yu &&& 1#32) != 0)))
              (let y := yp
              y)
              (y)
          y)
          (y)
      y)
  let out_u : W := y
  let out_e : W := ((out_u >>> 23) - k)
  ((out_e <<< 23) ||| (out_u &&& 0x7fffff#32))

def ASIF_HARD_EXP2M1 : List (List W) := [[0x284ff562#32, 0x28102558#32], [0x2c17c1a1#32,
  0x2bd26105#32], [0x2c96a291#32, 0x2c50d312#32], [0x2d031b50#32, 0x2cb5c0a1#32], [0x2d9b6e47#32,
  0x2d577909#32], [0x2e3ee360#32, 0x2e045049#32], [0x2e4ccf51#32, 0x2e0df69f#32], [0x3078d80d#32,
  0x302c7c49#32], [0x3221cdce#32, 0x31e04ed1#32], [0x35e29887#32, 0x359d1079#32], [0x361350f2#32,
  0x35cc3949#32], [0x36be8574#32, 0x36840f3f#32], [0x39c57484#32, 0x3988e223#32], [0x3c1bcfb8#32,
  0x3bd8b6c5#32], [0x3d1837c5#32, 0x3cd5c293#32], [0x3f0b54b9#32, 0x3eeaa2d9#32], [0xa92b48e2#32,
  0xa8ed7375#32], [0xac205254#32, 0xabde40bf#32], [0xaf79e5f4#32, 0xaf2d375d#32], [0xb1822c12#32,
  0xb13474f9#32], [0xb588ab58#32, 0xb53d76bd#32], [0xb9268ee6#32, 0xb8e6e2cf#32], [0xbd373b48#32,
  0xbcfa1d79#32], [0xbe83a38a#32, 0xbe27274d#32], [0xbec2bf89#32, 0xbe6d5203#32], [0xbed3f2ae#32,
  0xbe7f6d39#32], [0xc0ba2678#32, 0xbf7b75ab#32]]

def ASIF_BLOOM1_EXP2M1 : W64 := 0x92fa0a1110138450#64

def ASIF_BLOOM2_EXP2M1 : W64 := 0x83107418c3700cc8#64

def as_if_exp2m1f_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond ((sign != 0) && (BitVec.ule 0x41c80000#32 ax))
      ((fneg 0x3f800000#32))
    <|
  cond ((!(sign != 0)) && (BitVec.ule 0x43000000#32 ax))
      (0x7f800000#32)
    <|
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x26000000#32)
        (let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let ln2_df : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
        let p : DF := (asif_df_mul_f ln2_df sx)
        (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
      <|
    cond (BitVec.ule ax 0x3e800000#32)
        (let ln2_df : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
        let t : DF := (asif_df_mul_f ln2_df x)
        let t2 : DF := (asif_df_mul t t)
        let th : W := t.hi
        let pt : W := (fmaf th 0x3493f27e#32 0x3638ef1d#32)
        let pt := (fmaf th pt 0x37d00d01#32)
        let pt := (fmaf th pt 0x39500d01#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3ab60b61#32 0xae13e93f#32) (fmul th pt))
        let p := (asif_df_add (DF.mk 0x3c088889#32 0xafeeeeef#32) (asif_df_mul p t))
        let p := (asif_df_add (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (asif_df_mul p t))
        let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul p t))
        let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul p t))
        let res : DF := (asif_df_add t (asif_df_mul t2 p))
        (fadd res.hi res.lo))
      <|
    let kf : W := (rintf (fmul x 0x42800000#32))
    let ki : W := (toInt kf)
    let k : W := (ki.sshiftRight 6)
    let j : W := (ki &&& 63#32)
    let r : W := (fsub x (fmul kf 0x3c800000#32))
    let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
    let pt : W := (fmaf r 0x39218489#32 0x3aaec3ff#32)
    let pt := (fmaf r pt 0x3c1d955b#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul r pt))
    let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul_f p r))
    let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul_f p r))
    let p := (asif_df_mul_f p r)
    let v : DF := (asif_df_add T (asif_df_mul T p))
    cond (BitVec.sle 50#32 k)
        ((asif_mc_scale_df_pow2 v k))
      <|
    let s : W := ((k + 127#32) <<< 23)
    let e2 : DF := (DF.mk (fmul v.hi s) (fmul v.lo s))
    let res : DF := (asif_df_add_f e2 (fneg 0x3f800000#32))
    (fadd res.hi res.lo)
  cond ((((ASIF_BLOOM1_EXP2M1 >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_EXP2M1 >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_EXP2M1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_EXP2M1 _hi) 1#32)) none) 27
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LOG2P1 : List (List W) := [[0x274fbecf#32, 0x2795db49#32], [0x29b63a53#32,
  0x2a037319#32], [0x2d71ae4b#32, 0x2dae55fb#32], [0x31a7676b#32, 0x31f1834d#32], [0x332da1cd#32,
  0x337a7f81#32], [0x3430cf39#32, 0x347f1505#32], [0x348fc973#32, 0x34cf70cd#32], [0x393de8f6#32,
  0x3988fa8d#32], [0x3a484871#32, 0x3a906b21#32], [0x3bfc18e8#32, 0x3c35275f#32], [0x3c709814#32,
  0x3cac4a3d#32], [0x43ff4006#32, 0x410ffa3b#32], [0x447f8006#32, 0x411ffa3b#32], [0x44ffa006#32,
  0x412ffa3b#32], [0x457fb006#32, 0x413ffa3b#32], [0x45ffb806#32, 0x414ffa3b#32], [0x467fbc06#32,
  0x415ffa3b#32], [0x46ffbe06#32, 0x416ffa3b#32], [0x477fbf06#32, 0x417ffa3b#32], [0x47d54916#32,
  0x4185e4ab#32], [0x48554956#32, 0x418de4ab#32], [0x48d54976#32, 0x4195e4ab#32], [0x49554986#32,
  0x419de4ab#32], [0x49d5498e#32, 0x41a5e4ab#32], [0x4a554992#32, 0x41ade4ab#32], [0x4ad54994#32,
  0x41b5e4ab#32], [0x4b554995#32, 0x41bde4ab#32], [0x4d3ad8fc#32, 0x41dc5da1#32], [0x4d9413ec#32,
  0x41e1ae83#32], [0x4df4c10d#32, 0x41e77b45#32], [0x4ebd09e3#32, 0x41f48013#32], [0x506128ee#32,
  0x4207425d#32], [0x528c80e6#32, 0x421889b1#32], [0x52928e33#32, 0x4218c7fd#32], [0xa7a778df#32,
  0xa7f19c7b#32], [0xb1ec8cc6#32, 0xb22aa27b#32], [0xb29258cb#32, 0xb2d32245#32], [0xb30d6fa6#32,
  0xb34c0c99#32], [0xba03465f#32, 0xba3d6fe3#32], [0xbba851b5#32, 0xbbf37584#32], [0xbe610c59#32,
  0xbeb7506b#32]]

def ASIF_BLOOM1_LOG2P1 : W64 := 0x0d6368b9818aada3#64

def ASIF_BLOOM2_LOG2P1 : W64 := 0x41b1ea4b59840eef#64

def asif_mc_log2_df (y : DF) : DF :=
  let uy : W := y.hi
  let e : W := ((uy >>> 23) - 127#32)
  let mant : W := (uy &&& 0x7fffff#32)
  let mh : W := (0x3f800000#32 ||| mant)
  let ml : W := default
  let ml :=
    cond ((BitVec.sle (-126#32) e) && (BitVec.sle e 127#32))
      (let ml := (fmul y.lo ((127#32 - e) <<< 23))
      ml)
      (let ml := (fmul (fmul y.lo ((127#32 - 64#32) <<< 23)) (((127#32 + 64#32) - e) <<< 23))
      ml)
  let idx : W := ((mant + 0x10000#32) >>> 17)
  let invc : W := (at1 ASIF_LOG2_INVC idx)
  let z : DF := (asif_df_add_f (asif_df_mul_f (DF.mk mh ml) invc) (fneg 0x3f800000#32))
  let zh : W := z.hi
  let pt : W := (fmaf zh 0x3e530bb1#32 0xbe76384f#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3e93bb63#32 0xb2710640#32) (fmul zh pt))
  let p := (asif_df_add (DF.mk 0xbeb8aa3b#32 0xb1a57060#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0x3ef6384f#32 0xb1717f01#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0xbf38aa3b#32 0xb2257060#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0x3fb8aa3b#32 0x32a57060#32) (asif_df_mul p z))
  let p := (asif_df_mul p z)
  let L : DF := (DF.mk (at1 ASIF_LOG2_HI idx) (at1 ASIF_LOG2_LO idx))
  let frac : DF := (asif_df_add L p)
  (asif_df_add_f frac (ofInt e))

def as_if_log2p1f_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ult 0xbf800000#32 ux)
      (0x7fc00000#32)
    <|
  cond (ux == 0xbf800000#32)
      (0xff800000#32)
    <|
  cond (ux == 0x7f800000#32)
      (x)
    <|
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x26000000#32)
        (let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let log2e : DF := (DF.mk 0x3fb8aa3b#32 0x32a57060#32)
        let p : DF := (asif_df_mul_f log2e sx)
        (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
      <|
    cond (BitVec.ule ax 0x3e000000#32)
        (let x2 : DF := (asif_df_2prod x x)
        let pt : W := (fmaf x 0xbd924925#32 0x3d9d89d9#32)
        let pt := (fmaf x pt 0xbdaaaaab#32)
        let pt := (fmaf x pt 0x3dba2e8c#32)
        let pt := (fmaf x pt 0xbdcccccd#32)
        let pt := (fmaf x pt 0x3de38e39#32)
        let p : DF := (asif_df_add_f (DF.mk 0xbe000000#32 0x00000000#32) (fmul x pt))
        let p := (asif_df_add (DF.mk 0x3e124925#32 0xb1db6db7#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk (fneg 0x3f000000#32) 0x00000000#32) (asif_df_mul_f p x))
        let ln1p : DF := (asif_df_add (DF.mk x 0x00000000#32) (asif_df_mul x2 p))
        let log2e : DF := (DF.mk 0x3fb8aa3b#32 0x32a57060#32)
        let res : DF := (asif_df_mul ln1p log2e)
        (fadd res.hi res.lo))
      <|
    let y : DF := (cond (BitVec.ule 0x7f000000#32 ax) (DF.mk x 0x00000000#32) (asif_df_2sum 0x3f800000#32 x))
    let res : DF := (asif_mc_log2_df y)
    (fadd res.hi res.lo)
  cond ((((ASIF_BLOOM1_LOG2P1 >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOG2P1 >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOG2P1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOG2P1 _hi) 1#32)) none) 41
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_EXP10M1 : List (List W) := [[0x2c0d8e45#32, 0x2ca2f8d9#32], [0x2c688eb3#32,
  0x2d05deed#32], [0x2f2fc918#32, 0x2fca616d#32], [0x308c5659#32, 0x312191bd#32], [0x320d362c#32,
  0x32a2936d#32], [0x32878b71#32, 0x331c0d35#32], [0x3385f26d#32, 0x341a3651#32], [0x341a766e#32,
  0x34b1d4e9#32], [0x368018f2#32, 0x37137a71#32], [0x3729fb43#32, 0x37c3b361#32], [0x3bde7cc1#32,
  0x3c811495#32], [0x3cda9162#32, 0x3d81c351#32], [0x3dda7ecc#32, 0x3e8e9251#32], [0x3df7de38#32,
  0x3ea48c8e#32], [0x3ee25e60#32, 0x3fe24583#32], [0x4130c914#32, 0x51d08e2f#32], [0x416f5583#32,
  0x584e97fd#32], [0x418f3822#32, 0x5d315b72#32], [0x41bbba0e#32, 0x6677991d#32], [0x41f43bf0#32,
  0x722ac8a9#32], [0x420bf42d#32, 0x79960826#32], [0xabe7e7ba#32, 0xac857ecf#32], [0xac40fb72#32,
  0xacde2dd1#32], [0xad02c566#32, 0xad968e47#32], [0xaf57b2a6#32, 0xaff854d1#32], [0xb4549435#32,
  0xb4f4bd91#32], [0xb69e61fe#32, 0xb736580c#32], [0xb6a23516#32, 0xb73abf41#32], [0xb9df9a10#32,
  0xba80a701#32], [0xbc80c91d#32, 0xbd119e4f#32], [0xbdc2e771#32, 0xbe4981eb#32], [0xbdf69782#32,
  0xbe77f155#32]]

def ASIF_BLOOM1_EXP10M1 : W64 := 0x98841a0a411d787e#64

def ASIF_BLOOM2_EXP10M1 : W64 := 0x8885777ac6923028#64

def as_if_exp10m1f_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond ((sign != 0) && (BitVec.ule 0x41000000#32 ax))
      ((fneg 0x3f800000#32))
    <|
  cond ((!(sign != 0)) && (BitVec.ule 0x421a209b#32 ax))
      (0x7f800000#32)
    <|
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x25000000#32)
        (let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let ln10_df : DF := (DF.mk 0x40135d8e#32 0xb309555d#32)
        let p : DF := (asif_df_mul_f ln10_df sx)
        (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
      <|
    cond (BitVec.ule ax 0x3e000000#32)
        (let ln10_df : DF := (DF.mk 0x40135d8e#32 0xb309555d#32)
        let t : DF := (asif_df_mul_f ln10_df x)
        let t2 : DF := (asif_df_mul t t)
        let th : W := t.hi
        let pt : W := (fmaf th 0x3493f27e#32 0x3638ef1d#32)
        let pt := (fmaf th pt 0x37d00d01#32)
        let pt := (fmaf th pt 0x39500d01#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3ab60b61#32 0xae13e93f#32) (fmul th pt))
        let p := (asif_df_add (DF.mk 0x3c088889#32 0xafeeeeef#32) (asif_df_mul p t))
        let p := (asif_df_add (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (asif_df_mul p t))
        let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul p t))
        let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul p t))
        let res : DF := (asif_df_add t (asif_df_mul t2 p))
        (fadd res.hi res.lo))
      <|
    let log2_10 : DF := (DF.mk 0x40549a78#32 0x33979a37#32)
    let z : DF := (asif_df_mul_f log2_10 x)
    let kf : W := (rintf (fmul z.hi 0x42800000#32))
    let ki : W := (toInt kf)
    let k : W := (ki.sshiftRight 6)
    let j : W := (ki &&& 63#32)
    let r : DF := (asif_df_add_f z (fmul (fneg kf) 0x3c800000#32))
    let rh : W := r.hi
    let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
    let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
    let pt := (fmaf rh pt 0x3c1d955b#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
    let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
    let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
    let p := (asif_df_mul p r)
    let v : DF := (asif_df_add T (asif_df_mul T p))
    cond (BitVec.sle 50#32 k)
        ((asif_mc_scale_df_pow2 v k))
      <|
    let s : W := ((k + 127#32) <<< 23)
    let e10 : DF := (DF.mk (fmul v.hi s) (fmul v.lo s))
    let res : DF := (asif_df_add_f e10 (fneg 0x3f800000#32))
    (fadd res.hi res.lo)
  cond ((((ASIF_BLOOM1_EXP10M1 >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_EXP10M1 >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_EXP10M1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_EXP10M1 _hi) 1#32)) none) 32
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LOG10P1 : List (List W) := [[0x289201de#32, 0x27fda401#32], [0x2b7fb367#32,
  0x2ade1951#32], [0x2cb641fa#32, 0x2c1e4e9b#32], [0x316bfec2#32, 0x30ccfb97#32], [0x31bca4a3#32,
  0x3123da73#32], [0x33350502#32, 0x329d3b49#32], [0x338959fe#32, 0x32ee9aa3#32], [0x399a7c00#32,
  0x390629e5#32], [0x39afe9b4#32, 0x3918c537#32], [0x3c87e665#32, 0x3bea2547#32], [0x3c9177b2#32,
  0x3bfa7c4f#32], [0x3eb0eb43#32, 0x3e03fde3#32], [0x427628e9#32, 0x3fe5e87d#32], [0x42d85020#32,
  0x40026f67#32], [0x43069cce#32, 0x40087799#32], [0x44885214#32, 0x40426f67#32], [0x452f8e51#32,
  0x405cb757#32], [0x4cdee522#32, 0x4101152d#32], [0x50631713#32, 0x4122ed7b#32], [0x50a59bb7#32,
  0x41258cdf#32], [0x526e1992#32, 0x413685c5#32], [0x55c7116b#32, 0x4156fe69#32], [0x575e626b#32,
  0x4166367f#32], [0x5d249129#32, 0x418ef58f#32], [0x5d610fe9#32, 0x41900c01#32], [0x5f3315a3#32,
  0x4198e2cb#32], [0x5fc1d68d#32, 0x419b91b7#32], [0x607be3ab#32, 0x419ee339#32], [0x6307980c#32,
  0x41ab2f6e#32], [0x63ce2f36#32, 0x41af0cb5#32], [0x6617abaf#32, 0x41ba0625#32], [0x69d4545a#32,
  0x41cc0cf1#32], [0x6a581bf5#32, 0x41ce8525#32], [0x6ae18cbf#32, 0x41d113af#32], [0x711016a5#32,
  0x41eed3bd#32], [0x7d594696#32, 0x421506a5#32], [0x7f6362e7#32, 0x4219ebe5#32], [0xa775faca#32,
  0xa6d5a7bb#32], [0xa7f5faca#32, 0xa755a7bb#32], [0xad46b10c#32, 0xacac94d1#32], [0xaf0bdef0#32,
  0xae72fb05#32], [0xb051e173#32, 0xafb64ccf#32], [0xb386c9ec#32, 0xb2ea26ed#32], [0xb5827dc0#32,
  0xb4e2afc3#32], [0xbb529a66#32, 0xbab738db#32], [0xbcd959ca#32, 0xbc3f568f#32], [0xbd301fef#32,
  0xbc9c5dcf#32], [0xbe008794#32, 0xbd6e9637#32]]

def ASIF_BLOOM1_LOG10P1 : W64 := 0x1d867f4acb263962#64

def ASIF_BLOOM2_LOG10P1 : W64 := 0x3ca8029bb2a2be13#64

def as_if_log10p1f_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ult 0xbf800000#32 ux)
      (0x7fc00000#32)
    <|
  cond (ux == 0xbf800000#32)
      (0xff800000#32)
    <|
  cond (ux == 0x7f800000#32)
      (x)
    <|
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x26000000#32)
        (let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let log10e : DF := (DF.mk 0x3ede5bd9#32 0xb22d91af#32)
        let p : DF := (asif_df_mul_f log10e sx)
        (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
      <|
    cond (BitVec.ule ax 0x3e000000#32)
        (let x2 : DF := (asif_df_2prod x x)
        let pt : W := (fmaf x 0xbd924925#32 0x3d9d89d9#32)
        let pt := (fmaf x pt 0xbdaaaaab#32)
        let pt := (fmaf x pt 0x3dba2e8c#32)
        let pt := (fmaf x pt 0xbdcccccd#32)
        let pt := (fmaf x pt 0x3de38e39#32)
        let p : DF := (asif_df_add_f (DF.mk 0xbe000000#32 0x00000000#32) (fmul x pt))
        let p := (asif_df_add (DF.mk 0x3e124925#32 0xb1db6db7#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk (fneg 0x3f000000#32) 0x00000000#32) (asif_df_mul_f p x))
        let ln1p : DF := (asif_df_add (DF.mk x 0x00000000#32) (asif_df_mul x2 p))
        let log10e : DF := (DF.mk 0x3ede5bd9#32 0xb22d91af#32)
        let res : DF := (asif_df_mul ln1p log10e)
        (fadd res.hi res.lo))
      <|
    let y : DF := (cond (BitVec.ule 0x7f000000#32 ax) (DF.mk x 0x00000000#32) (asif_df_2sum 0x3f800000#32 x))
    let l2 : DF := (asif_mc_log2_df y)
    let log10_2 : DF := (DF.mk 0x3e9a209b#32 0xb2760860#32)
    let res : DF := (asif_df_mul l2 log10_2)
    (fadd res.hi res.lo)
  cond ((((ASIF_BLOOM1_LOG10P1 >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOG10P1 >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOG10P1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOG10P1 _hi) 1#32)) none) 48
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_ASINPI : List (List W) := [[0x349ed35f#32, 0x33ca391f#32], [0x37c4c76f#32,
  0x36fa8bff#32], [0x3948d253#32, 0x387fb1a9#32], [0x39f9944d#32, 0x391ee31b#32], [0x3a2b2139#32,
  0x3959e3a3#32], [0x3bd2177e#32, 0x3b05bfdf#32], [0x3d82ffe0#32, 0x3ca6e85f#32], [0x3f030d94#32,
  0x3e2f2c65#32]]

def ASIF_BLOOM1_ASINPI : W64 := 0x0c000400d8020000#64

def ASIF_BLOOM2_ASINPI : W64 := 0x0008204020380040#64

def as_if_asinpif_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult 0x3f800000#32 ax)
      (0x7fc00000#32)
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (ax == 0x3f800000#32)
      ((sign ||| 0x3f000000#32))
    <|
  let next1 := fun _ =>
    let inv_pi : DF := (DF.mk 0x3ea2f983#32 0x325c9c88#32)
    cond (BitVec.ult ax 0x33000000#32)
        (let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let p : DF := (asif_df_mul_f inv_pi sx)
        (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
      <|
    let a : W := ax
    let res : DF := default
    let res :=
      cond (BitVec.ule ax 0x3f000000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let a3 : DF := (asif_df_mul_f a2 a)
        let p : DF := (asif_asin_poly_df a2)
        let as : DF := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
        let res := (asif_df_mul as inv_pi)
        res)
        (let z : W := (fmul (fsub 0x3f800000#32 a) 0x3f000000#32)
        let s : DF := (asif_sqrt_df z)
        let p : DF := (asif_asin_poly_df (DF.mk z 0x00000000#32))
        let s3 : DF := (asif_df_mul_f s z)
        let q : DF := (asif_df_add s (asif_df_mul s3 p))
        let twoq_pi : DF := (asif_df_mul (DF.mk (fmul 0x40000000#32 q.hi) (fmul 0x40000000#32 q.lo)) inv_pi)
        let res := (asif_df_add_f (DF.mk (fneg twoq_pi.hi) (fneg twoq_pi.lo)) 0x3f000000#32)
        res)
    (sign ||| (fadd res.hi res.lo))
  cond ((((ASIF_BLOOM1_ASINPI >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ASINPI >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_ASINPI _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_ASINPI _hi) 1#32))) none) 8
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_acospif_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult 0x3f800000#32 ax)
      (0x7fc00000#32)
    <|
  cond (ax == 0x3f800000#32)
      ((cond (sign != 0) 0x3f800000#32 0x00000000#32))
    <|
  cond (BitVec.ult ax 0x32800000#32)
      (0x3f000000#32)
    <|
  cond (ux == 0x3f019994#32)
      (0x3ea97cf3#32)
    <|
  let inv_pi : DF := (DF.mk 0x3ea2f983#32 0x325c9c88#32)
  let a : W := ax
  cond (BitVec.ule ax 0x3f000000#32)
      (let a2 : DF := (asif_df_2prod a a)
      let a3 : DF := (asif_df_mul_f a2 a)
      let p : DF := (asif_asin_poly_df a2)
      let as : DF := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
      let as_pi : DF := (asif_df_mul as inv_pi)
      cond (sign != 0)
          (let s : DF := (asif_df_2sum 0x3f000000#32 as_pi.hi)
          (asif_mc_rto_add3 s.hi s.lo as_pi.lo))
        <|
      let s : DF := (asif_df_2sum 0x3f000000#32 (fneg as_pi.hi))
      (asif_mc_rto_add3 s.hi s.lo (fneg as_pi.lo)))
    <|
  let z : W := (fmul (fsub 0x3f800000#32 a) 0x3f000000#32)
  let s : DF := (asif_sqrt_df z)
  let p : DF := (asif_asin_poly_df (DF.mk z 0x00000000#32))
  let s3 : DF := (asif_df_mul_f s z)
  let q : DF := (asif_df_add s (asif_df_mul s3 p))
  let twoq_pi : DF := (asif_df_mul (DF.mk (fmul 0x40000000#32 q.hi) (fmul 0x40000000#32 q.lo)) inv_pi)
  cond (!(sign != 0))
      ((fadd twoq_pi.hi twoq_pi.lo))
    <|
  let res : DF := (asif_df_add_f (DF.mk (fneg twoq_pi.hi) (fneg twoq_pi.lo)) 0x3f800000#32)
  (fadd res.hi res.lo)

def ASIF_HARD_ATANPI : List (List W) := [[0x332332e9#32, 0x324fca8f#32], [0x34b05187#32,
  0x33e07ee3#32], [0x35ed58d1#32, 0x35171989#32], [0x37ae3a62#32, 0x36ddd585#32], [0x3c04c410#32,
  0x3b2909ff#32], [0x3eb11e2c#32, 0x3dd91cf5#32], [0x3f693531#32, 0x3e70d331#32]]

def ASIF_BLOOM1_ATANPI : W64 := 0x0100904400008000#64

def ASIF_BLOOM2_ATANPI : W64 := 0x0808000200010180#64

def as_if_atanpif_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ule 0x4c000000#32 ax)
      ((sign ||| 0x3f000000#32))
    <|
  let next1 := fun _ =>
    let inv_pi : DF := (DF.mk 0x3ea2f983#32 0x325c9c88#32)
    cond (BitVec.ult ax 0x33000000#32)
        (let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let p : DF := (asif_df_mul_f inv_pi sx)
        (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
      <|
    let fx : W := ax
    let recip : W := 0#32
    let t : DF := default
    let (recip, t) :=
      cond (flt 0x3f800000#32 fx)
        (let recip := 1#32
        let t := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
        (recip, t))
        (let t := (DF.mk fx 0x00000000#32)
        (recip, t))
    let k : W := (toInt (rintf (fmul t.hi 0x41000000#32)))
    let k :=
      cond (BitVec.slt k 0#32)
        (let k := 0#32
        k)
        (k)
    let k :=
      cond (BitVec.slt 8#32 k)
        (let k := 8#32
        k)
        (k)
    let ck : W := (fmul (ofInt k) 0x3e000000#32)
    let u : DF := default
    let u :=
      cond (k == 0#32)
        (let u := t
        u)
        (let num : DF := (asif_df_add_f t (fneg ck))
        let den : DF := (asif_df_add_f (asif_df_mul_f t ck) 0x3f800000#32)
        let u := (asif_df_div num den)
        u)
    let u2 : DF := (asif_df_mul u u)
    let u2h : W := u2.hi
    let pt : W := (fmaf u2h 0x3d9d89d9#32 0xbdba2e8c#32)
    let pt := (fmaf u2h pt 0x3de38e39#32)
    let p : DF := (asif_df_add_f (DF.mk 0xbe124925#32 0x31db6db7#32) (fmul u2h pt))
    let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul p u2))
    let p := (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p u2))
    let at_u : DF := (asif_df_add u (asif_df_mul (asif_df_mul u u2) p))
    let at_t : DF := (cond (k == 0#32) at_u (asif_df_add (DF.mk (at1 ASIF_ATAN8_HI k) (at1 ASIF_ATAN8_LO k)) at_u))
    let at_pi : DF := (asif_df_mul at_t inv_pi)
    let out_mag : W := default
    let out_mag :=
      cond (recip != 0)
        (let s : DF := (asif_df_2sum 0x3f000000#32 (fneg at_pi.hi))
        let out_mag := (asif_mc_rto_add3 s.hi s.lo (fneg at_pi.lo))
        out_mag)
        (let out_mag := (fadd at_pi.hi at_pi.lo)
        out_mag)
    (sign ||| out_mag)
  cond ((((ASIF_BLOOM1_ATANPI >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ATANPI >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_ATANPI _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_ATANPI _hi) 1#32))) none) 7
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SOFTPLUS : List (List W) := [[0x36ea209e#32, 0x3f317253#32], [0x398b9622#32,
  0x3f317ad1#32], [0x39ea41d0#32, 0x3f3180bd#32], [0x3ad68ba7#32, 0x3f31a7c1#32], [0x3aef7621#32,
  0x3f31adfd#32], [0xb673be9d#32, 0x3f3171f9#32], [0xb8dc1f6f#32, 0x3f316ea7#32], [0xba095059#32,
  0x3f3160ef#32], [0xbf29a208#32, 0x3ed4dc1c#32], [0xc1ae2374#32, 0x2fc18781#32]]

def ASIF_BLOOM1_SOFTPLUS : W64 := 0x0000284008024681#64

def ASIF_BLOOM2_SOFTPLUS : W64 := 0x00204a0240000540#64

def as_if_softplusf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (fle 0x418c0000#32 x)
      (x)
    <|
  cond (fle x (fneg 0x42d00000#32))
      (0x00000000#32)
    <|
  cond (fle x (fneg 0x42180000#32))
      ((as_if_expf_cr x))
    <|
  let next1 := fun _ =>
    let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
    let neg_abs : W := (ax ||| 0x80000000#32)
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk neg_abs 0x00000000#32))
    let em : DF := r2
    let s : W := ((k + 127#32) <<< 23)
    let e : DF := (DF.mk (fmul em.hi s) (fmul em.lo s))
    let ln1pe : DF := default
    let ln1pe :=
      cond (BitVec.ule 0x40000000#32 ax)
        (let e2 : DF := (asif_df_mul e e)
        let eh : W := e.hi
        let pt : W := (fmaf eh 0xbd924925#32 0x3d9d89d9#32)
        let pt := (fmaf eh pt 0xbdaaaaab#32)
        let pt := (fmaf eh pt 0x3dba2e8c#32)
        let pt := (fmaf eh pt 0xbdcccccd#32)
        let pt := (fmaf eh pt 0x3de38e39#32)
        let p : DF := (asif_df_add_f (DF.mk 0xbe000000#32 0x00000000#32) (fmul eh pt))
        let p := (asif_df_add (DF.mk 0x3e124925#32 0xb1db6db7#32) (asif_df_mul p e))
        let p := (asif_df_add (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (asif_df_mul p e))
        let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul p e))
        let p := (asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul p e))
        let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p e))
        let p := (asif_df_add (DF.mk (fneg 0x3f000000#32) 0x00000000#32) (asif_df_mul p e))
        let ln1pe := (asif_df_add e (asif_df_mul e2 p))
        ln1pe)
        (let y : DF := (asif_df_add_f e 0x3f800000#32)
        let l2 : DF := (asif_mc_log2_df y)
        let ln1pe := (asif_df_mul l2 ln2)
        ln1pe)
    cond (flt 0x00000000#32 x)
        (let s0 : DF := (asif_df_2sum x ln1pe.hi)
        (asif_mc_rto_add3 s0.hi s0.lo ln1pe.lo))
      <|
    (fadd ln1pe.hi ln1pe.lo)
  cond ((((ASIF_BLOOM1_SOFTPLUS >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_SOFTPLUS >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_SOFTPLUS _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SOFTPLUS _hi) 1#32)) none) 10
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_logsigmoidf_cr (x : W) : W :=
  let ux : W := x
  cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32))
      ((fadd x x))
    <|
  (fneg (as_if_softplusf_cr (fneg x)))

def ASIF_HARD_MISH : List (List W) := [[0x3718b57b#32, 0x36b74067#32], [0x3745e390#32,
  0x36ed77db#32], [0x3a3ee4fd#32, 0x39e5298f#32], [0x3b5c93b5#32, 0x3b04956f#32], [0x3b64c4d0#32,
  0x3b09844b#32], [0x3ba42d17#32, 0x3b4589a5#32], [0x3cedeca2#32, 0x3c90f65f#32], [0x3e3e521e#32,
  0x3dfab3a3#32], [0x3f193f7f#32, 0x3eee01d1#32], [0x4099733a#32, 0x40996df1#32], [0xb3a00000#32,
  0xb33fffff#32], [0xb427cf36#32, 0xb3c95f0c#32], [0xb4c0aa5f#32, 0xb46732d5#32], [0xb665c851#32,
  0xb609de87#32], [0xb9705ce9#32, 0xb910333b#32], [0xbcdc1787#32, 0xbc82291d#32], [0xbf8cb9fc#32,
  0xbe9d821a#32], [0xc0c19586#32, 0xbc698a47#32], [0xc0cb76f3#32, 0xbc344f7a#32], [0xc1889084#32,
  0xb530c7f8#32], [0xc1ee41a0#32, 0xac73de8c#32], [0xc1f5e671#32, 0xabc19dec#32], [0xc1f88f23#32,
  0xab8c5e24#32], [0xc273f884#32, 0x96750334#32], [0xc297c994#32, 0x8bd7ee98#32]]

def ASIF_BLOOM1_MISH : W64 := 0x5110aa681442c0a1#64

def ASIF_BLOOM2_MISH : W64 := 0xe11300b188701416#64

def as_if_mishf_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sign != 0) 0x80000000#32 x))
    <|
  cond (fle 0x41280000#32 x)
      (x)
    <|
  cond (fle x (fneg 0x42de0000#32))
      (0x80000000#32)
    <|
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x30000000#32)
        (let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let c06 : DF := (DF.mk 0x3f19999a#32 0xb2cccccd#32)
        let p : DF := (asif_df_mul_f c06 sx)
        (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
      <|
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
    let em : DF := r2
    cond (BitVec.sle (-25#32) k)
        (let s : W := ((k + 127#32) <<< 23)
        let e : DF := (DF.mk (fmul em.hi s) (fmul em.lo s))
        let ep2 : DF := (asif_df_add_f e 0x40000000#32)
        let w : DF := (asif_df_mul e ep2)
        let den : DF := (asif_df_add_f w 0x40000000#32)
        let q : DF := (asif_df_div w den)
        let res : DF := (asif_df_mul_f q x)
        (fadd res.hi res.lo))
      <|
    let e_small : DF := (cond (BitVec.sle (-55#32) k) (DF.mk (fmul em.hi ((k + 127#32) <<< 23)) (fmul em.lo ((k + 127#32) <<< 23))) (DF.mk 0x00000000#32 0x00000000#32))
    let num : DF := (asif_df_mul em (asif_df_add_f (DF.mk (fmul 0x3f000000#32 e_small.hi) (fmul 0x3f000000#32 e_small.lo)) 0x3f800000#32))
    let den : DF := (asif_df_add_f (asif_df_add e_small (DF.mk (fmul (fmul 0x3f000000#32 e_small.hi) e_small.hi) 0x00000000#32)) 0x3f800000#32)
    let q : DF := (asif_df_div num den)
    let res : DF := (asif_df_mul_f q x)
    (asif_mc_scale_df_pow2 res k)
  cond ((((ASIF_BLOOM1_MISH >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_MISH >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_MISH _hi) 0#32)) (some (at1 (at2 ASIF_HARD_MISH _hi) 1#32)) none) 25
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_NORMCDF : List (List W) := [[0xbfe180b1#32, 0x3d1ff9d9#32], [0xbfec349a#32,
  0x3d051750#32], [0xc0c7557e#32, 0x2f80e16b#32], [0xc0cf95dc#32, 0x2e407f08#32], [0xc0d807f9#32,
  0x2d012d30#32], [0xc0e64eb0#32, 0x2aad1e75#32], [0xc144a258#32, 0x0688def9#32]]

def ASIF_BLOOM1_NORMCDF : W64 := 0x0021110002010200#64

def ASIF_BLOOM2_NORMCDF : W64 := 0x020888000000c002#64

def as_if_normcdff_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sign : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult ax 0x32800000#32)
      (0x3f000000#32)
    <|
  cond ((!(sign != 0)) && (fle 0x40c00000#32 x))
      (0x3f800000#32)
    <|
  cond ((sign != 0) && (fle x (fneg 0x41680000#32)))
      (0x00000000#32)
    <|
  let next1 := fun _ =>
    let inv_s2 : DF := (DF.mk 0x3f3504f3#32 0x324fe77a#32)
    let fx : W := ax
    let t : DF := (asif_df_mul_f inv_s2 fx)
    cond (flt t.hi 0x3f000000#32)
        (let t2 : DF := (asif_df_mul t t)
        let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
        let p := loop (fun k p =>
            let i : W := 9#32 - BitVec.ofNat 32 k
            let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p t2))
            p
          ) 10 p
        let et : DF := (asif_df_mul p t)
        let h_et : DF := (cond (sign != 0) (DF.mk (fmul (fneg 0x3f000000#32) et.hi) (fmul (fneg 0x3f000000#32) et.lo)) (DF.mk (fmul 0x3f000000#32 et.hi) (fmul 0x3f000000#32 et.lo)))
        let s : DF := (asif_df_2sum 0x3f000000#32 h_et.hi)
        (asif_mc_rto_add3 s.hi s.lo h_et.lo))
      <|
    cond ((!(sign != 0)) || (flt t.hi 0x3fc00000#32))
        (cond (fle 0x40800000#32 t.hi)
            (0x3f800000#32)
          <|
        let seg : W := ((toInt (fmul t.hi 0x40000000#32)) - 1#32)
        let seg :=
          cond (BitVec.slt seg 0#32)
            (let seg := 0#32
            seg)
            (seg)
        let seg :=
          cond (BitVec.slt 6#32 seg)
            (let seg := 6#32
            seg)
            (seg)
        let u : DF := (asif_df_add_f t (fneg (at1 ASIF_ERF_SEG_M seg)))
        let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
        let p := loop (fun k p =>
            let i : W := 10#32 - BitVec.ofNat 32 k
            let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul p u))
            p
          ) 11 p
        let h_p : DF := (cond (sign != 0) (DF.mk (fmul (fneg 0x3f000000#32) p.hi) (fmul (fneg 0x3f000000#32) p.lo)) (DF.mk (fmul 0x3f000000#32 p.hi) (fmul 0x3f000000#32 p.lo)))
        let s : DF := (asif_df_2sum 0x3f000000#32 h_p.hi)
        (asif_mc_rto_add3 s.hi s.lo h_p.lo))
      <|
    let tp2 : DF := (asif_df_add_f t 0x40000000#32)
    let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) tp2)
    let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
    let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
    let gp := loop (fun k gp =>
        let i : W := 12#32 - BitVec.ofNat 32 k
        let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
        gp
      ) 13 gp
    let erfcx_v : DF := (asif_df_div gp t)
    let x2 : DF := (asif_df_2prod fx fx)
    let neg_half_x2 : DF := (DF.mk (fmul (fneg 0x3f000000#32) x2.hi) (fmul (fneg 0x3f000000#32) x2.lo))
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled neg_half_x2)
    let em : DF := r2
    let mag : DF := (asif_df_mul erfcx_v em)
    (asif_mc_scale_df_pow2 mag (k - 1#32))
  cond ((((ASIF_BLOOM1_NORMCDF >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_NORMCDF >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_NORMCDF _hi) 0#32)) (some (at1 (at2 ASIF_HARD_NORMCDF _hi) 1#32)) none) 7
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_ERFCX : List (List W) := [[0x3e723653#32, 0x3f47cc43#32], [0x3f3a8ed5#32,
  0x3f03ce3d#32], [0x3f704786#32, 0x3ee3d215#32], [0x3f8fce4e#32, 0x3ecac84d#32], [0x3febd466#32,
  0x3e8bf17d#32], [0x40322af2#32, 0x3e4423bf#32], [0x40576047#32, 0x3e24ed83#32], [0x40d1ea77#32,
  0x3dae295d#32], [0x41016f41#32, 0x3d8dc3b9#32], [0x419972ac#32, 0x3cf0a21f#32], [0x4a1d88b1#32,
  0x346ab5a7#32], [0x4a4ecf8b#32, 0x3432c90d#32], [0x4a7a083a#32, 0x3413e141#32], [0xbe925671#32,
  0x3fb67ff7#32], [0xc003ef23#32, 0x430bea17#32], [0xc0c7d8c1#32, 0x5c1a3a24#32], [0xc0ce56a8#32,
  0x5dfd2b58#32], [0xc0edeed2#32, 0x67d8b906#32], [0xc0f3f19d#32, 0x69e5370b#32], [0xc113d26a#32,
  0x7d8d68be#32], [0xc1157561#32, 0x7eec79d1#32]]

def ASIF_BLOOM1_ERFCX : W64 := 0x0052ca4689048109#64

def ASIF_BLOOM2_ERFCX : W64 := 0x50062011850078d0#64

def as_if_erfcxf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sign : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sign != 0) 0x7f800000#32 0x00000000#32))
    <|
  cond (BitVec.ult ax 0x32800000#32)
      (0x3f800000#32)
    <|
  cond ((sign != 0) && (fle x (fneg 0x41166666#32)))
      (0x7f800000#32)
    <|
  let next1 := fun _ =>
    let fx : W := ax
    cond ((!(sign != 0)) && (BitVec.ule 0x41200000#32 ax))
        (let inv_spi : DF := (DF.mk 0x3f106ebb#32 0xb2fbd649#32)
        cond (BitVec.ule 0x4c000000#32 ax)
            (let ex : W := ((ax >>> 23) - 127#32)
            let mx : W := ((ax &&& 0x7fffff#32) ||| 0x3f800000#32)
            let q : DF := (asif_df_div inv_spi (DF.mk mx 0x00000000#32))
            (asif_mc_scale_df_pow2 q (-ex)))
          <|
        let z : DF := (asif_df_2prod fx fx)
        let zf : W := z.hi
        let vf : W := 0x00000000#32
        let vf := loop (fun k vf =>
            let k : W := 8#32 - BitVec.ofNat 32 k
            let vf := (fdiv (fsub (ofInt k) 0x3f000000#32) (fadd zf (fdiv (ofInt k) (fadd 0x3f800000#32 vf))))
            vf
          ) 6 vf
        let d2 : DF := (asif_df_add z (asif_df_div (DF.mk 0x40000000#32 0x00000000#32) (asif_df_add_f (DF.mk vf 0x00000000#32) 0x3f800000#32)))
        let v2 : DF := (asif_df_div (DF.mk 0x3fc00000#32 0x00000000#32) d2)
        let d1 : DF := (asif_df_add z (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (asif_df_add_f v2 0x3f800000#32)))
        let v1 : DF := (asif_df_div (DF.mk 0x3f000000#32 0x00000000#32) d1)
        let denom : DF := (asif_df_mul_f (asif_df_add_f v1 0x3f800000#32) fx)
        let q : DF := (asif_df_div inv_spi denom)
        (fadd q.hi q.lo))
      <|
    cond ((!(sign != 0)) && (BitVec.ule 0x3fc00000#32 ax))
        (let xp2 : DF := (asif_df_2sum fx 0x40000000#32)
        let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) xp2)
        let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
        let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
        let gp := loop (fun k gp =>
            let i : W := 12#32 - BitVec.ofNat 32 k
            let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
            gp
          ) 13 gp
        let q : DF := (asif_df_div gp (DF.mk fx 0x00000000#32))
        (fadd q.hi q.lo))
      <|
    cond (BitVec.ult ax 0x3fc00000#32)
        (let erfc_x : DF := default
        let next2 := fun erfc_x =>
          let x2 : DF := (asif_df_2prod fx fx)
          let k : W := 0#32
          let (r3, k) := (asif_exp_df_scaled x2)
          let em : DF := r3
          let prod : DF := (asif_df_mul erfc_x em)
          (asif_mc_scale_df_pow2 prod k)
        cond (BitVec.ult ax 0x3f000000#32)
            (let x2 : DF := (asif_df_2prod fx fx)
            let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
            let p := loop (fun k p =>
                let i : W := 9#32 - BitVec.ofNat 32 k
                let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p x2))
                p
              ) 10 p
            let ex_erf : DF := (asif_df_mul_f p x)
            cond (BitVec.ult ax 0x3d800000#32)
                (let c16 : DF := (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32)
                let ep : DF := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul x2 (asif_df_add_f c16 (fmul x2.hi 0x3d2aaaab#32))))
                let ep := (asif_df_add_f (asif_df_mul x2 ep) 0x3f800000#32)
                let em1 : DF := (asif_df_mul x2 ep)
                let term : DF := (asif_df_add em1 (DF.mk (fneg ex_erf.hi) (fneg ex_erf.lo)))
                let term := (asif_df_add term (asif_df_mul (DF.mk (fneg ex_erf.hi) (fneg ex_erf.lo)) em1))
                let s : DF := (asif_df_2sum 0x3f800000#32 term.hi)
                (asif_mc_rto_add3 s.hi s.lo term.lo))
              <|
            let erfc_x := (asif_df_add_f (DF.mk (fneg ex_erf.hi) (fneg ex_erf.lo)) 0x3f800000#32)
            next2 erfc_x)
          <|
        let seg : W := ((toInt (fmul fx 0x40000000#32)) - 1#32)
        let seg :=
          cond (BitVec.slt seg 0#32)
            (let seg := 0#32
            seg)
            (seg)
        let seg :=
          cond (BitVec.slt 6#32 seg)
            (let seg := 6#32
            seg)
            (seg)
        let u : W := (fsub fx (at1 ASIF_ERF_SEG_M seg))
        let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
        let p := loop (fun k p =>
            let i : W := 10#32 - BitVec.ofNat 32 k
            let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul_f p u))
            p
          ) 11 p
        let erfc_x := (cond (sign != 0) (asif_df_add_f p 0x3f800000#32) (asif_df_add_f (DF.mk (fneg p.hi) (fneg p.lo)) 0x3f800000#32))
        next2 erfc_x)
      <|
    let x2 : DF := (asif_df_2prod fx fx)
    let k : W := 0#32
    let (r4, k) := (asif_exp_df_scaled x2)
    let em : DF := r4
    cond (fle 0x40c00000#32 fx)
        ((asif_mc_scale_df_pow2 em (k + 1#32)))
      <|
    let xp2 : DF := (asif_df_2sum fx 0x40000000#32)
    let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) xp2)
    let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
    let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
    let gp := loop (fun k gp =>
        let i : W := 12#32 - BitVec.ofNat 32 k
        let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
        gp
      ) 13 gp
    let erfcx_pos : DF := (asif_df_div gp (DF.mk fx 0x00000000#32))
    let inv_sc : W := ((127#32 - (k + 1#32)) <<< 23)
    let sub : DF := (DF.mk (fmul (fneg erfcx_pos.hi) inv_sc) (fmul (fneg erfcx_pos.lo) inv_sc))
    let res : DF := (asif_df_add em sub)
    (asif_mc_scale_df_pow2 res (k + 1#32))
  cond ((((ASIF_BLOOM1_ERFCX >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ERFCX >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found5 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_ERFCX _hi) 0#32)) (some (at1 (at2 ASIF_HARD_ERFCX _hi) 1#32)) none) 21
      match found5 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def asif_eval_erf_pos_df (y : W) : DF :=
  cond (flt y 0x3f000000#32)
      (let y2 : DF := (asif_df_2prod y y)
      let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
      let p := loop (fun k p =>
          let i : W := 9#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p y2))
          p
        ) 10 p
      (asif_df_mul_f p y))
    <|
  let seg : W := ((toInt (fmul y 0x40000000#32)) - 1#32)
  let seg :=
    cond (BitVec.slt seg 0#32)
      (let seg := 0#32
      seg)
      (seg)
  let seg :=
    cond (BitVec.slt 6#32 seg)
      (let seg := 6#32
      seg)
      (seg)
  let u : W := (fsub y (at1 ASIF_ERF_SEG_M seg))
  let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
  let p := loop (fun k p =>
      let i : W := 10#32 - BitVec.ofNat 32 k
      let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul_f p u))
      p
    ) 11 p
  p

def asif_eval_erfcx_pos_df (y : W) : DF :=
  cond (flt y 0x41200000#32)
      (let yp2 : DF := (asif_df_2sum y 0x40000000#32)
      let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) yp2)
      let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
      let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
      let gp := loop (fun k gp =>
          let i : W := 12#32 - BitVec.ofNat 32 k
          let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
          gp
        ) 13 gp
      (asif_df_div gp (DF.mk y 0x00000000#32)))
    <|
  let inv_spi : DF := (DF.mk 0x3f106ebb#32 0xb2fbd649#32)
  let z : DF := (asif_df_2prod y y)
  let zf : W := z.hi
  let vf : W := 0x00000000#32
  let vf := loop (fun k vf =>
      let k : W := 8#32 - BitVec.ofNat 32 k
      let vf := (fdiv (fsub (ofInt k) 0x3f000000#32) (fadd zf (fdiv (ofInt k) (fadd 0x3f800000#32 vf))))
      vf
    ) 6 vf
  let d2 : DF := (asif_df_add z (asif_df_div (DF.mk 0x40000000#32 0x00000000#32) (asif_df_add_f (DF.mk vf 0x00000000#32) 0x3f800000#32)))
  let v2 : DF := (asif_df_div (DF.mk 0x3fc00000#32 0x00000000#32) d2)
  let d1 : DF := (asif_df_add z (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (asif_df_add_f v2 0x3f800000#32)))
  let v1 : DF := (asif_df_div (DF.mk 0x3f000000#32 0x00000000#32) d1)
  let denom : DF := (asif_df_mul_f (asif_df_add_f v1 0x3f800000#32) y)
  (asif_df_div inv_spi denom)

def asif_erfcinv_guess (mq : W) (eq : W) : W :=
  let w : W := (fsub (fneg (as_if_logf_cr mq)) (fmul (ofInt eq) 0x3f317218#32))
  let s : W := (sqrtf w)
  cond (fle s 0x40400000#32)
      (let u : W := (fsub s 0x400570a4#32)
      let p : W := (fneg 0x3862fe33#32)
      let p := (fmaf p u 0x393fa072#32)
      let p := (fmaf p u (fneg 0x39d9ec25#32))
      let p := (fmaf p u 0x3a819c61#32)
      let p := (fmaf p u (fneg 0x3b0f9380#32))
      let p := (fmaf p u 0x3b869a93#32)
      let p := (fmaf p u (fneg 0x3bb726c0#32))
      let p := (fmaf p u (fneg 0x3a3db389#32))
      let p := (fmaf p u 0x3f86580c#32)
      let p := (fmaf p u 0x3fe0f292#32)
      p)
    <|
  let u : W := (fsub (fdiv 0x3f800000#32 s) 0x3e5eb852#32)
  let p : W := 0x43084d13#32
  let p := (fmaf p u (fneg 0x422bb871#32))
  let p := (fmaf p u 0x41123785#32)
  let p := (fmaf p u (fneg 0x405adb27#32))
  let p := (fmaf p u 0x3fc2d678#32)
  let p := (fmaf p u (fneg 0x3f66f573#32))
  let p := (fmaf p u 0x3f35cb3a#32)
  let p := (fmaf p u (fneg 0x3ead08b7#32))
  let p := (fmaf p u (fneg 0x3eb6626c#32))
  let p := (fmaf p u 0x3f7322da#32)
  (fmul p s)

def asif_erfcinv_tail_df (mq : W) (eq : W) : DF :=
  let y0 : W := (asif_erfcinv_guess mq eq)
  let half_spi : DF := (DF.mk 0x3f62dfc5#32 0xb2e4b109#32)
  let y0_2 : DF := (asif_df_2prod y0 y0)
  let k : W := 0#32
  let (r1, k) := (asif_exp_df_scaled y0_2)
  let em : DF := r1
  cond (flt y0 0x3fc00000#32)
      (let erf_y : DF := (asif_eval_erf_pos_df y0)
      let erfc_y : DF := (asif_df_add_f (DF.mk (fneg erf_y.hi) (fneg erf_y.lo)) 0x3f800000#32)
      let qf : W := (fmul mq ((eq + 127#32) <<< 23))
      let diff : DF := (asif_df_add_f erfc_y (fneg qf))
      let prod : DF := (asif_df_mul half_spi (asif_df_mul em diff))
      let sc : W := ((k + 127#32) <<< 23)
      let d : DF := (DF.mk (fmul prod.hi sc) (fmul prod.lo sc))
      let h : DF := (asif_df_mul d (asif_df_add_f (asif_df_mul_f d y0) 0x3f800000#32))
      (asif_df_add_f h y0))
    <|
  let ex_y : DF := (asif_eval_erfcx_pos_df y0)
  let mq_em : DF := (asif_df_mul_f em mq)
  let net_e : W := (eq + k)
  let sc : W := ((net_e + 127#32) <<< 23)
  let q_exp : DF := (DF.mk (fmul mq_em.hi sc) (fmul mq_em.lo sc))
  let diff : DF := (asif_df_add ex_y (DF.mk (fneg q_exp.hi) (fneg q_exp.lo)))
  let d : DF := (asif_df_mul half_spi diff)
  let h : DF := (asif_df_mul d (asif_df_add_f (asif_df_mul_f d y0) 0x3f800000#32))
  (asif_df_add_f h y0)

def asif_erfinv_central_df (fx_df : DF) : DF :=
  let fx : W := fx_df.hi
  let x2 : W := (fmul fx fx)
  let u : W := (fsub x2 0x3e900000#32)
  let p : W := 0x3f3e1c68#32
  let p := (fmaf p u 0x3f19c5d2#32)
  let p := (fmaf p u 0x3eb143e3#32)
  let p := (fmaf p u 0x3e9664dc#32)
  let p := (fmaf p u 0x3e888ca8#32)
  let p := (fmaf p u 0x3e776f9f#32)
  let p := (fmaf p u 0x3e6e1959#32)
  let p := (fmaf p u 0x3e7ee7eb#32)
  let p := (fmaf p u 0x3eaa2728#32)
  let p := (fmaf p u 0x3f76ca1f#32)
  let y0 : W := (fmul fx p)
  let half_spi : DF := (DF.mk 0x3f62dfc5#32 0xb2e4b109#32)
  let erf_y : DF := (asif_eval_erf_pos_df y0)
  let diff : DF := (asif_df_add fx_df (DF.mk (fneg erf_y.hi) (fneg erf_y.lo)))
  let y0_2 : DF := (asif_df_2prod y0 y0)
  let k : W := 0#32
  let (r1, k) := (asif_exp_df_scaled y0_2)
  let em : DF := r1
  let sc : W := ((k + 127#32) <<< 23)
  let d : DF := (asif_df_mul half_spi (asif_df_mul em diff))
  let d := { d with hi := (fmul d.hi sc) }
  let d := { d with lo := (fmul d.lo sc) }
  let h : DF := (asif_df_mul d (asif_df_add_f (asif_df_mul_f d y0) 0x3f800000#32))
  (asif_df_add_f h y0)

def ASIF_HARD_ERFINV : List (List W) := [[0x3487e269#32, 0x3470d94f#32], [0x34f1adc8#32,
  0x34d62eab#32], [0x357fb100#32, 0x356299c1#32], [0x39ba80cf#32, 0x39a548bd#32], [0x3a599421#32,
  0x3a40d2f7#32], [0x3e28c827#32, 0x3e16a8b9#32]]

def ASIF_BLOOM1_ERFINV : W64 := 0x8100008080900000#64

def ASIF_BLOOM2_ERFINV : W64 := 0x0000005000011210#64

def as_if_erfinvf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sign : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x3f800000#32 ax)
      (0x7fc00000#32)
    <|
  cond (ax == 0x3f800000#32)
      ((sign ||| 0x7f800000#32))
    <|
  cond (ax == 0#32)
      (x)
    <|
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x39800000#32)
        (let half_spi : DF := (DF.mk 0x3f62dfc5#32 0xb2e4b109#32)
        let ex : W := default
        let mx : W := default
        let (ex, mx) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let ex := ((-126#32) - lz)
            let mx := (((ax <<< lz.toNat) &&& 0x7fffff#32) ||| 0x3f800000#32)
            (ex, mx))
            (let ex := ((ax >>> 23) - 127#32)
            let mx := ((ax &&& 0x7fffff#32) ||| 0x3f800000#32)
            (ex, mx))
        let v : DF := (asif_df_mul_f half_spi mx)
        let v :=
          cond (BitVec.ule 0x33000000#32 ax)
            (let fx : W := ax
            let t : W := (fmul (fmul fx fx) 0x3e860a92#32)
            let v := (asif_df_add v (asif_df_mul_f v t))
            v)
            (v)
        let mag : W := (asif_mc_scale_df_pow2 v ex)
        (sign ||| mag))
      <|
    let fx : W := ax
    let res : DF := default
    let res :=
      cond (BitVec.ule ax 0x3f400000#32)
        (let res := (asif_erfinv_central_df (DF.mk fx 0x00000000#32))
        res)
        (let q : W := (fsub 0x3f800000#32 fx)
        let uq : W := q
        let eq : W := ((uq >>> 23) - 127#32)
        let mq : W := ((uq &&& 0x7fffff#32) ||| 0x3f800000#32)
        let res := (asif_erfcinv_tail_df mq eq)
        res)
    let mag : W := (fadd res.hi res.lo)
    (sign ||| mag)
  cond ((((ASIF_BLOOM1_ERFINV >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ERFINV >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_ERFINV _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_ERFINV _hi) 1#32))) none) 6
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_NDTRI : List (List W) := [[0x005ec673#32, 0xc14f916c#32], [0x00d7b0ec#32,
  0xc14e8ead#32], [0x065890ba#32, 0xc144efdd#32], [0x094e37f9#32, 0xc13f8e75#32], [0x0af03507#32,
  0xc13c922f#32], [0x0c4cf2dd#32, 0xc139f6d1#32], [0x0f854e46#32, 0xc133d22b#32], [0x10e4dd0b#32,
  0xc131141d#32], [0x15e77484#32, 0xc126d469#32], [0x17fcaa8c#32, 0xc1226c3b#32], [0x20119fb0#32,
  0xc10fd803#32], [0x20af193b#32, 0xc10e4aeb#32], [0x22c13209#32, 0xc1091913#32], [0x25390ae1#32,
  0xc102a483#32], [0x284f5cb2#32, 0xc0f43d8f#32], [0x2931eb26#32, 0xc0ef1a42#32], [0x2aa7a4ae#32,
  0xc0e67297#32], [0x2de71f49#32, 0xc0d20861#32], [0x30585118#32, 0xc0c12bdd#32], [0x368db13f#32,
  0xc08e839f#32], [0x38863b58#32, 0xc07522cf#32], [0x392ec065#32, 0xc065a0ab#32], [0x3c7fa136#32,
  0xc009e287#32], [0x3cc2a8d6#32, 0xbffda4fd#32], [0x3e596fa1#32, 0xbf4c5f44#32]]

def ASIF_BLOOM1_NDTRI : W64 := 0x020946211a88138c#64

def ASIF_BLOOM2_NDTRI : W64 := 0x0348899018723406#64

def as_if_normcdfinvf_cr (p : W) : W :=
  let up : W := p
  cond ((up &&& 0x7fffffff#32) == 0#32)
      (0xff800000#32)
    <|
  cond (BitVec.ult 0x3f800000#32 up)
      (0x7fc00000#32)
    <|
  cond (up == 0x3f800000#32)
      (0x7f800000#32)
    <|
  cond (up == 0x3f000000#32)
      (0x00000000#32)
    <|
  let next1 := fun _ =>
    let sign : W := (cond (BitVec.ult up 0x3f000000#32) 0x80000000#32 0#32)
    let s2 : DF := (DF.mk 0x3fb504f3#32 0x32cfe77a#32)
    cond ((BitVec.ule 0x3e000000#32 up) && (BitVec.ule up 0x3f600000#32))
        (let fx_df : DF := (cond (BitVec.ult up 0x3f000000#32) (asif_df_2sum 0x3f800000#32 (fmul (fneg 0x40000000#32) p)) (asif_df_2sum (fmul 0x40000000#32 p) (fneg 0x3f800000#32)))
        let ev : DF := default
        let ev :=
          cond (BitVec.ult fx_df.hi 0x39800000#32)
            (let half_spi : DF := (DF.mk 0x3f62dfc5#32 0xb2e4b109#32)
            let ev := (asif_df_mul half_spi fx_df)
            let ev :=
              cond (BitVec.ule 0x33000000#32 fx_df.hi)
                (let t : W := (fmul (fmul fx_df.hi fx_df.hi) 0x3e860a92#32)
                let ev := (asif_df_add ev (asif_df_mul_f ev t))
                ev)
                (ev)
            ev)
            (let ev := (asif_erfinv_central_df fx_df)
            ev)
        let res : DF := (asif_df_mul s2 ev)
        let mag : W := (fadd res.hi res.lo)
        (sign ||| mag))
      <|
    let r : W := (cond (BitVec.ult up 0x3f000000#32) p (fsub 0x3f800000#32 p))
    let ur : W := r
    let eq : W := default
    let mq : W := default
    let (eq, mq) :=
      cond (BitVec.ult ur 0x800000#32)
        (let lz : W := ((clz ur) - 8#32)
        let eq := (((-126#32) - lz) + 1#32)
        let mq := (((ur <<< lz.toNat) &&& 0x7fffff#32) ||| 0x3f800000#32)
        (eq, mq))
        (let eq := (((ur >>> 23) - 127#32) + 1#32)
        let mq := ((ur &&& 0x7fffff#32) ||| 0x3f800000#32)
        (eq, mq))
    let t : DF := (asif_erfcinv_tail_df mq eq)
    let res : DF := (asif_df_mul s2 t)
    let mag : W := (fadd res.hi res.lo)
    (sign ||| mag)
  cond ((((ASIF_BLOOM1_NDTRI >>> ((up * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_NDTRI >>> ((up * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (up == (at1 (at2 ASIF_HARD_NDTRI _hi) 0#32)) (some (at1 (at2 ASIF_HARD_NDTRI _hi) 1#32)) none) 25
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_rcbrtf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sign : W := (ux &&& 0x80000000#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond (BitVec.ult 0x7f800000#32 ax)
          (0x7fc00000#32)
        <|
      sign)
    <|
  cond (ax == 0#32)
      ((sign ||| 0x7f800000#32))
    <|
  let e : W := default
  let m : W := default
  let (e, m) :=
    cond (BitVec.ult ax 0x800000#32)
      (let lz : W := ((clz ax) - 8#32)
      let e := ((-126#32) - lz)
      let m := (((ax <<< lz.toNat) &&& 0x7fffff#32) ||| 0x3f800000#32)
      (e, m))
      (let e := ((ax >>> 23) - 127#32)
      let m := ((ax &&& 0x7fffff#32) ||| 0x3f800000#32)
      (e, m))
  let es : W := (e + 150#32)
  let q : W := ((es * 0xaaab#32).sshiftRight 17)
  let r : W := (es - (3#32 * q))
  let X : W := (fmul m (cond (r == 0#32) 0x3f800000#32 (cond (r == 1#32) 0x40000000#32 0x40800000#32)))
  let m2 : W := (fmul m m)
  let p01 : W := (fmaf 0xbffc6c70#32 m 0x3ff03567#32)
  let p23 : W := (fmaf 0xbfa0459b#32 m 0x3ffa16b7#32)
  let p45 : W := (fmaf 0xbddc2a58#32 m 0x3efb7aad#32)
  let p46 : W := (fmaf 0x3c24eee1#32 m2 p45)
  let y0 : W := (fmaf (fmaf p46 m2 p23) m2 p01)
  let sr : W := (cond (r == 0#32) 0x3f800000#32 (cond (r == 1#32) 0x3f4b2ff5#32 0x3f214518#32))
  let y0 := (fmul y0 sr)
  let r0 : W := (fmaf X (fmul (fmul y0 y0) y0) (fneg 0x3f800000#32))
  let y1 : W := (fmaf (fmul (fneg y0) 0x3eaaaaab#32) r0 y0)
  let y2 : DF := (asif_df_2prod y1 y1)
  let y3 : DF := (asif_df_mul_f y2 y1)
  let xy3 : DF := (asif_df_mul_f y3 X)
  let res : DF := (asif_df_add_f xy3 (fneg 0x3f800000#32))
  let third : DF := (DF.mk 0x3eaaaaab#32 0xb22aaaab#32)
  let d1 : DF := (asif_df_mul (asif_df_mul_f third y1) res)
  let step : DF := (asif_df_mul_f d1 (fmaf (fneg 0x3f2aaaab#32) res.hi 0x3f800000#32))
  let s : DF := (asif_df_2sum y1 (fneg step.hi))
  let yf : W := (asif_mc_rto_add3 s.hi s.lo (fneg step.lo))
  let out_u : W := (yf + ((50#32 - q) <<< 23))
  (sign ||| out_u)

def ASIF_HARD_ERFCINV : List (List W) := [[0x007bc784#32, 0x4113244d#32], [0x01c0a915#32,
  0x41118d3d#32], [0x01fc29b5#32, 0x411150f5#32], [0x03c4f7f5#32, 0x410f1687#32], [0x0439f257#32,
  0x410e8597#32], [0x0993a93e#32, 0x4107c397#32], [0x0a741cca#32, 0x4106a3bf#32], [0x0d74ce27#32,
  0x4102a6fb#32], [0x0ee622d2#32, 0x4100ace3#32], [0x0f53a1ac#32, 0x41001289#32], [0x1120a4fd#32,
  0x40fb24cd#32], [0x15059dca#32, 0x40f00f7b#32], [0x154c179f#32, 0x40ef29c7#32], [0x1d6bb018#32,
  0x40d60661#32], [0x1f50f4bd#32, 0x40cfa7f9#32], [0x20dd7d62#32, 0x40ca6161#32], [0x2572ea2e#32,
  0x40b9e731#32], [0x2742fab0#32, 0x40b2d789#32], [0x27d77804#32, 0x40b097ad#32], [0x284e2364#32,
  0x40aebb2d#32], [0x2b504980#32, 0x40a247b7#32], [0x2bb362d7#32, 0x40a0966b#32], [0x2f88a505#32,
  0x408f2efd#32], [0x2ffe22b3#32, 0x408d0027#32], [0x302dcfed#32, 0x408be2dd#32], [0x341ef2e1#32,
  0x406dd04f#32], [0x34247c90#32, 0x406d873f#32], [0x35fb327c#32, 0x4057b8bd#32], [0x3b579233#32,
  0x400504b3#32], [0x3ccf1039#32, 0x3fca7beb#32], [0x3cd3c250#32, 0x3fc9b29b#32], [0x3deb865c#32,
  0x3f8ea707#32]]

def ASIF_BLOOM1_ERFCINV : W64 := 0xafa52a28080e5e96#64

def ASIF_BLOOM2_ERFCINV : W64 := 0x17528046198cd6a9#64

def as_if_erfcinvf_cr (x : W) : W :=
  let ux : W := x
  cond ((ux &&& 0x7fffffff#32) == 0#32)
      (0x7f800000#32)
    <|
  cond (BitVec.ult 0x40000000#32 ux)
      (0x7fc00000#32)
    <|
  cond (ux == 0x40000000#32)
      (0xff800000#32)
    <|
  cond (ux == 0x3f800000#32)
      (0x00000000#32)
    <|
  let next1 := fun _ =>
    let sign : W := (cond (BitVec.ult 0x3f800000#32 ux) 0x80000000#32 0#32)
    cond ((BitVec.ule 0x3e800000#32 ux) && (BitVec.ule ux 0x3fe00000#32))
        (let fx_df : DF := (cond (BitVec.ult ux 0x3f800000#32) (asif_df_2sum 0x3f800000#32 (fneg x)) (asif_df_2sum x (fneg 0x3f800000#32)))
        let ev : DF := default
        let ev :=
          cond (BitVec.ult fx_df.hi 0x39800000#32)
            (let half_spi : DF := (DF.mk 0x3f62dfc5#32 0xb2e4b109#32)
            let ev := (asif_df_mul half_spi fx_df)
            let ev :=
              cond (BitVec.ule 0x33000000#32 fx_df.hi)
                (let t : W := (fmul (fmul fx_df.hi fx_df.hi) 0x3e860a92#32)
                let ev := (asif_df_add ev (asif_df_mul_f ev t))
                ev)
                (ev)
            ev)
            (let ev := (asif_erfinv_central_df fx_df)
            ev)
        let mag : W := (fadd ev.hi ev.lo)
        (sign ||| mag))
      <|
    let q : W := (cond (BitVec.ult ux 0x3f800000#32) x (fsub 0x40000000#32 x))
    let uq : W := q
    let eq : W := default
    let mq : W := default
    let (eq, mq) :=
      cond (BitVec.ult uq 0x800000#32)
        (let lz : W := ((clz uq) - 8#32)
        let eq := ((-126#32) - lz)
        let mq := (((uq <<< lz.toNat) &&& 0x7fffff#32) ||| 0x3f800000#32)
        (eq, mq))
        (let eq := ((uq >>> 23) - 127#32)
        let mq := ((uq &&& 0x7fffff#32) ||| 0x3f800000#32)
        (eq, mq))
    let res : DF := (asif_erfcinv_tail_df mq eq)
    let mag : W := (fadd res.hi res.lo)
    (sign ||| mag)
  cond ((((ASIF_BLOOM1_ERFCINV >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_ERFCINV >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_ERFCINV _hi) 0#32)) (some (at1 (at2 ASIF_HARD_ERFCINV _hi) 1#32)) none) 32
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def asif_tgamma_25_df (t : DF) : DF :=
  let p : W := 0x345ae57d#32
  let p := (fmaf p t.hi 0xb507d6af#32)
  let p := (fmaf p t.hi 0x358f4843#32)
  let p := (fmaf p t.hi 0xb6295de3#32)
  let p := (fmaf p t.hi 0x36f38409#32)
  let r : DF := (DF.mk p 0x00000000#32)
  let chi : List W := [0x3faa27d3#32, 0x3f6f4ac3#32, 0x3f279127#32, 0x3e81fb69#32, 0x3de09c5c#32, 0x3ce854de#32, 0x3c2a44e6#32, 0x3ad2af68#32, 0x3a45c7e7#32, 0x36844d8b#32, 0x38809e08#32, 0xb756eba5#32]
  let clo : List W := [0x33547b39#32, 0xb0e58f6a#32, 0xb2b481fe#32, 0x327a4f0a#32, 0x31149335#32, 0x2f9450cb#32, 0x2f55ce2b#32, 0x2e11982b#32, 0x2ddc96c3#32, 0xa7b7f05a#32, 0x2c4af30f#32, 0xa9efe3d4#32]
  let r := loop (fun k r =>
      let i : W := 11#32 - BitVec.ofNat 32 k
      let r := (asif_df_add (asif_df_mul r t) (DF.mk (at1 chi i) (at1 clo i)))
      r
    ) 12 r
  r

def asif_tgamma_pos_df (y : DF) : DF × W :=
  let sc : W := default
  let k : W := ((toInt (floorf y.hi)) - 2#32)
  let t : DF := (asif_df_add_f (asif_df_add_f y (fneg (ofInt (k + 2#32)))) (fneg 0x3f000000#32))
  let g : DF := (asif_tgamma_25_df t)
  let s : W := 0#32
  let (g, s) :=
    cond (BitVec.slt k 0#32)
      (let d : DF := (DF.mk 0x3f800000#32 0x00000000#32)
      let d := loop (fun k d =>
          let j : W := BitVec.ofNat 32 k
          let d := (asif_df_mul d (asif_df_add_f y (ofInt j)))
          d
        ) (steps 0#32 (-k)) d
      let g := (asif_df_div g d)
      (g, s))
      (let (g, s) :=
        cond (BitVec.slt 0#32 k)
          (let (g, s) := loop (fun k (g, s) =>
              let j : W := 1#32 + BitVec.ofNat 32 k
              let g := (asif_df_mul g (asif_df_add_f y (fneg (ofInt j))))
              let (g, s) :=
                cond (flt 0x5f800000#32 g.hi)
                  (let g := { g with hi := (fmul g.hi 0x1f800000#32) }
                  let g := { g with lo := (fmul g.lo 0x1f800000#32) }
                  let s := (s + 64#32)
                  (g, s))
                  ((g, s))
              (g, s)
            ) (stepsTo 1#32 k) (g, s)
          (g, s))
          ((g, s))
      (g, s))
  let sc := s
  (g, sc)

def asif_tgamma_sinpi_half_df (r : W) : DF :=
  let pi : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
  let ar : W := (fabsf r)
  cond (fle ar 0x3e800000#32)
      (let z : DF := (asif_df_mul_f pi r)
      let z2 : DF := (asif_df_mul z z)
      let p : W := 0x2f309231#32
      let p := (fmaf p z2.hi (fneg 0x32d7322b#32))
      let p := (fmaf p z2.hi 0x3638ef1d#32)
      let q : DF := (asif_df_add (asif_df_mul (DF.mk p 0x00000000#32) z2) (DF.mk 0xb9500d01#32 0x2c3fcbfd#32))
      let q := (asif_df_add (asif_df_mul q z2) (DF.mk 0x3c088889#32 0xafeeeeef#32))
      let q := (asif_df_add (asif_df_mul q z2) (DF.mk 0xbe2aaaab#32 0x31aaaaab#32))
      let q := (asif_df_add_f (asif_df_mul q z2) 0x3f800000#32)
      (asif_df_mul z q))
    <|
  let u : W := (fsub 0x3f000000#32 ar)
  let z : DF := (asif_df_mul_f pi u)
  let z2 : DF := (asif_df_mul z z)
  let p : W := 0x310f76c7#32
  let p := (fmaf p z2.hi (fneg 0x3493f27e#32))
  let p := (fmaf p z2.hi 0x37d00d01#32)
  let q : DF := (asif_df_add (asif_df_mul (DF.mk p 0x00000000#32) z2) (DF.mk 0xbab60b61#32 0x2e13e93f#32))
  let q := (asif_df_add (asif_df_mul q z2) (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32))
  let q := (asif_df_add_f (asif_df_mul q z2) (fneg 0x3f000000#32))
  let q := (asif_df_add_f (asif_df_mul q z2) 0x3f800000#32)
  let q :=
    cond (flt r 0x00000000#32)
      (let q := { q with hi := (fneg q.hi) }
      let q := { q with lo := (fneg q.lo) }
      q)
      (q)
  q

def ASIF_HARD_TGAMMA : List (List W) := [[0x349af217#32, 0x4a537b05#32], [0x36a87886#32,
  0x48428083#32], [0x37935fa3#32, 0x475e5821#32], [0x3cec3a15#32, 0x42088433#32], [0x40d0ed6a#32,
  0x4397a15c#32], [0x41972184#32, 0x59849379#32], [0x41ddca2d#32, 0x6d61a1c3#32], [0xb368449e#32,
  0xcb8d1412#32], [0xb4cec13b#32, 0xca1e7cbf#32], [0xb6072a66#32, 0xc8f26dc5#32], [0xbab2f549#32,
  0xc4373fb9#32], [0xbb155062#32, 0xc3dbbf29#32], [0xbf35b033#32, 0xc08ba352#32], [0xbf3d74da#32,
  0xc0967219#32], [0xbf3f0784#32, 0xc0990673#32], [0xbfa079a5#32, 0x40778fae#32], [0xbfdf56a9#32,
  0x402eba0f#32], [0xbfdf9566#32, 0x402f7a86#32], [0xc01037b2#32, 0xbfdbf92e#32], [0xc0126766#32,
  0xbfc141eb#32], [0xc0521de8#32, 0x3eef3ab6#32], [0xc0c80392#32, 0xbb7b750e#32], [0xc0c80e58#32,
  0xbb79cc92#32], [0xc0d7ecbf#32, 0xbabdef08#32], [0xc0e85948#32, 0x3a038b42#32], [0xc0e88eef#32,
  0x39febd2f#32], [0xc0f37ba9#32, 0x394685c1#32], [0xc11bd03d#32, 0x361245bf#32], [0xc13bf914#32,
  0x329549f0#32], [0xc1c22e34#32, 0x98588b88#32], [0xc1cdfee2#32, 0x14f74508#32], [0xc1edcef6#32,
  0x0b4e98be#32]]

def ASIF_BLOOM1_TGAMMA : W64 := 0x8c1a24611a8ceb4a#64

def ASIF_BLOOM2_TGAMMA : W64 := 0xb803ab07883006e5#64

def as_if_tgammaf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sx : W := (ux >>> 31)
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond ((BitVec.ult 0x7f800000#32 ax) || (sx != 0))
          (0x7fc00000#32)
        <|
      0x7f800000#32)
    <|
  cond (ax == 0#32)
      (((sx <<< 31) ||| 0x7f800000#32))
    <|
  let next1 := fun _ =>
    let next2 := fun _ =>
      cond (BitVec.ult ax 0x32800000#32)
          (cond (BitVec.ult ax 0x25000000#32)
              (let ex : W := default
              let mx : W := default
              let (ex, mx) :=
                cond (BitVec.ult ax 0x800000#32)
                  (let lz : W := ((clz ax) - 8#32)
                  let ex := ((-126#32) - lz)
                  let mx := (((sx <<< 31) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32)) ||| 0x3f800000#32)
                  (ex, mx))
                  (let ex := ((ax >>> 23) - 127#32)
                  let mx := (((sx <<< 31) ||| (ax &&& 0x7fffff#32)) ||| 0x3f800000#32)
                  (ex, mx))
              let q : W := (fdiv 0x3f800000#32 mx)
              let uq : W := q
              (uq + ((-ex) <<< 23)))
            <|
          let xs : W := (fmul x 0x5f800000#32)
          let q : W := (fdiv 0x3f800000#32 xs)
          let r : W := (fmaf (fneg q) xs 0x3f800000#32)
          let eg : DF := (DF.mk 0x3f13c468#32 0x32127677#32)
          let egx : DF := (asif_df_mul_f eg x)
          let c2x2 : DF := (asif_df_2prod (fmul 0x3f7d32c6#32 x) x)
          let num : DF := (asif_df_add (asif_df_add (asif_df_2sum r (fneg egx.hi)) (DF.mk (fneg egx.lo) 0x00000000#32)) c2x2)
          let uq : W := q
          let uq_mag : W := (uq &&& 0x7fffffff#32)
          let uq_sgn : W := (uq &&& 0x80000000#32)
          let eq : W := (((uq_mag >>> 23) &&& 255#32) - 127#32)
          let half_up : W := (((eq - 24#32) + 127#32) <<< 23)
          let half_dn : W := (cond ((uq_mag &&& 0x7fffff#32) == 0#32) (fmul half_up 0x3f000000#32) half_up)
          let a_xs : W := (fabsf xs)
          let dup : DF := (asif_df_add_f num (fneg (fmul half_up a_xs)))
          let ddn : DF := (asif_df_add_f num (fmul half_dn a_xs))
          let res_mag : W := (uq_mag + (64#32 <<< 23))
          let res_mag :=
            cond ((flt 0x00000000#32 dup.hi) || ((feq dup.hi 0x00000000#32) && (flt 0x00000000#32 dup.lo)))
              (let res_mag := (res_mag + 1#32)
              res_mag)
              (let res_mag :=
                cond ((flt ddn.hi 0x00000000#32) || ((feq ddn.hi 0x00000000#32) && (flt ddn.lo 0x00000000#32)))
                  (let res_mag := (res_mag - 1#32)
                  res_mag)
                  (res_mag)
              res_mag)
          (uq_sgn ||| res_mag))
        <|
      cond (BitVec.ult ax 0x3f000000#32)
          (cond (!(sx != 0))
              (let t : DF := (asif_df_2sum (fneg 0x3f000000#32) x)
              let g : DF := (asif_tgamma_25_df t)
              let d : DF := (asif_df_mul_f (asif_df_2sum 0x3f800000#32 x) x)
              let r : DF := (asif_df_div g d)
              (fadd r.hi r.lo))
            <|
          let t : DF := (asif_df_2sum 0x3f000000#32 x)
          let g : DF := (asif_tgamma_25_df t)
          let d : DF := (asif_df_mul_f (asif_df_mul (asif_df_2sum 0x3f800000#32 x) (asif_df_2sum 0x40000000#32 x)) x)
          let r : DF := (asif_df_div g d)
          (fadd r.hi r.lo))
        <|
      cond (!(sx != 0))
          (let sc : W := 0#32
          let (r3, sc) := (asif_tgamma_pos_df (DF.mk x 0x00000000#32))
          let g : DF := r3
          (asif_mc_scale_df_pow2 g sc))
        <|
      let nf : W := (floorf (fadd x 0x3f000000#32))
      let n : W := (toInt nf)
      let r : W := (fsub x nf)
      let s : DF := (asif_tgamma_sinpi_half_df r)
      let s :=
        cond ((n &&& 1#32) != 0)
          (let s := { s with hi := (fneg s.hi) }
          let s := { s with lo := (fneg s.lo) }
          s)
          (s)
      let sc : W := 0#32
      let (r4, sc) := (asif_tgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x)))
      let gp : DF := r4
      let pi : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
      let res : DF := (asif_df_div pi (asif_df_mul s gp))
      (asif_mc_scale_df_pow2 res (-sc))
    cond ((((ASIF_BLOOM1_TGAMMA >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_TGAMMA >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
        (let found5 := search (fun k =>
            let _hi : W := BitVec.ofNat 32 k
            cond (ux == (at1 (at2 ASIF_HARD_TGAMMA _hi) 0#32)) (some (at1 (at2 ASIF_HARD_TGAMMA _hi) 1#32)) none) 32
        match found5 with
        | some r => r
        | none =>
          next2 ())
      <|
    next2 ()
  cond (!(sx != 0))
      (cond ((BitVec.ule 0x420c2910#32 ux) || (BitVec.ule ux 0x200000#32))
          (0x7f800000#32)
        <|
      next1 ())
    <|
  cond (BitVec.ule ax 0x200000#32)
      (0xff800000#32)
    <|
  cond (BitVec.ule 0x4b000000#32 ax)
      (0x7fc00000#32)
    <|
  let next6 := fun _ =>
    next1 ()
  cond (BitVec.ule 0x3f800000#32 ax)
      (let fl : W := (floorf x)
      cond (feq fl x)
          (0x7fc00000#32)
        <|
      cond (fle x (fneg 0x42280000#32))
          ((cond (((toInt fl) &&& 1#32) != 0) 0x80000000#32 0#32))
        <|
      next6 ())
    <|
  next6 ()

def asif_lgamma_log_df_pos (x : DF) : DF :=
  let ux : W := x.hi
  let e : W := default
  let m : DF := default
  let (e, m) :=
    cond (BitVec.ult ux 0x800000#32)
      (let lz : W := ((clz ux) - 8#32)
      let e := ((-126#32) - lz)
      let m := { m with hi := (0x3f800000#32 ||| ((ux <<< lz.toNat) &&& 0x7fffff#32)) }
      let m := { m with lo := 0x00000000#32 }
      (e, m))
      (let e := ((ux >>> 23) - 127#32)
      let sc : W := ((127#32 - e) <<< 23)
      let m := { m with hi := (fmul x.hi sc) }
      let m := { m with lo := (fmul x.lo sc) }
      (e, m))
  let um : W := m.hi
  let j : W := (((um &&& 0x7fffff#32) + 0x10000#32) >>> 17)
  let invc : W := (at1 ASIF_LOG2_INVC j)
  let prod : DF := (asif_df_mul_f m invc)
  let z : DF := (asif_df_add_f prod (fneg 0x3f800000#32))
  let zh : W := z.hi
  let pt : W := (fmaf zh 0x3e124925#32 (fneg 0x3e2aaaab#32))
  let pt := (fmaf zh pt 0x3e4ccccd#32)
  let pt := (fmaf zh pt (fneg 0x3e800000#32))
  let p : DF := (asif_df_add_f (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (fmul zh pt))
  let p := (asif_df_add_f (asif_df_mul p z) (fneg 0x3f000000#32))
  let p := (asif_df_add_f (asif_df_mul p z) 0x3f800000#32)
  let lnz : DF := (asif_df_mul p z)
  let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
  let L2 : DF := (DF.mk (at1 ASIF_LOG2_HI j) (at1 ASIF_LOG2_LO j))
  let base : DF := (asif_df_add_f L2 (ofInt e))
  let mul_ln2 : DF := (asif_df_mul base ln2)
  let mul_ln2 := { mul_ln2 with lo := (fmaf base.hi 0xa4ca86c4#32 mul_ln2.lo) }
  (asif_df_add mul_ln2 lnz)

def asif_lgamma_sinpi_half_df (r : W) : DF :=
  let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
  let sv : DF := default
  let cv : DF := default
  cond (fle r 0x3e800000#32)
      (let th : DF := (asif_df_mul_f pi_df r)
      let (sv, cv) := (asif_mc_sincos_reduced th)
      sv)
    <|
  let th : DF := (asif_df_mul_f pi_df (fsub 0x3f000000#32 r))
  let (sv, cv) := (asif_mc_sincos_reduced th)
  cv

def asif_lgamma_2_div_t (t : DF) : DF :=
  let chi : List W := [0x3ed87730#32, 0x3ea51a66#32, 0xbd89f001#32, 0x3ca89915#32, 0xbbf2027e#32, 0x3b3d6eb7#32, 0xba9c562e#32, 0x3a059b58#32, 0xb969feb5#32, 0x38d093e7#32, 0xb83c6c7c#32, 0x37ac0458#32, 0xb71ea673#32, 0x3693106f#32, 0xb6047e66#32, 0x35781c66#32, 0xb51bfecc#32, 0x349381e3#32]
  let clo : List W := [0x31e4127a#32, 0x3194c1f5#32, 0x30b55155#32, 0x3047d833#32, 0xae0763fa#32, 0x2eadfcc8#32, 0x2b46f4fc#32, 0xada68d13#32, 0xac9087d2#32, 0xabdca6d5#32, 0xab51e708#32, 0xab6605b8#32, 0xaa363ae1#32, 0x28e3c6cc#32, 0xa9729539#32, 0xa8d0956f#32, 0x27088b32#32, 0x286ffc4f#32]
  let p : W := (at1 chi 17#32)
  let p := loop (fun k p =>
      let i : W := 16#32 - BitVec.ofNat 32 k
      let p := (fmaf p t.hi (at1 chi i))
      p
    ) 5 p
  let r : DF := (DF.mk p 0x00000000#32)
  let r := loop (fun k r =>
      let i : W := 11#32 - BitVec.ofNat 32 k
      let r := (asif_df_add (asif_df_mul r t) (DF.mk (at1 chi i) (at1 clo i)))
      r
    ) 12 r
  r

def asif_lgamma_log1p_df (t : DF) : DF :=
  cond (flt (fabsf t.hi) 0x3c800000#32)
      (let th : W := t.hi
      let p : W := (fmaf th 0x3e124925#32 (fneg 0x3e2aaaab#32))
      let p := (fmaf th p 0x3e4ccccd#32)
      let r : DF := (asif_df_add_f (asif_df_mul_f (DF.mk p 0x00000000#32) th) (fneg 0x3e800000#32))
      let r := (asif_df_add (asif_df_mul r t) (DF.mk 0x3eaaaaab#32 0xb22aaaab#32))
      let r := (asif_df_add_f (asif_df_mul r t) (fneg 0x3f000000#32))
      let r := (asif_df_add_f (asif_df_mul r t) 0x3f800000#32)
      (asif_df_mul r t))
    <|
  (asif_lgamma_log_df_pos (asif_df_add_f t 0x3f800000#32))

def asif_lgamma_pos_df (y : DF) : DF :=
  cond (fle 0x41200000#32 y.hi)
      (let lny : DF := (asif_lgamma_log_df_pos y)
      let res : DF := (asif_df_mul y (asif_df_add_f lny (fneg 0x3f800000#32)))
      let res := (asif_df_add res (DF.mk (fmul (fneg 0x3f000000#32) lny.hi) (fmul (fneg 0x3f000000#32) lny.lo)))
      let hln2pi : DF := (DF.mk 0x3f6b3f8e#32 0x32864beb#32)
      let res := (asif_df_add res hln2pi)
      let res :=
        cond (flt y.hi 0x4b800000#32)
          (let inv : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) y)
          let inv2 : DF := (asif_df_mul inv inv)
          let p : W := 0x3bd20d21#32
          let p := (fmaf p inv2.hi 0xbafb5587#32)
          let p := (fmaf p inv2.hi 0x3a5ca8f1#32)
          let p := (fmaf p inv2.hi 0xba1c09c1#32)
          let s : DF := (asif_df_add (asif_df_mul (DF.mk p 0x00000000#32) inv2) (DF.mk 0x3a500d01#32 0xad3fcbfd#32))
          let s := (asif_df_add (asif_df_mul s inv2) (DF.mk 0xbb360b61#32 0x2e93e93f#32))
          let s := (asif_df_add (asif_df_mul s inv2) (DF.mk 0x3daaaaab#32 0xb12aaaab#32))
          let res := (asif_df_add res (asif_df_mul s inv))
          res)
          (res)
      res)
    <|
  cond (flt y.hi 0x3f000000#32)
      (let lg2 : DF := (asif_df_mul y (asif_lgamma_2_div_t y))
      let lny : DF := (asif_lgamma_log_df_pos y)
      let lnyp1 : DF := (asif_lgamma_log1p_df y)
      (asif_df_add (asif_df_add lg2 (DF.mk (fneg lny.hi) (fneg lny.lo))) (DF.mk (fneg lnyp1.hi) (fneg lnyp1.lo))))
    <|
  cond (fle y.hi 0x3fc00000#32)
      (let t : DF := (asif_df_add_f y (fneg 0x3f800000#32))
      let lg2 : DF := (asif_df_mul t (asif_lgamma_2_div_t t))
      let lny : DF := (asif_lgamma_log1p_df t)
      (asif_df_add lg2 (DF.mk (fneg lny.hi) (fneg lny.lo))))
    <|
  cond (fle y.hi 0x40200000#32)
      (let t : DF := (asif_df_add_f y (fneg 0x40000000#32))
      (asif_df_mul t (asif_lgamma_2_div_t t)))
    <|
  let k : W := (toInt (floorf (fsub y.hi 0x3fc00000#32)))
  let prod : DF := (DF.mk 0x3f800000#32 0x00000000#32)
  let prod := loop (fun k prod =>
      let j : W := 1#32 + BitVec.ofNat 32 k
      let prod := (asif_df_mul prod (asif_df_add_f y (fneg (ofInt j))))
      prod
    ) (stepsTo 1#32 k) prod
  let t : DF := (asif_df_add_f y (fneg (ofInt (k + 2#32))))
  let base : DF := (asif_df_mul t (asif_lgamma_2_div_t t))
  (asif_df_add base (asif_lgamma_log_df_pos prod))

def ASIF_HARD_LGAMMA : List (List W) := [[0x03d2f29f#32, 0x42a55b2d#32], [0x0b265d7b#32,
  0x4291095f#32], [0x0f61ff63#32, 0x42855565#32], [0x111c87f8#32, 0x428085df#32], [0x1344cd4b#32,
  0x42750a2b#32], [0x13b2d101#32, 0x4272a687#32], [0x145cb6d4#32, 0x426f092f#32], [0x16a57ea8#32,
  0x4262531b#32], [0x16c5ee7a#32, 0x42619bd4#32], [0x18b06f2a#32, 0x4256fa6f#32], [0x195a8a50#32,
  0x4253597d#32], [0x1a21db87#32, 0x424f0163#32], [0x1b1cdfa8#32, 0x424995d9#32], [0x1b81ab52#32,
  0x42479316#32], [0x1dc9bc00#32, 0x423ab763#32], [0x1dc9e7c1#32, 0x423ab685#32], [0x1e0b6c02#32,
  0x42396beb#32], [0x1e9977ac#32, 0x423643d9#32], [0x22925ad4#32, 0x4220462d#32], [0x2423c085#32,
  0x421781d1#32], [0x2758eec4#32, 0x4205bf23#32], [0x28e3fa26#32, 0x41fa75df#32], [0x29bd4f07#32,
  0x41f0db65#32], [0x29fd22f8#32, 0x41ee8859#32], [0x2b684b16#32, 0x41de95a3#32], [0x2c955e59#32,
  0x41d17b4d#32], [0x2d999249#32, 0x41c62b57#32], [0x2f8e967f#32, 0x41b0950f#32], [0x33df8819#32,
  0x41809fc3#32], [0x341b2926#32, 0x417bffcf#32], [0x37981aa2#32, 0x412eaf59#32], [0x3ab19fa3#32,
  0x40d34c39#32], [0x3b7c53aa#32, 0x40b1d661#32], [0x3ddc65be#32, 0x400b45af#32], [0x42bc1c3d#32,
  0x43a5fbed#32], [0x47b633bd#32, 0x496dd9d7#32], [0x47bccb1b#32, 0x49774b45#32], [0x48087305#32,
  0x49b903cb#32], [0x493d54fd#32, 0x4b14a3f9#32], [0x4dee8e23#32, 0x500ddef7#32], [0x4fead004#32,
  0x521fdfc5#32], [0x51277541#32, 0x53764187#32], [0x51494392#32, 0x53952428#32], [0x560276e0#32,
  0x587656b3#32], [0x57f4952a#32, 0x5a7b9a87#32], [0x595c3463#32, 0x5bf01cdc#32], [0x5ba4c7ca#32,
  0x5e4407fb#32], [0x5dc98cd3#32, 0x608140c0#32], [0x61903bc1#32, 0x64507a4d#32], [0x6545bc74#32,
  0x681edf1d#32], [0x655ffd4e#32, 0x683466b1#32], [0x659b9983#32, 0x687c3d29#32], [0x65fca09f#32,
  0x68cead5a#32], [0x66662167#32, 0x693e6ddf#32], [0x6849777c#32, 0x6b2f0501#32], [0x69155e5f#32,
  0x6c044c35#32], [0x69b24462#32, 0x6ca05119#32], [0x7078c78d#32, 0x7382069b#32], [0x720c6041#32,
  0x75179003#32], [0x76b99493#32, 0x79db449b#32], [0x77ac5674#32, 0x7acf27b3#32], [0x79877d35#32,
  0x7ca838e7#32], [0x7b54ff19#32, 0x7e8870c3#32], [0x83d2f29f#32, 0x42a55b2d#32], [0x8b265d7b#32,
  0x4291095f#32], [0x8f61ff63#32, 0x42855565#32], [0x911c87f8#32, 0x428085df#32], [0x9344cd4b#32,
  0x42750a2b#32], [0x93b2d101#32, 0x4272a687#32], [0x945cb6d4#32, 0x426f092f#32], [0x96a57ea8#32,
  0x4262531b#32], [0x96c5ee7a#32, 0x42619bd4#32], [0x98b06f2a#32, 0x4256fa6f#32], [0x995a8a50#32,
  0x4253597d#32], [0x9a21db87#32, 0x424f0163#32], [0x9b1cdfa8#32, 0x424995d9#32], [0x9b81ab52#32,
  0x42479316#32], [0x9dc9bc00#32, 0x423ab763#32], [0x9dc9e7c1#32, 0x423ab685#32], [0x9e0b6c02#32,
  0x42396beb#32], [0x9e9977ac#32, 0x423643d9#32], [0xa2925ad4#32, 0x4220462d#32], [0xa423c085#32,
  0x421781d1#32], [0xa758eec4#32, 0x4205bf23#32], [0xad28c58b#32, 0x41caf59d#32], [0xae6339c0#32,
  0x41bd7d6b#32], [0xb0b665f3#32, 0x41a385a3#32], [0xb190d8dd#32, 0x419a4699#32], [0xb42fc886#32,
  0x417a00ab#32], [0xb475ab42#32, 0x4174a59b#32], [0xb553e8e0#32, 0x4160d4d5#32], [0xb90f6e0d#32,
  0x410e5ad5#32], [0xb9c7fca5#32, 0x40fbe580#32], [0xbb48baf9#32, 0x40b9490f#32], [0xbd35f1b0#32,
  0x40490c23#32], [0xbf39f383#32, 0x3fc19523#32], [0xc02fda0b#32, 0x35a46d29#32], [0xc0492f92#32,
  0x39d5efaf#32], [0xc158e85e#32, 0xc1b6d0b7#32], [0xc18458a0#32, 0xc1f865f3#32], [0xc33807b8#32,
  0xc441eead#32], [0xc36c073c#32, 0xc483b679#32], [0xc435653f#32, 0xc57d8d79#32], [0xc6e4d0da#32,
  0xc884c94d#32], [0xca7cb65e#32, 0xcc60db15#32]]

def ASIF_BLOOM1_LGAMMA : List W64 := [0x1201011618a3c3f2#64, 0x0098944620f100b1#64,
  0x938063169ba0c14b#64, 0x4008960040f204d8#64]

def ASIF_BLOOM2_LGAMMA : List W64 := [0x9230622b0b420011#64, 0x50ec30d082842986#64,
  0x8a704f2b22028091#64, 0x483c8280c00508f6#64]

def as_if_lgammaf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sx : W := (ux >>> 31)
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond (BitVec.ult 0x7f800000#32 ax)
          (0x7fc00000#32)
        <|
      0x7f800000#32)
    <|
  cond (ax == 0#32)
      (0x7f800000#32)
    <|
  let next1 := fun _ =>
    cond (!(sx != 0))
        (cond (BitVec.ule 0x7c44af8e#32 ux)
            (0x7f800000#32)
          <|
        cond ((ux == 0x3f800000#32) || (ux == 0x40000000#32))
            (0x00000000#32)
          <|
        let r : DF := (asif_lgamma_pos_df (DF.mk x 0x00000000#32))
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule 0x4b000000#32 ax)
        (0x7f800000#32)
      <|
    let next2 := fun _ =>
      cond (BitVec.ult ax 0x3f000000#32)
          (let xdf : DF := (DF.mk x 0x00000000#32)
          let lg2 : DF := (asif_df_mul xdf (asif_lgamma_2_div_t xdf))
          let lnax : DF := (asif_lgamma_log_df_pos (DF.mk (fneg x) 0x00000000#32))
          let lnxp1 : DF := (asif_lgamma_log1p_df xdf)
          let r : DF := (asif_df_add (asif_df_add lg2 (DF.mk (fneg lnax.hi) (fneg lnax.lo))) (DF.mk (fneg lnxp1.hi) (fneg lnxp1.lo)))
          (fadd r.hi r.lo))
        <|
      let nf : W := (floorf (fadd x 0x3f000000#32))
      let r : W := (fabsf (fsub x nf))
      let sr : DF := (asif_lgamma_sinpi_half_df r)
      let lns : DF := (asif_lgamma_log_df_pos sr)
      let lg1mx : DF := (asif_lgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x)))
      let lnpi : DF := (DF.mk 0x3f928682#32 0x330e7a1c#32)
      let res : DF := (asif_df_add (asif_df_add lnpi (DF.mk (fneg lns.hi) (fneg lns.lo))) (DF.mk (fneg lg1mx.hi) (fneg lg1mx.lo)))
      (fadd res.hi res.lo)
    cond (BitVec.ule 0x3f800000#32 ax)
        (let fl : W := (floorf x)
        cond (feq fl x)
            (0x7f800000#32)
          <|
        next2 ())
      <|
    next2 ()
  cond (((((at64 ASIF_BLOOM1_LGAMMA ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_LGAMMA ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LGAMMA _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LGAMMA _hi) 1#32)) none) 105
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_J0_S0_HI : List W := [0x3f800000#32, 0xbe800000#32, 0x3c800000#32, 0xb9e38e39#32,
  0x36e38e39#32, 0xb391a2b4#32, 0x3001742e#32, 0xac291522#32, 0x28291520#32, 0xa4059825#32,
  0x1faada3b#32, 0x9b2d81cc#32]

def ASIF_J0_S0_LO : List W := [0xa4800000#32, 0x23800016#32, 0xa1801041#32, 0x2c638e39#32,
  0xa9638e3a#32, 0x26eca8a5#32, 0x2188a09c#32, 0x1e1317e9#32, 0x1b81eaac#32, 0x97df2b4b#32,
  0x1369c5a8#32, 0x8e86dc64#32]

def ASIF_J0_S1_HI : List W := [0xbf04e6da#32, 0x3ddd0ef7#32, 0x3d67d743#32, 0xbc0dd8e6#32,
  0xbb0fcc93#32, 0x398a9c16#32, 0x383769dd#32, 0xb691963c#32, 0xb50e6718#32, 0x333ffcca#32,
  0x3194a8ec#32, 0xafae1947#32, 0xaddea19a#32, 0x2be3b15d#32, 0x2a08543b#32, 0xa822df89#32]

def ASIF_J0_S1_LO : List W := [0x329aaed8#32, 0x31202949#32, 0x3006d1ae#32, 0x2e72dfcc#32,
  0x2e5e5da0#32, 0xacbf2883#32, 0xa9f686e7#32, 0x293a5ac0#32, 0xa828a5d6#32, 0x2668f9ac#32,
  0xa4bfa5ae#32, 0x2369570d#32, 0xa1031541#32, 0x1d661e3c#32, 0x9cc063ae#32, 0x1bd6e4e5#32]

def ASIF_J0_S2_HI : List W := [0x3eae3730#32, 0xbcfc7b97#32, 0xbd590a86#32, 0x3b97bfff#32,
  0x3b13f190#32, 0xb937b210#32, 0xb8431fa4#32, 0x3656bbec#32, 0x3519736d#32, 0xb316d1bf#32,
  0xb1a0eb97#32, 0x2f8e821a#32, 0x2df1799c#32, 0xabc24c6a#32, 0xaa0823e3#32, 0x27c8876d#32,
  0x25ef68ef#32, 0xa3a245bd#32, 0xa1b0f48c#32, 0x1f97ca7c#32]

def ASIF_J0_S2_LO : List W := [0x32209782#32, 0xaff5091c#32, 0xb0b41e8c#32, 0x2f10256c#32,
  0xad32b444#32, 0x2cbe6a91#32, 0xaa521792#32, 0xa9b7606b#32, 0xa847391a#32, 0xa5df2be0#32,
  0x24df0ee1#32, 0xa2d98d62#32, 0x9ff273ad#32, 0x9f465f01#32, 0x9dcd9181#32, 0x1a1eb357#32,
  0x97368e13#32, 0x9600a5a3#32, 0x953578e2#32, 0x12d8bb36#32]

def ASIF_J0_P_HI : List W := [0x3f800000#32, 0xba900000#32, 0x37e5b000#32, 0xb6128f58#32,
  0x34c25596#32, 0xb3db2a21#32, 0x3336bc24#32, 0xb2beb47f#32, 0x3249aa0d#32, 0xb1af1516#32,
  0x30caba56#32, 0xaf6034fc#32]

def ASIF_J0_P_LO : List W := [0xa4b60ede#32, 0x27f438a0#32, 0xaab98214#32, 0x28922e91#32,
  0xa7035fea#32, 0xa76133a4#32, 0x26fb5423#32, 0xa5fb477b#32, 0xa5c3a1bc#32, 0x24b64cdf#32,
  0xa3fac9b1#32, 0x22ca1ab9#32]

def ASIF_J0_Q_HI : List W := [0xbe000000#32, 0x3a960000#32, 0xb8688eff#32, 0x36dd25b7#32,
  0xb5c2f86c#32, 0x3508e910#32, 0xb486f6b0#32, 0x341e0e2e#32, 0xb3b34863#32, 0x332211f4#32,
  0xb2402736#32, 0x30d7a05c#32]

def ASIF_J0_Q_LO : List W := [0x2569c7f5#32, 0xa97f157f#32, 0xab77bed4#32, 0xa8f8dab2#32,
  0x29538d46#32, 0xa833fa4d#32, 0xa85d7ea5#32, 0xa626c56f#32, 0x274883db#32, 0x2680187d#32,
  0xa4ab2deb#32, 0xa3233d06#32]

def ASIF_J1_S0_HI : List W := [0x3f000000#32, 0xbd800000#32, 0x3b2aaaab#32, 0xb8638e39#32,
  0x35360b61#32, 0xb1c22e45#32, 0x2e13f27e#32, 0xaa291522#32, 0x26164bab#32, 0xa1d5c066#32,
  0x1d788bc8#32, 0x98e8166c#32]

def ASIF_J1_S0_LO : List W := [0xa4000000#32, 0x22800003#32, 0xaeaaaaab#32, 0x2ae38e39#32,
  0xa893e93f#32, 0xa34e4fe8#32, 0xa1887f18#32, 0x1bf0bf5d#32, 0x19b977dd#32, 0x95397a52#32,
  0x90b05685#32, 0x8c66f775#32]

def ASIF_J1_S1_HI : List W := [0xbece367b#32, 0x3d57451d#32, 0x3d5ac4e9#32, 0xbba9baa2#32,
  0xbb1259a0#32, 0x39372617#32, 0x3841d037#32, 0xb64bccea#32, 0xb519c12e#32, 0x330b8349#32,
  0x31a2b4d8#32, 0xaf81dcea#32, 0xadf63093#32, 0x2baf6023#32, 0x2a0bbb13#32, 0xa7b30a46#32,
  0xa5eea5d3#32, 0x2378244f#32]

def ASIF_J1_S1_LO : List W := [0x31fa6810#32, 0xaeae52fd#32, 0xaf97b1bf#32, 0xaf4331d8#32,
  0xae9958fd#32, 0xacacad38#32, 0x2ac2eeef#32, 0xa9c92d3c#32, 0xa8cf44f3#32, 0xa472726a#32,
  0x24c56f6c#32, 0xa37d5c60#32, 0xa0725ff4#32, 0x1eecbdc7#32, 0x1de14bdb#32, 0x9a4288c1#32,
  0x18c30387#32, 0x96939002#32]

def ASIF_J1_S2_HI : List W := [0x3e99a8c6#32, 0xbcaf386e#32, 0xbd40641e#32, 0x3b4d2595#32,
  0x3b09fde4#32, 0xb9039ac6#32, 0xb83cb53b#32, 0x36212ad8#32, 0x35181370#32, 0xb2ea46e7#32,
  0xb1a231cf#32, 0x2f63167a#32, 0x2df657ab#32, 0xab9de0b9#32, 0xaa0c49ad#32, 0x27a5c092#32,
  0x2608a441#32]

def ASIF_J1_S2_LO : List W := [0xb2478b17#32, 0xafc06c58#32, 0x2f844694#32, 0xaed1c21c#32,
  0xada59f7c#32, 0x2c047f9f#32, 0x2be07775#32, 0x282f5873#32, 0x28ce8b5b#32, 0x2440b08b#32,
  0x24366471#32, 0x22175be9#32, 0xa087c99a#32, 0x1e8824f0#32, 0x1d54580a#32, 0x9b67a85f#32,
  0x9851a932#32]

def ASIF_J1_P_HI : List W := [0x3f800000#32, 0x3af00000#32, 0xb813a800#32, 0x362d350e#32,
  0xb4dc3f85#32, 0x33f24635#32, 0xb346d330#32, 0x32cd7f46#32, 0xb25820c1#32, 0x31bb1623#32,
  0xb0d84519#32, 0x2f6ef2ef#32]

def ASIF_J1_P_LO : List W := [0xa40d5701#32, 0xa8018009#32, 0x2ac4b782#32, 0x2972d776#32,
  0xa873a6ea#32, 0x277145af#32, 0x268d104f#32, 0xa67f9bf6#32, 0xa5e5ea7b#32, 0x2435bdab#32,
  0x245ce3f5#32, 0xa141a30d#32]

def ASIF_J1_Q_HI : List W := [0x3ec00000#32, 0xbad20000#32, 0x388e1e80#32, 0xb6ff2b90#32,
  0x35d9e99b#32, 0xb515fc0d#32, 0x3491f0b3#32, 0xb4298f5c#32, 0x33bf7a67#32, 0xb32cac0f#32,
  0x324c7039#32, 0xb0e53824#32]

def ASIF_J1_Q_LO : List W := [0xa58375c6#32, 0x2986f63f#32, 0xac4d5616#32, 0x2a44d2be#32,
  0xa9533fb0#32, 0xa7abd042#32, 0xa68b00c6#32, 0xa738c737#32, 0x2742fa45#32, 0xa5a882c2#32,
  0x25cf5d7f#32, 0x23f58dad#32]

def asif_bessel_eval_df_poly (hi : List W) (lo : List W) (n : W) (x : DF) : DF :=
  let r : DF := (DF.mk (at1 hi (n - 1#32)) (at1 lo (n - 1#32)))
  let r := loop (fun k r =>
      let i : W := (n - 2#32) - BitVec.ofNat 32 k
      let r := (asif_df_add (asif_df_mul r x) (DF.mk (at1 hi i) (at1 lo i)))
      r
    ) (stepsTo 0#32 (n - 2#32)) r
  r

def asif_bessel_payne_hanek (x : W) : W × DF :=
  let out_r : DF := default
  let ux : W := x
  let e : W := ((((ux >>> 23) &&& 255#32) - 127#32) - 23#32)
  let m : W := ((ux &&& 0x7fffff#32) ||| 0x800000#32)
  let b_idx : W := (e + 30#32)
  let wi : W := (b_idx.sshiftRight 5)
  let bs : W := (b_idx &&& 31#32)
  let w : List W := List.replicate 6 0
  let w := loop (fun k w =>
      let i : W := BitVec.ofNat 32 k
      let w := put w i (cond (BitVec.slt (wi + i) 10#32) (at1 ASIF_TWO_OVER_PI_WORDS (wi + i)) 0#32)
      w
    ) 6 w
  let p : List W := List.replicate 5 0
  let p := loop (fun k p =>
      let i : W := BitVec.ofNat 32 k
      let p := put p i (cond (bs == 0#32) (at1 w i) (((at1 w i) <<< bs.toNat) ||| ((at1 w (i + 1#32)) >>> (32#32 - bs).toNat)))
      p
    ) 5 p
  let carry : W64 := (BitVec.signExtend 64 0#32)
  let acc : List W := List.replicate 6 0
  let (acc, carry) := loop (fun k (acc, carry) =>
      let i : W := 4#32 - BitVec.ofNat 32 k
      let prod : W64 := (((BitVec.setWidth 64 (at1 p i)) * (BitVec.setWidth 64 m)) + carry)
      let acc := put acc (i + 1#32) (BitVec.setWidth 32 prod)
      let carry := (prod >>> 32)
      (acc, carry)
    ) 5 (acc, carry)
  let acc := put acc 0#32 (BitVec.setWidth 32 carry)
  let q : W := (((at1 acc 1#32) >>> 30) &&& 3#32)
  let f0 : W := ((at1 acc 1#32) &&& 0x3fffffff#32)
  let f1 : W := (at1 acc 2#32)
  let f2 : W := (at1 acc 3#32)
  let f3 : W := (at1 acc 4#32)
  let neg_r : W := 0#32
  let (f0, neg_r, f3, f2, f1) :=
    cond ((f0 &&& 0x20000000#32) != 0)
      (let f0 := (f0 &&& 0x1fffffff#32)
      (f0, neg_r, f3, f2, f1))
      (let neg_r := 1#32
      let c : W64 := (BitVec.signExtend 64 0#32)
      let t3 : W64 := (0#64 - (BitVec.setWidth 64 f3))
      let f3 := (BitVec.setWidth 32 t3)
      let c := (t3 >>> 63)
      let t2 : W64 := ((0#64 - (BitVec.setWidth 64 f2)) - c)
      let f2 := (BitVec.setWidth 32 t2)
      let c := (t2 >>> 63)
      let t1 : W64 := ((0#64 - (BitVec.setWidth 64 f1)) - c)
      let f1 := (BitVec.setWidth 32 t1)
      let c := (t1 >>> 63)
      let f0 := (BitVec.setWidth 32 ((0x20000000#64 - (BitVec.setWidth 64 f0)) - c))
      (f0, neg_r, f3, f2, f1))
  let top64 : W64 := ((((BitVec.setWidth 64 f0) <<< 34) ||| ((BitVec.setWidth 64 f1) <<< 2)) ||| (BitVec.setWidth 64 (f2 >>> 30)))
  let bot62 : W64 := (((BitVec.setWidth 64 (f2 &&& 0x3fffffff#32)) <<< 32) ||| (BitVec.setWidth 64 f3))
  let sh : W := 0#32
  let (top64, sh) :=
    cond (top64 == 0#64)
      (let top64 := (bot62 <<< 2)
      let sh := 64#32
      (top64, sh))
      (let lz : W := (clzll top64)
      let (top64, sh) :=
        cond (BitVec.slt 0#32 lz)
          (let top64 := ((top64 <<< lz.toNat) ||| (bot62 >>> (62#32 - lz).toNat))
          let sh := lz
          (top64, sh))
          ((top64, sh))
      (top64, sh))
  let fhi_u : W := (BitVec.setWidth 32 (top64 >>> 32))
  let flo_u : W := (BitVec.setWidth 32 top64)
  let a0 : W := (fmul (ofUInt (fhi_u >>> 16)) 0x37800000#32)
  let a1 : W := (fmul (ofUInt (fhi_u &&& 0xffff#32)) 0x2f800000#32)
  let a2 : W := (fmul (ofUInt (flo_u >>> 16)) 0x27800000#32)
  let a3 : W := (fmul (ofUInt (flo_u &&& 0xffff#32)) 0x1f800000#32)
  let fdf : DF := (asif_df_add (asif_df_fast2sum a0 a1) (asif_df_fast2sum a2 a3))
  let fdf :=
    cond (BitVec.slt 0#32 sh)
      (let sc : W := ((127#32 - sh) <<< 23)
      let fdf := { fdf with hi := (fmul fdf.hi sc) }
      let fdf := { fdf with lo := (fmul fdf.lo sc) }
      fdf)
      (fdf)
  let fdf :=
    cond (neg_r != 0)
      (let fdf := { fdf with hi := (fneg fdf.hi) }
      let fdf := { fdf with lo := (fneg fdf.lo) }
      fdf)
      (fdf)
  let pio2 : DF := (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)
  let r : DF := (asif_df_mul fdf pio2)
  let out_r := (asif_df_add_f r (fmul fdf.hi 0xa6f72ced#32))
  (q, out_r)

def asif_bessel_inv_sqrt_norm (xm : W) : DF :=
  let s0 : W := (fdiv 0x3f800000#32 (sqrtf xm))
  let s2 : DF := (asif_df_2prod s0 s0)
  let prod : DF := (asif_df_mul_f s2 xm)
  let rem : DF := (asif_df_add_f (DF.mk (fneg prod.hi) (fneg prod.lo)) 0x3f800000#32)
  let corr : DF := (asif_df_mul_f rem (fmul 0x3f000000#32 s0))
  (asif_df_fast2sum s0 (fadd corr.hi corr.lo))

def ASIF_HARD_J0 : List (List W) := [[0x3ee10cb5#32, 0x3f73c88f#32], [0x40bc0bbe#32, 0x3deb952d#32],
  [0x41dedd93#32, 0xbd5cde71#32], [0x438701aa#32, 0x3ce76f2d#32], [0x459822fb#32, 0xbb651aef#32],
  [0x45a01dce#32, 0xbbc62155#32], [0x47d32b9d#32, 0xbb0935af#32], [0x48330331#32, 0xbaa88123#32],
  [0x49606692#32, 0xba105722#32], [0x49e139e6#32, 0x39c3aaed#32], [0x4a162c33#32, 0xb8978dc9#32],
  [0x4ade05e7#32, 0x396aa46f#32], [0x4b91040f#32, 0xb8a4bda5#32], [0x4bb20312#32, 0x37228133#32],
  [0x4bc4fe23#32, 0x38fc0be1#32], [0x4fd5fd42#32, 0x36dcb34a#32], [0x50267a4f#32, 0x36f74de9#32],
  [0x55264857#32, 0xb4277c0e#32], [0x562f2cd2#32, 0xb2b851d5#32], [0x5865d15d#32, 0xb0322e01#32],
  [0x58e5eba3#32, 0x322010a1#32], [0x59554a4b#32, 0x311bbc35#32], [0x598da6e2#32, 0x321f4195#32],
  [0x5a2d9274#32, 0x31d33f49#32], [0x5d1b6291#32, 0xaf94067c#32], [0x5d265577#32, 0xaf4f8a09#32],
  [0x5e9ad8ca#32, 0xae3fc30b#32], [0x603fa30a#32, 0xae6fa5bb#32], [0x61f865ab#32, 0x2dce58d3#32],
  [0x62436781#32, 0xac886643#32], [0x64bca1b6#32, 0x2c6a28f0#32], [0x64c454cc#32, 0xab15b911#32],
  [0x65a43b42#32, 0x2af1e6ff#32], [0x664f7432#32, 0xab8e9287#32], [0x691f4be3#32, 0x2a7f81bb#32],
  [0x69c8ad0d#32, 0x2a1ffcd6#32], [0x69d8ea10#32, 0xa95b86c7#32], [0x6aa1a879#32, 0x2995a49d#32],
  [0x6afd65eb#32, 0x29275f61#32], [0x6b0f6eff#32, 0x2915ec1b#32], [0x6dc72613#32, 0xa8193e4b#32],
  [0x6e4ddcdf#32, 0xa7cdcd5d#32], [0x7162d91d#32, 0x261f383b#32], [0x72499216#32, 0x25cdac90#32],
  [0x729014a6#32, 0x25bbf7f1#32], [0x73c06e14#32, 0xa4ddf8a1#32], [0x768a19e3#32, 0xa2e8a58b#32],
  [0x769c52f4#32, 0x23b7ed6c#32], [0x778f6923#32, 0x220e02af#32], [0x781f0b40#32, 0xa13bdd27#32],
  [0x79858eb0#32, 0xa244edad#32], [0x7b2ce814#32, 0x213ed477#32], [0x7c53ada5#32, 0xa0c32320#32],
  [0x7deeca43#32, 0x9f015983#32]]

def ASIF_BLOOM1_J0 : List W64 := [0x407a0080a0000004#64, 0x1012200020108200#64,
  0x6004229881800c40#64, 0x1424a82381080082#64]

def ASIF_BLOOM2_J0 : List W64 := [0x944048c061000000#64, 0x202000400e4134a0#64,
  0x40002130031a8180#64, 0x200422001159a816#64]

def as_if_j0f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond (BitVec.ult 0x7f800000#32 ax)
          (0x7fc00000#32)
        <|
      0x00000000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  let next1 := fun _ =>
    let xf : W := ax
    cond (BitVec.ule ax 0x40000000#32)
        (let x2 : DF := (asif_df_2prod xf xf)
        let r : DF := (asif_bessel_eval_df_poly ASIF_J0_S0_HI ASIF_J0_S0_LO 12#32 x2)
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule ax 0x40866666#32)
        (let d : DF := (asif_df_2sum xf (fneg 0x4019e8a9#32))
        let d := (asif_df_add_f d (fneg 0x33e971b4#32))
        let d := (asif_df_add_f d (fneg 0xa507a9cf#32))
        let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_J0_S1_HI ASIF_J0_S1_LO 16#32 d))
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ult ax 0x41000000#32)
        (let d : DF := (asif_df_2sum xf (fneg 0x40b0a47b#32))
        let d := (asif_df_add_f d (fneg 0xb39a7a37#32))
        let d := (asif_df_add_f d (fneg 0xa73a2beb#32))
        let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_J0_S2_HI ASIF_J0_S2_LO 20#32 d))
        (fadd r.hi r.lo))
      <|
    let r : DF := default
    let sv : DF := default
    let cv : DF := default
    let (r2, r) := (asif_bessel_payne_hanek xf)
    let q : W := r2
    let (sv, cv) := (asif_mc_sincos_reduced r)
    let cchi : DF := default
    let schi : DF := default
    let (cchi, schi) :=
      cond (q == 0#32)
        (let cchi := cv
        let schi := sv
        (cchi, schi))
        (let (cchi, schi) :=
          cond (q == 1#32)
            (let cchi := (DF.mk (fneg sv.hi) (fneg sv.lo))
            let schi := cv
            (cchi, schi))
            (let (cchi, schi) :=
              cond (q == 2#32)
                (let cchi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                let schi := (DF.mk (fneg sv.hi) (fneg sv.lo))
                (cchi, schi))
                (let cchi := sv
                let schi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                (cchi, schi))
            (cchi, schi))
        (cchi, schi))
    let invx : DF := default
    let invx :=
      cond (BitVec.ult ax 0x7e000000#32)
        (let invx := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xf 0x00000000#32))
        invx)
        (let xs : W := (fmul xf 0x1f800000#32)
        let invx := (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xs 0x00000000#32)) 0x1f800000#32)
        invx)
    let P : DF := default
    let Q : DF := default
    let (P, Q) :=
      cond (BitVec.ult ax 0x5c000000#32)
        (let u : DF := (asif_df_mul_f (asif_df_mul invx invx) 0x42800000#32)
        let P := (asif_bessel_eval_df_poly ASIF_J0_P_HI ASIF_J0_P_LO 12#32 u)
        let Q := (asif_df_mul (asif_bessel_eval_df_poly ASIF_J0_Q_HI ASIF_J0_Q_LO 12#32 u) invx)
        (P, Q))
        (let P := (DF.mk 0x3f800000#32 0x00000000#32)
        let Q := (asif_df_mul_f invx (fneg 0x3e000000#32))
        (P, Q))
    let osc : DF := (asif_df_add (asif_df_mul P cchi) (asif_df_mul (DF.mk (fneg Q.hi) (fneg Q.lo)) schi))
    let e : W := ((ax >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
    let res : DF := (asif_df_mul osc (asif_df_mul isq s2opi))
    (asif_mc_scale_df_pow2 res (-k))
  cond (((((at64 ASIF_BLOOM1_J0 ((ax * 0x9e3779b1#32) >>> 30)) >>> (((ax * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_J0 ((ax * 0x85ebca6b#32) >>> 30)) >>> (((ax * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_J0 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_J0 _hi) 1#32)) none) 54
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_J1 : List (List W) := [[0x3b1dd66c#32, 0x3a9dd665#32], [0x3de02ccb#32, 0x3d5fd6e3#32],
  [0x4122c686#32, 0x3405c768#32], [0x469e614e#32, 0x3b878e89#32], [0x487f00ac#32, 0xbaabc741#32],
  [0x498ec9b0#32, 0x3a3eac2f#32], [0x49ce4eee#32, 0x39c234e3#32], [0x4a4e754b#32, 0x39818440#32],
  [0x4a6a187c#32, 0x3971adb3#32], [0x4abe5518#32, 0x3990bf0d#32], [0x4c56f510#32, 0xb8db3a43#32],
  [0x4c86c184#32, 0xb8c70464#32], [0x504b3339#32, 0x3664f401#32], [0x5132cf51#32, 0xb596eda8#32],
  [0x516879f8#32, 0x35d85d5e#32], [0x527fa160#32, 0x3473e6e4#32], [0x528d4f94#32, 0xb57556ef#32],
  [0x533780d3#32, 0xb3d80f20#32], [0x541e1caf#32, 0x348af72b#32], [0x54d396c3#32, 0x34556d42#32],
  [0x5552d461#32, 0x345ec661#32], [0x5f8b9ee6#32, 0xaefc6cbd#32], [0x60296fb9#32, 0xadc4e763#32],
  [0x605cec66#32, 0xae72cddd#32], [0x63680603#32, 0xad46b161#32], [0x63ef805a#32, 0x2d0f1f63#32],
  [0x648cb490#32, 0xab394d5d#32], [0x650cde1c#32, 0x2c58b418#32], [0x650fab10#32, 0xac88542b#32],
  [0x657b28db#32, 0x2b77eb9f#32], [0x663ae086#32, 0x2be3418b#32], [0x668526d3#32, 0xab11a278#32],
  [0x66b853d0#32, 0x2ba92194#32], [0x67dc5141#32, 0x27e66c0b#32], [0x68ecd5e9#32, 0x29e096b3#32],
  [0x69096355#32, 0xaa1c60f3#32], [0x6938ba52#32, 0xaa0ebe4d#32], [0x697c7c88#32, 0xa9891c46#32],
  [0x69965f66#32, 0xaa349956#32], [0x6ac7223a#32, 0xa9195139#32], [0x6e35af19#32, 0xa7bfb509#32],
  [0x6f525f8e#32, 0x275b9c77#32], [0x710f0fef#32, 0xa3e0580e#32], [0x739cd0b0#32, 0x249cf2da#32],
  [0x742ceba5#32, 0xa3f311d5#32], [0x76a797ba#32, 0x239a8043#32], [0x774e6eeb#32, 0x235e29af#32],
  [0x79acf104#32, 0xa061d67f#32], [0x7e1a1c32#32, 0x1ef3e88f#32]]

def ASIF_BLOOM1_J1 : List W64 := [0xc108002042040410#64, 0x009c495c0002a202#64,
  0x080b106880008058#64, 0x0004810010080000#64]

def ASIF_BLOOM2_J1 : List W64 := [0x000a1c2020010412#64, 0x2030100282308420#64,
  0xa090049036008320#64, 0x4004810100080800#64]

def as_if_j1f_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond (BitVec.ult 0x7f800000#32 ax)
          (0x7fc00000#32)
        <|
      sign)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (cond (ax == 0#32)
          (x)
        <|
      cond (BitVec.ult ax 0x1000000#32)
          ((sign ||| (ax >>> 1)))
        <|
      (sign ||| (ax - 0x800000#32)))
    <|
  let next1 := fun _ =>
    let xf : W := ax
    let mag : W := default
    let mag :=
      cond (BitVec.ule ax 0x40000000#32)
        (let x2 : DF := (asif_df_2prod xf xf)
        let r : DF := (asif_df_mul_f (asif_bessel_eval_df_poly ASIF_J1_S0_HI ASIF_J1_S0_LO 12#32 x2) xf)
        let mag := (fadd r.hi r.lo)
        mag)
        (let mag :=
          cond (BitVec.ule ax 0x40b00000#32)
            (let d : DF := (asif_df_2sum xf (fneg 0x40753aac#32))
            let d := (asif_df_add_f d (fneg 0xb3a5090f#32))
            let d := (asif_df_add_f d (fneg 0xa76b00ab#32))
            let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_J1_S1_HI ASIF_J1_S1_LO 18#32 d))
            let mag := (fadd r.hi r.lo)
            mag)
            (let mag :=
              cond (BitVec.ult ax 0x41000000#32)
                (let d : DF := (asif_df_2sum xf (fneg 0x40e07fb0#32))
                let d := (asif_df_add_f d (fneg 0xb444b8db#32))
                let d := (asif_df_add_f d (fneg 0xa4d9136d#32))
                let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_J1_S2_HI ASIF_J1_S2_LO 17#32 d))
                let mag := (fadd r.hi r.lo)
                mag)
                (let r : DF := default
                let sv : DF := default
                let cv : DF := default
                let (r2, r) := (asif_bessel_payne_hanek xf)
                let q : W := ((r2 - 1#32) &&& 3#32)
                let (sv, cv) := (asif_mc_sincos_reduced r)
                let cchi : DF := default
                let schi : DF := default
                let (cchi, schi) :=
                  cond (q == 0#32)
                    (let cchi := cv
                    let schi := sv
                    (cchi, schi))
                    (let (cchi, schi) :=
                      cond (q == 1#32)
                        (let cchi := (DF.mk (fneg sv.hi) (fneg sv.lo))
                        let schi := cv
                        (cchi, schi))
                        (let (cchi, schi) :=
                          cond (q == 2#32)
                            (let cchi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                            let schi := (DF.mk (fneg sv.hi) (fneg sv.lo))
                            (cchi, schi))
                            (let cchi := sv
                            let schi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                            (cchi, schi))
                        (cchi, schi))
                    (cchi, schi))
                let invx : DF := default
                let invx :=
                  cond (BitVec.ult ax 0x7e000000#32)
                    (let invx := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xf 0x00000000#32))
                    invx)
                    (let xs : W := (fmul xf 0x1f800000#32)
                    let invx := (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xs 0x00000000#32)) 0x1f800000#32)
                    invx)
                let P : DF := default
                let Q : DF := default
                let (P, Q) :=
                  cond (BitVec.ult ax 0x5c000000#32)
                    (let u : DF := (asif_df_mul_f (asif_df_mul invx invx) 0x42800000#32)
                    let P := (asif_bessel_eval_df_poly ASIF_J1_P_HI ASIF_J1_P_LO 12#32 u)
                    let Q := (asif_df_mul (asif_bessel_eval_df_poly ASIF_J1_Q_HI ASIF_J1_Q_LO 12#32 u) invx)
                    (P, Q))
                    (let P := (DF.mk 0x3f800000#32 0x00000000#32)
                    let Q := (asif_df_mul_f invx 0x3ec00000#32)
                    (P, Q))
                let osc : DF := (asif_df_add (asif_df_mul P cchi) (asif_df_mul (DF.mk (fneg Q.hi) (fneg Q.lo)) schi))
                let e : W := ((ax >>> 23) - 127#32)
                let k : W := (e.sshiftRight 1)
                let em : W := (e - (2#32 * k))
                let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
                let isq : DF := (asif_bessel_inv_sqrt_norm xm)
                let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
                let res : DF := (asif_df_mul osc (asif_df_mul isq s2opi))
                let mag := (asif_mc_scale_df_pow2 res (-k))
                mag)
            mag)
        mag)
    (mag ^^^ sign)
  cond (((((at64 ASIF_BLOOM1_J1 ((ax * 0x9e3779b1#32) >>> 30)) >>> (((ax * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_J1 ((ax * 0x85ebca6b#32) >>> 30)) >>> (((ax * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_J1 _hi) 0#32)) (some (sign ^^^ (at1 (at2 ASIF_HARD_J1 _hi) 1#32))) none) 49
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_Y0_S0_HI : List W := [0xbd9726b5#32, 0x3e35de5a#32, 0xbc83ad8e#32, 0x3a0d3103#32,
  0xb71f4cbd#32, 0x33de7253#32, 0xb053773d#32, 0x2c91c9eb#32, 0xa898831a#32, 0x2478a61b#32]

def ASIF_Y0_S0_LO : List W := [0x30c685fc#32, 0x3001a143#32, 0x2f817d93#32, 0x2db7b974#32,
  0x2abdfc44#32, 0x23535926#32, 0x23959e32#32, 0x203d947e#32, 0x1c7c8675#32, 0x9791e4ed#32]

def ASIF_Y0_S1_HI : List W := [0x3f6121b9#32, 0xbefbf1c5#32, 0x3e61d89a#32, 0xbe678c73#32,
  0x3e603404#32, 0xbe51cb54#32, 0x3e4a125d#32, 0xbe469ada#32, 0x3e460469#32, 0xbe47bf1c#32,
  0x3e4b6f1d#32, 0xbe50da1d#32, 0x3e57e312#32, 0xbe609e8b#32, 0x3e6b3179#32, 0xbe75bc14#32,
  0x3e76bdb8#32, 0xbe5b49ef#32, 0x3e18ba6a#32, 0xbd8d1b56#32, 0x3c7b5564#32]

def ASIF_Y0_S1_LO : List W := [0xb27768ef#32, 0xb18dae20#32, 0xb16a1830#32, 0xb1a4b3c0#32,
  0x31585b24#32, 0xaf2d6862#32, 0xb1d356a1#32, 0xb18d55cf#32, 0x30dd64da#32, 0x2ff505bf#32,
  0xb18c7881#32, 0xb1f719fa#32, 0xb1f4d112#32, 0x31bbf43a#32, 0x30be7fc6#32, 0xb1e43bd8#32,
  0x305948c0#32, 0x31c303da#32, 0x312847b6#32, 0x310e5641#32, 0x2fc8e896#32]

def ASIF_Y0_S2_HI : List W := [0x3f0550ab#32, 0x3ba4e3f8#32, 0xbe85e76d#32, 0x3d20849e#32,
  0x3c05cc2d#32, 0x3a873f58#32, 0xbaa5794d#32, 0x39c7df63#32, 0xb911176d#32, 0x38773e49#32,
  0xb7cec9ef#32, 0x372c8881#32, 0xb6913f8b#32, 0x35f604a4#32, 0xb54feff8#32, 0x34b1c7a6#32,
  0xb42364da#32, 0x338cf161#32, 0xb2929892#32, 0x31fc95d3#32, 0xb232b760#32, 0x319c3103#32]

def ASIF_Y0_S2_LO : List W := [0x32e4f72a#32, 0xaea7e6bc#32, 0xb1fc87fd#32, 0x2fbe2c57#32,
  0x2fd19837#32, 0x2d920d9f#32, 0xae445e10#32, 0xacc310ac#32, 0xacc6fd91#32, 0x2bc08270#32,
  0xab5f9489#32, 0x2ad2822c#32, 0xa9e61352#32, 0xa958925d#32, 0x28a8672b#32, 0x2856e064#32,
  0xa78ab6fd#32, 0xa765e059#32, 0xa53f262e#32, 0x257934af#32, 0xa56bd843#32, 0x257f96ba#32]

def ASIF_Y0_S3_HI : List W := [0xbece1a13#32, 0x3d504e49#32, 0x3d6fb6ad#32, 0xbbe08b7f#32,
  0xbb0f195e#32, 0x394cc13b#32, 0x38559610#32, 0xb6a431b9#32, 0xb49d90bc#32, 0xb2bbb76a#32,
  0x32a29810#32, 0xb17b56b0#32, 0x3052c55c#32, 0xaf4bbb0c#32, 0x2e436c67#32, 0xad4260d7#32,
  0x2c4640e0#32, 0xab215fb4#32, 0x2984c2d5#32]

def ASIF_Y0_S3_LO : List W := [0x3215ed5f#32, 0x3090367f#32, 0xb0015e20#32, 0x2e699f08#32,
  0xae1dfb02#32, 0x2c23a40b#32, 0xa9a4c85b#32, 0xa9960d94#32, 0x284634dc#32, 0x26450102#32,
  0x234a8363#32, 0xa4ea4541#32, 0x237ce881#32, 0xa2c392ec#32, 0x214bee3c#32, 0x204f640f#32,
  0x1f40aed8#32, 0x1ed56830#32, 0x1cf62c26#32]

def ASIF_Y0_S4_HI : List W := [0x3e99a665#32, 0xbcad77b1#32, 0xbd44b4e3#32, 0x3b5978a5#32,
  0x3b0e9af4#32, 0xb9136eb9#32, 0xb840bbf2#32, 0x36354914#32, 0x351a553b#32, 0xb305140e#32,
  0xb1a2154f#32, 0x2f7d3750#32, 0x2df8d20f#32, 0xabb7ee8e#32, 0xaa09e38d#32, 0x260fd6d1#32]

def ASIF_Y0_S4_LO : List W := [0x2fd2f4b5#32, 0x30603b2a#32, 0xb0197e8b#32, 0x2e9552a8#32,
  0x2e3fbcd8#32, 0x2b62c408#32, 0xabfec95e#32, 0xa9b8d6cd#32, 0xa787008f#32, 0x26bd6ad6#32,
  0xa4e953c6#32, 0x226f72b8#32, 0xa16c4444#32, 0x1f7fa7de#32, 0x9d208905#32, 0x198ab509#32]

def ASIF_Y1_S0_HI : List W := [0xbe48c331#32, 0x3d5e9cbb#32, 0xbb41adcc#32, 0x38963ee0#32,
  0xb5853c05#32, 0x321972d2#32, 0xae78671a#32, 0x2a95270d#32, 0xa68a3a57#32, 0x224bc5b9#32,
  0x9df49d05#32, 0x196e987f#32]

def ASIF_Y1_S0_LO : List W := [0x31bc3437#32, 0xafe292d6#32, 0x2e6d6835#32, 0xa9485a0e#32,
  0xa94776eb#32, 0x25ddeea3#32, 0xa1d205d0#32, 0x1e69f453#32, 0x19a08415#32, 0x15f3cd50#32,
  0x8fc66dea#32, 0x0b58ee7c#32]

def ASIF_Y1_S1_HI : List W := [0x3f055242#32, 0xbdf2b7c1#32, 0xbd06957a#32, 0xbb9d36f6#32,
  0x3bf338e4#32, 0xbb2a14ee#32, 0x3a8bd5a6#32, 0xba0596c3#32, 0x397753d7#32, 0xb8e1fd9f#32,
  0x384e8c80#32, 0xb7bca8aa#32, 0x372c22a5#32, 0xb69d2501#32, 0x360ff1f6#32, 0xb582c48f#32,
  0x34e4f64d#32, 0xb44cee82#32, 0x33dd8246#32, 0xb374503c#32, 0x32b4c94b#32, 0xb16cc0af#32]

def ASIF_Y1_S1_LO : List W := [0x3205e029#32, 0xb005ee4e#32, 0xb0e9321b#32, 0xae5c2bad#32,
  0xae3ca3ff#32, 0xae433b74#32, 0xae678a4b#32, 0x2c4cba56#32, 0x2c22495a#32, 0xac20c994#32,
  0xab155ec1#32, 0xab7f0724#32, 0xaa137b45#32, 0xa79b14e4#32, 0xa866eabb#32, 0x288e8ffd#32,
  0xa78f3daa#32, 0x27923fb6#32, 0x271187d6#32, 0x26ee1f07#32, 0xa640ebff#32, 0x21b0edbd#32]

def ASIF_Y1_S2_HI : List W := [0x3ed1c909#32, 0xbd93bf8f#32, 0xbe3a4832#32, 0x3cc25826#32,
  0x3c3a32a7#32, 0xba81a9b4#32, 0xb9c68200#32, 0x381d2774#32, 0x3621c25e#32, 0x34db5a0e#32,
  0xb487dfff#32, 0x336c9c2d#32, 0xb262650f#32, 0x31859884#32, 0xb08ba25c#32]

def ASIF_Y1_S2_LO : List W := [0x320ee4f9#32, 0xb169ae1b#32, 0xb1928a07#32, 0x2e9b3742#32,
  0x2d8f1ec1#32, 0xae06a0b5#32, 0x2d6f61f3#32, 0x2ba66460#32, 0x299e7c0b#32, 0xa78e587d#32,
  0xa76916fa#32, 0xa637e921#32, 0xa5f6691d#32, 0xa5494a77#32, 0x23440477#32]

def ASIF_Y1_S3_HI : List W := [0xbeae3e2b#32, 0x3d005cfc#32, 0x3d50aec9#32, 0xbb885195#32,
  0xbb0df36e#32, 0x3919be3f#32, 0x3842dca0#32, 0xb64030c9#32, 0xb512af36#32, 0x32db166e#32,
  0x31c05852#32, 0xafd3f36b#32, 0x2c2287ae#32, 0xac9d7f3a#32, 0x2ba5e5bf#32, 0xaa54733e#32,
  0x28ea5dca#32, 0xa739ae8e#32, 0x250f1b1c#32]

def ASIF_Y1_S3_LO : List W := [0x3210f3e6#32, 0x302e3945#32, 0x30dfe3e2#32, 0x2de9eb94#32,
  0x2e4dba1a#32, 0x2b1e86a3#32, 0x2be9e794#32, 0x298f0d26#32, 0x28291d7b#32, 0x2586f771#32,
  0xa4b46a88#32, 0xa33d315e#32, 0x1fb64776#32, 0x1f8062af#32, 0x9d31a313#32, 0x1d81c6b9#32,
  0x9c4ee6de#32, 0x9aa2f4cd#32, 0x18b024dd#32]

def ASIF_HARD_Y0 : List (List W) := [[0x00762880#32, 0xc25ee64f#32], [0x03a69921#32, 0xc2536f2b#32],
  [0x04c427f3#32, 0xc24f7cf9#32], [0x04e2c15f#32, 0xc24f1e79#32], [0x05f619c7#32, 0xc24b6161#32],
  [0x06b31d10#32, 0xc248a8c8#32], [0x0a221ddb#32, 0xc23c8ebe#32], [0x0a3d47cf#32, 0xc23c29c1#32],
  [0x0b15ffea#32, 0xc23939aa#32], [0x0b8b475a#32, 0xc237a625#32], [0x0f1bb1b2#32, 0xc22b027b#32],
  [0x1139a130#32, 0xc2238063#32], [0x11cd5087#32, 0xc2217ad3#32], [0x1219dca5#32, 0xc2207307#32],
  [0x1574c7dc#32, 0xc214ad2d#32], [0x169fdac9#32, 0xc210775d#32], [0x16d00fc1#32, 0xc20fcb8b#32],
  [0x1919df64#32, 0xc207bceb#32], [0x1bc6f68e#32, 0xc1fc8425#32], [0x1c7d909a#32, 0xc1f7c041#32],
  [0x1d0be8fd#32, 0xc1f3b811#32], [0x1da64344#32, 0xc1ef4f59#32], [0x1e0ea3b7#32, 0xc1ec8f6f#32],
  [0x1fccd601#32, 0xc1e0206f#32], [0x1fee5082#32, 0xc1df5b0f#32], [0x2090ae8b#32, 0xc1dad647#32],
  [0x2272c0ec#32, 0xc1cd9c61#32], [0x258298f4#32, 0xc1b80e93#32], [0x260dd5f3#32, 0xc1b41b39#32],
  [0x270a3811#32, 0xc1ad2d75#32], [0x2acf8653#32, 0xc1926583#32], [0x2bf1026e#32, 0xc18a9309#32],
  [0x2d394914#32, 0xc18152af#32], [0x2d82cc71#32, 0xc17f21fe#32], [0x30393ca8#32, 0xc1584960#32],
  [0x355aa187#32, 0xc10ffeb3#32], [0x35be9ea8#32, 0xc10a54c3#32], [0x36b0990d#32, 0xc0f9fa35#32],
  [0x38f766c4#32, 0xc0baa066#32], [0x3951068a#32, 0xc0aff08f#32], [0x39f116f4#32, 0xc09ee963#32],
  [0x3bfa03fe#32, 0xc04b5f88#32], [0x3c5711df#32, 0xc035429d#32], [0x408277e1#32, 0xbd41959f#32],
  [0x40b1fb8d#32, 0xbeacbb9b#32], [0x44690392#32, 0x3cd14df4#32], [0x4574da95#32, 0x3c04f597#32],
  [0x459107a9#32, 0xb9f3fde7#32], [0x45d31f4f#32, 0x3bcde0d1#32], [0x4695ac7d#32, 0x392193c1#32],
  [0x472d9011#32, 0x3a8169d9#32], [0x4a279612#32, 0xb9f96610#32], [0x4a714d30#32, 0x397fbaa2#32],
  [0x4aef8944#32, 0x38db0e7f#32], [0x4c4bf5c4#32, 0xb8c51a1e#32], [0x4c953e7b#32, 0x38a2a6d7#32],
  [0x4cd717c4#32, 0x37566149#32], [0x4ec679a6#32, 0x373a8375#32], [0x503fbf5b#32, 0xb64ff4e1#32],
  [0x5249fc65#32, 0xb5d05400#32], [0x525638da#32, 0xb5bacc6f#32], [0x5390f06a#32, 0xb5353edf#32],
  [0x54e3913d#32, 0x349876b9#32], [0x556e274d#32, 0x3451c90a#32], [0x567886f4#32, 0x3395dd2b#32],
  [0x5f8b9ee6#32, 0xaefc6cbd#32], [0x60296fb9#32, 0xadc4e763#32], [0x605cec66#32, 0xae72cddd#32],
  [0x63680603#32, 0xad46b161#32], [0x63ef805a#32, 0x2d0f1f63#32], [0x648cb490#32, 0xab394d5d#32],
  [0x650cde1c#32, 0x2c58b418#32], [0x650fab10#32, 0xac88542b#32], [0x657b28db#32, 0x2b77eb9f#32],
  [0x663ae086#32, 0x2be3418b#32], [0x668526d3#32, 0xab11a278#32], [0x66b853d0#32, 0x2ba92194#32],
  [0x67dc5141#32, 0x27e66c0b#32], [0x68ecd5e9#32, 0x29e096b3#32], [0x69096355#32, 0xaa1c60f3#32],
  [0x6938ba52#32, 0xaa0ebe4d#32], [0x697c7c88#32, 0xa9891c46#32], [0x69965f66#32, 0xaa349956#32],
  [0x6ac7223a#32, 0xa9195139#32], [0x6e35af19#32, 0xa7bfb509#32], [0x6f525f8e#32, 0x275b9c77#32],
  [0x710f0fef#32, 0xa3e0580e#32], [0x739cd0b0#32, 0x249cf2da#32], [0x742ceba5#32, 0xa3f311d5#32],
  [0x76a797ba#32, 0x239a8043#32], [0x774e6eeb#32, 0x235e29af#32], [0x79acf104#32, 0xa061d67f#32],
  [0x7e1a1c32#32, 0x1ef3e88f#32]]

def ASIF_BLOOM1_Y0 : List W64 := [0x8d0b22206a040490#64, 0x208e7aac59a20a0e#64,
  0x08230020a206135b#64, 0x061415107812a421#64]

def ASIF_BLOOM2_Y0 : List W64 := [0x244198208503c490#64, 0x0ab5000203d09704#64,
  0x8c3347d03a68c002#64, 0x0904957d0e381188#64]

def as_if_y0f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (0xff800000#32)
    <|
  cond (BitVec.ule 0x7f800000#32 ux)
      (cond (ux == 0x7f800000#32)
          (0x00000000#32)
        <|
      0x7fc00000#32)
    <|
  let next1 := fun _ =>
    let two_o_pi : DF := (DF.mk 0x3f22f983#32 0x32dc9c88#32)
    cond (BitVec.ule ux 0x3f400000#32)
        (let lnx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
        let j0_v : DF := default
        let ry0 : DF := default
        let (j0_v, ry0) :=
          cond (BitVec.ult ux 0x32800000#32)
            (let j0_v := (DF.mk 0x3f800000#32 0x00000000#32)
            let ry0 := (DF.mk (at1 ASIF_Y0_S0_HI 0#32) (at1 ASIF_Y0_S0_LO 0#32))
            (j0_v, ry0))
            (let x2 : DF := (asif_df_2prod x x)
            let j0_v := (asif_bessel_eval_df_poly ASIF_J0_S0_HI ASIF_J0_S0_LO 12#32 x2)
            let ry0 := (asif_bessel_eval_df_poly ASIF_Y0_S0_HI ASIF_Y0_S0_LO 10#32 x2)
            (j0_v, ry0))
        let t : DF := (asif_df_mul two_o_pi (asif_df_mul lnx j0_v))
        let t := { t with lo := (fmaf (fmul lnx.hi j0_v.hi) 0x25a94fe1#32 t.lo) }
        let r : DF := (asif_df_add t ry0)
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule ux 0x3fb00000#32)
        (let d : DF := (asif_df_2sum x (fneg 0x3f64c176#32))
        let d := (asif_df_add_f d (fneg 0xb2657d03#32))
        let d := (asif_df_add_f d (fneg 0x258f54e9#32))
        let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y0_S1_HI ASIF_Y0_S1_LO 21#32 d))
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule ux 0x40400000#32)
        (let d : DF := (asif_df_2sum x (fneg 0x400c0000#32))
        let r : DF := (asif_bessel_eval_df_poly ASIF_Y0_S2_HI ASIF_Y0_S2_LO 22#32 d)
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule ux 0x40b00000#32)
        (let d : DF := (asif_df_2sum x (fneg 0x407d4a9a#32))
        let d := (asif_df_add_f d (fneg 0x33d9856a#32))
        let d := (asif_df_add_f d (fneg 0xa707c1ac#32))
        let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y0_S3_HI ASIF_Y0_S3_LO 19#32 d))
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ult ux 0x41000000#32)
        (let d : DF := (asif_df_2sum x (fneg 0x40e2c0ee#32))
        let d := (asif_df_add_f d (fneg 0x339ce420#32))
        let d := (asif_df_add_f d (fneg 0x2739a22d#32))
        let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y0_S4_HI ASIF_Y0_S4_LO 16#32 d))
        (fadd r.hi r.lo))
      <|
    let r : DF := default
    let sv : DF := default
    let cv : DF := default
    let (r2, r) := (asif_bessel_payne_hanek x)
    let q : W := r2
    let (sv, cv) := (asif_mc_sincos_reduced r)
    let cchi : DF := default
    let schi : DF := default
    let (cchi, schi) :=
      cond (q == 0#32)
        (let cchi := cv
        let schi := sv
        (cchi, schi))
        (let (cchi, schi) :=
          cond (q == 1#32)
            (let cchi := (DF.mk (fneg sv.hi) (fneg sv.lo))
            let schi := cv
            (cchi, schi))
            (let (cchi, schi) :=
              cond (q == 2#32)
                (let cchi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                let schi := (DF.mk (fneg sv.hi) (fneg sv.lo))
                (cchi, schi))
                (let cchi := sv
                let schi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                (cchi, schi))
            (cchi, schi))
        (cchi, schi))
    let invx : DF := default
    let invx :=
      cond (BitVec.ult ux 0x7e000000#32)
        (let invx := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
        invx)
        (let xs : W := (fmul x 0x1f800000#32)
        let invx := (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xs 0x00000000#32)) 0x1f800000#32)
        invx)
    let P : DF := default
    let Q : DF := default
    let (P, Q) :=
      cond (BitVec.ult ux 0x5c000000#32)
        (let u : DF := (asif_df_mul_f (asif_df_mul invx invx) 0x42800000#32)
        let P := (asif_bessel_eval_df_poly ASIF_J0_P_HI ASIF_J0_P_LO 12#32 u)
        let Q := (asif_df_mul (asif_bessel_eval_df_poly ASIF_J0_Q_HI ASIF_J0_Q_LO 12#32 u) invx)
        (P, Q))
        (let P := (DF.mk 0x3f800000#32 0x00000000#32)
        let Q := (asif_df_mul_f invx (fneg 0x3e000000#32))
        (P, Q))
    let osc : DF := (asif_df_add (asif_df_mul P schi) (asif_df_mul Q cchi))
    let e : W := ((ux >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ux &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
    let res : DF := (asif_df_mul osc (asif_df_mul isq s2opi))
    (asif_mc_scale_df_pow2 res (-k))
  cond (((((at64 ASIF_BLOOM1_Y0 ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_Y0 ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_Y0 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_Y0 _hi) 1#32)) none) 93
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_Y1 : List (List W) := [[0x3ae2c5e3#32, 0xc3b7fb2b#32], [0x3ee80c94#32, 0xbfccc54f#32],
  [0x3f13d79b#32, 0xbfa6aa7b#32], [0x3fa921ae#32, 0xbf0891a5#32], [0x4149c85d#32, 0xbe2e933d#32],
  [0x435f235a#32, 0x3d278479#32], [0x436f3946#32, 0xbd487f37#32], [0x436fccbd#32, 0xbd4c3a49#32],
  [0x43948e84#32, 0xbcc69a99#32], [0x45363b1d#32, 0xbc55c2d5#32], [0x458c9d7e#32, 0xbc40f5a9#32],
  [0x461cc6d8#32, 0xbb00ddab#32], [0x463fb848#32, 0x3ac057c3#32], [0x469cd255#32, 0x3b87a101#32],
  [0x46b92764#32, 0xbacc7b4d#32], [0x4780e04a#32, 0x3af5ec24#32], [0x478927e9#32, 0x3ad9f757#32],
  [0x48e7df3a#32, 0x3a6962ef#32], [0x48ef7afc#32, 0x3a326219#32], [0x494d272b#32, 0xb9efbae4#32],
  [0x49b73d0a#32, 0x39ca2542#32], [0x4ab28874#32, 0x39488b15#32], [0x4b77cf1a#32, 0x392b38af#32],
  [0x4dabbde8#32, 0x382bbf3d#32], [0x4f884e7b#32, 0xb6fd9ff5#32], [0x4f9a7613#32, 0x37146b44#32],
  [0x50e6448a#32, 0xb6808715#32], [0x5296a548#32, 0x35bbe75e#32], [0x546b6fe0#32, 0x34ca526d#32],
  [0x54b3b0ae#32, 0x343a16cd#32], [0x55a3f584#32, 0xb2f5c195#32], [0x56b54373#32, 0xb2388d75#32],
  [0x57a0a7b3#32, 0x31020e43#32], [0x58e5eba3#32, 0xb22010a1#32], [0x59554a4b#32, 0xb11bbc35#32],
  [0x598da6e2#32, 0xb21f4195#32], [0x5a2d9274#32, 0xb1d33f49#32], [0x5d1b6291#32, 0x2f94067c#32],
  [0x5d265577#32, 0x2f4f8a09#32], [0x5e9ad8ca#32, 0x2e3fc30b#32], [0x603fa30a#32, 0x2e6fa5bb#32],
  [0x61f865ab#32, 0xadce58d3#32], [0x62436781#32, 0x2c886643#32], [0x64bca1b6#32, 0xac6a28f0#32],
  [0x64c454cc#32, 0x2b15b911#32], [0x65a43b42#32, 0xaaf1e6ff#32], [0x664f7432#32, 0x2b8e9287#32],
  [0x691f4be3#32, 0xaa7f81bb#32], [0x69c8ad0d#32, 0xaa1ffcd6#32], [0x69d8ea10#32, 0x295b86c7#32],
  [0x6aa1a879#32, 0xa995a49d#32], [0x6afd65eb#32, 0xa9275f61#32], [0x6b0f6eff#32, 0xa915ec1b#32],
  [0x6dc72613#32, 0x28193e4b#32], [0x6e4ddcdf#32, 0x27cdcd5d#32], [0x7162d91d#32, 0xa61f383b#32],
  [0x72499216#32, 0xa5cdac90#32], [0x729014a6#32, 0xa5bbf7f1#32], [0x73c06e14#32, 0x24ddf8a1#32],
  [0x768a19e3#32, 0x22e8a58b#32], [0x769c52f4#32, 0xa3b7ed6c#32], [0x778f6923#32, 0xa20e02af#32],
  [0x781f0b40#32, 0x213bdd27#32], [0x79858eb0#32, 0x2244edad#32], [0x7b2ce814#32, 0xa13ed477#32],
  [0x7c53ada5#32, 0x20c32320#32], [0x7deeca43#32, 0x1f015983#32]]

def ASIF_BLOOM1_Y1 : List W64 := [0x016b00c834a000c4#64, 0x0020a00022108001#64,
  0x40912e9801a40850#64, 0x16059023b1080006#64]

def ASIF_BLOOM2_Y1 : List W64 := [0x0440084ae1005000#64, 0x48a102010e513490#64,
  0x20082110c10a0310#64, 0x000442085150a07f#64]

def as_if_y1f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (0xff800000#32)
    <|
  cond (BitVec.ule 0x7f800000#32 ux)
      (cond (ux == 0x7f800000#32)
          (0x00000000#32)
        <|
      0x7fc00000#32)
    <|
  let next1 := fun _ =>
    let two_o_pi : DF := (DF.mk 0x3f22f983#32 0x32dc9c88#32)
    cond (BitVec.ult ux 0x32800000#32)
        (let ex : W := default
        let m_bits : W := default
        let (ex, m_bits) :=
          cond (BitVec.ult ux 0x800000#32)
            (let lz : W := ((clz ux) - 8#32)
            let ex := ((-126#32) - lz)
            let m_bits := ((ux <<< lz.toNat) &&& 0x7fffff#32)
            (ex, m_bits))
            (let ex := ((ux >>> 23) - 127#32)
            let m_bits := (ux &&& 0x7fffff#32)
            (ex, m_bits))
        cond (m_bits == 0x40a608#32)
            (cond (BitVec.sle 130#32 (-ex))
                (0xff800000#32)
              <|
            (0xbed89169#32 + ((-ex) <<< 23)))
          <|
        let mx : W := (0x3f800000#32 ||| m_bits)
        let neg_t : DF := (DF.mk (fneg two_o_pi.hi) (fneg two_o_pi.lo))
        let q : DF := (asif_df_div neg_t (DF.mk mx 0x00000000#32))
        (asif_mc_scale_df_pow2 q (-ex)))
      <|
    cond (BitVec.ule ux 0x3fc00000#32)
        (let x2 : DF := (asif_df_2prod x x)
        let lnx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
        let j1_v : DF := (asif_df_mul_f (asif_bessel_eval_df_poly ASIF_J1_S0_HI ASIF_J1_S0_LO 12#32 x2) x)
        let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
        let inner : DF := (asif_df_add (asif_df_mul lnx j1_v) (DF.mk (fneg invx.hi) (fneg invx.lo)))
        let lead : DF := (asif_df_mul two_o_pi inner)
        let lead := { lead with lo := (fmaf inner.hi 0x25a94fe1#32 lead.lo) }
        let ry1 : DF := (asif_df_mul_f (asif_bessel_eval_df_poly ASIF_Y1_S0_HI ASIF_Y1_S0_LO 12#32 x2) x)
        let r : DF := (asif_df_add lead ry1)
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule ux 0x40500000#32)
        (let d : DF := (asif_df_2sum x (fneg 0x400c9df7#32))
        let d := (asif_df_add_f d (fneg 0xb3b200dc#32))
        let d := (asif_df_add_f d (fneg 0x26b90b87#32))
        let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y1_S1_HI ASIF_Y1_S1_LO 22#32 d))
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule ux 0x40900000#32)
        (let d : DF := (asif_df_2sum x (fneg 0x40780000#32))
        let r : DF := (asif_bessel_eval_df_poly ASIF_Y1_S2_HI ASIF_Y1_S2_LO 15#32 d)
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ult ux 0x41000000#32)
        (let d : DF := (asif_df_2sum x (fneg 0x40adbff2#32))
        let d := (asif_df_add_f d (fneg 0x34687b03#32))
        let d := (asif_df_add_f d (fneg 0xa6c40309#32))
        let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y1_S3_HI ASIF_Y1_S3_LO 19#32 d))
        (fadd r.hi r.lo))
      <|
    let r : DF := default
    let sv : DF := default
    let cv : DF := default
    let (r2, r) := (asif_bessel_payne_hanek x)
    let q : W := ((r2 - 1#32) &&& 3#32)
    let (sv, cv) := (asif_mc_sincos_reduced r)
    let cchi : DF := default
    let schi : DF := default
    let (cchi, schi) :=
      cond (q == 0#32)
        (let cchi := cv
        let schi := sv
        (cchi, schi))
        (let (cchi, schi) :=
          cond (q == 1#32)
            (let cchi := (DF.mk (fneg sv.hi) (fneg sv.lo))
            let schi := cv
            (cchi, schi))
            (let (cchi, schi) :=
              cond (q == 2#32)
                (let cchi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                let schi := (DF.mk (fneg sv.hi) (fneg sv.lo))
                (cchi, schi))
                (let cchi := sv
                let schi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                (cchi, schi))
            (cchi, schi))
        (cchi, schi))
    let invx : DF := default
    let invx :=
      cond (BitVec.ult ux 0x7e000000#32)
        (let invx := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
        invx)
        (let xs : W := (fmul x 0x1f800000#32)
        let invx := (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xs 0x00000000#32)) 0x1f800000#32)
        invx)
    let P : DF := default
    let Q : DF := default
    let (P, Q) :=
      cond (BitVec.ult ux 0x5c000000#32)
        (let u : DF := (asif_df_mul_f (asif_df_mul invx invx) 0x42800000#32)
        let P := (asif_bessel_eval_df_poly ASIF_J1_P_HI ASIF_J1_P_LO 12#32 u)
        let Q := (asif_df_mul (asif_bessel_eval_df_poly ASIF_J1_Q_HI ASIF_J1_Q_LO 12#32 u) invx)
        (P, Q))
        (let P := (DF.mk 0x3f800000#32 0x00000000#32)
        let Q := (asif_df_mul_f invx 0x3ec00000#32)
        (P, Q))
    let osc : DF := (asif_df_add (asif_df_mul P schi) (asif_df_mul Q cchi))
    let e : W := ((ux >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ux &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
    let res : DF := (asif_df_mul osc (asif_df_mul isq s2opi))
    (asif_mc_scale_df_pow2 res (-k))
  cond (((((at64 ASIF_BLOOM1_Y1 ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_Y1 ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_Y1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_Y1 _hi) 1#32)) none) 67
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_I0_0_4_HI : List W := [0x40881342#32, 0x409944f2#32, 0x3fedc325#32, 0x3eb76754#32,
  0x3d27a4c9#32, 0x3b49ba24#32, 0x392b6c9a#32, 0x36d860b5#32, 0x3452a6bf#32, 0x31a2e274#32,
  0x2eccd2b8#32, 0x2bd596ff#32, 0x28bb7446#32]

def ASIF_I0_0_4_LO : List W := [0x339b4a51#32, 0x32c307c7#32, 0xb37a2d4f#32, 0x31e4fc05#32,
  0x30c56fa2#32, 0x2ea71e52#32, 0xac9bbe01#32, 0xa980eb54#32, 0xa78d9f15#32, 0xa4c19539#32,
  0x21dab435#32, 0x9f6aecc3#32, 0x1bbc33e1#32]

def ASIF_I0_4_6_HI : List W := [0x41d9eb42#32, 0x41c2af65#32, 0x4132fb61#32, 0x405e3c21#32,
  0x3f51223d#32, 0x3e1e7da1#32, 0x3cc9653b#32, 0x3b5c4117#32, 0x39d39f34#32, 0x38353cca#32,
  0x368c1b02#32, 0x34c54926#32, 0x32ff479d#32, 0x311b4d81#32, 0x2f2c73b9#32]

def ASIF_I0_4_6_LO : List W := [0xb42698c5#32, 0x34971f80#32, 0xb3e30bc5#32, 0xb3ff8d68#32,
  0x326be585#32, 0x31ecd556#32, 0xb028de5c#32, 0x2e1b2767#32, 0xaccfdebd#32, 0xabaee0af#32,
  0xa87f53ae#32, 0xa823600b#32, 0xa60d6ab8#32, 0x24a56cd2#32, 0xa2b7ad8c#32]

def ASIF_I0_6_8_HI : List W := [0x4328980a#32, 0x431c0a02#32, 0x42924d78#32, 0x41b86e51#32,
  0x40af78c7#32, 0x3f8635d3#32, 0x3e2bc402#32, 0x3cbd0ada#32, 0x3b368e65#32, 0x399d1374#32,
  0x37f3c6f6#32, 0x362c40db#32, 0x345f8bb7#32, 0x32886674#32, 0x3097d0df#32]

def ASIF_I0_6_8_LO : List W := [0x36c6b905#32, 0xb41e8231#32, 0xb5ba4839#32, 0xb45cb3e7#32,
  0xb19cf5c9#32, 0x33419482#32, 0xb18749f5#32, 0x30643842#32, 0x2ea2fdc1#32, 0xacbb7e3e#32,
  0x29de1c4d#32, 0x27f2901f#32, 0xa791fd76#32, 0x2653657f#32, 0xa2f950a8#32]

def ASIF_I1X_0_4_HI : List W := [0x3f9944f2#32, 0x3f6dc325#32, 0x3e898d7f#32, 0x3d27a4c9#32,
  0x3b7c28ad#32, 0x39809173#32, 0x373d549e#32, 0x34d2a6bf#32, 0x32373ec5#32, 0x2f8003b3#32,
  0x2c92c432#32, 0x298c9983#32, 0x26643781#32]

def ASIF_I1X_0_4_LO : List W := [0x31c307c7#32, 0xb2fa2d4f#32, 0x31abbd03#32, 0x30c56fa2#32,
  0x2ed0e606#32, 0x2d0b317b#32, 0x2a870347#32, 0xa80d758f#32, 0xa5525d4e#32, 0xa2e8663e#32,
  0x1ffd5e03#32, 0x1cba2a07#32, 0x1987d773#32]

def ASIF_I1_4_6_HI : List W := [0x41c2af65#32, 0x41b2fb61#32, 0x4126ad18#32, 0x4051223d#32,
  0x3f461d0a#32, 0x3e170bec#32, 0x3cc0b8f4#32, 0x3b539f34#32, 0x39cbe455#32, 0x382f21c7#32,
  0x3687a7b4#32, 0x34bf73ca#32, 0x32f8196c#32, 0x3117373d#32, 0x2f281a6f#32]

def ASIF_I1_4_6_LO : List W := [0x34971f80#32, 0xb4630bc4#32, 0x34c05617#32, 0x336be53d#32,
  0xb2303d52#32, 0x2e36b33a#32, 0x3026547b#32, 0xae764a63#32, 0x2d285053#32, 0xab0b7956#32,
  0x2a34a531#32, 0xa8253381#32, 0x23b6578a#32, 0x243f0c8f#32, 0xa2f01bfe#32]

def ASIF_I1_6_8_HI : List W := [0x431c0a02#32, 0x43124d78#32, 0x428a52bd#32, 0x41af78c7#32,
  0x40a7c348#32, 0x3f80d301#32, 0x3e25697f#32, 0x3cb68e65#32, 0x3b30b5d6#32, 0x39985c5e#32,
  0x37ece2bc#32, 0x3627a716#32, 0x3459e26e#32, 0x32851f3e#32, 0x30945633#32]

def ASIF_I1_6_8_LO : List W := [0xb41e8236#32, 0xb63a4839#32, 0xb629619b#32, 0xb29cf9bf#32,
  0x33e3aa56#32, 0x331a9a5d#32, 0x314c2edd#32, 0x301201ea#32, 0x2eb293ee#32, 0xad25b3be#32,
  0x2819d93a#32, 0x29366f48#32, 0x27788346#32, 0x25e412b3#32, 0x22981198#32]

def ASIF_P0_0_16_HI : List W := [0x3f808254#32, 0x3b84bc27#32, 0x389f91d4#32, 0x36381ccd#32,
  0x34223252#32, 0x3244caa2#32, 0x309b40a3#32, 0x2f19b6f4#32, 0x2db72d64#32, 0x2c83aece#32,
  0x2ba25ea9#32, 0x2abfea8f#32]

def ASIF_P0_0_16_LO : List W := [0xb31505a2#32, 0x2ea52cbc#32, 0x2b6afc35#32, 0x29473814#32,
  0xa777496e#32, 0xa59862c5#32, 0x243c24c5#32, 0xa230d497#32, 0xa13bedf3#32, 0xa049b28a#32,
  0x1e0642f2#32, 0x9da6b065#32]

def ASIF_P0_16_8_HI : List W := [0x3f819695#32, 0x3b8ffc5c#32, 0x38cc8c9c#32, 0x369fc113#32,
  0x34ebb9f5#32, 0x338e5235#32, 0x32171e76#32, 0xb0bfd6f7#32, 0xb09fa74c#32, 0xaee84b5d#32,
  0x2ec324c8#32, 0x2d4418b4#32, 0xacdc62b9#32]

def ASIF_P0_16_8_LO : List W := [0x335a23a6#32, 0x2f069499#32, 0x2c3adaab#32, 0xa99a65c7#32,
  0x28470411#32, 0xa3538692#32, 0xa51f066c#32, 0xa413fd4e#32, 0x217ffb4a#32, 0x9f66d3e6#32,
  0x2271706b#32, 0xa098f452#32, 0x20088aa0#32]

def ASIF_P1_0_16_HI : List W := [0x3f7cf849#32, 0xbc43e9e0#32, 0xb902ce9c#32, 0xb67d7a03#32,
  0xb44d0168#32, 0xb26c5c52#32, 0xb0b43a84#32, 0xaf2e230f#32, 0xadcbe6b9#32, 0xac908c91#32,
  0xabaee19c#32, 0xaacc9fc6#32]

def ASIF_P1_0_16_LO : List W := [0x312dbdff#32, 0x2fcf1546#32, 0xaccccf07#32, 0xa9e5a998#32,
  0x2766a63e#32, 0x256a1fbb#32, 0x24321ba8#32, 0x1fb53f9b#32, 0x20ae8bef#32, 0x1f00f7cf#32,
  0x1dc4731c#32, 0x1e42dd1d#32]

def ASIF_P1_16_8_HI : List W := [0x3f76b60f#32, 0xbc4cf4ae#32, 0xb921103c#32, 0xb6d1db6b#32,
  0xb50cdc75#32, 0xb3a2408f#32, 0xb22e82a5#32, 0x30b752b7#32, 0x30a9f291#32, 0x2f0c04f6#32,
  0xaec8d831#32, 0xad5f316d#32, 0x2ce0da18#32]

def ASIF_P1_16_8_LO : List W := [0xb1dfdefe#32, 0x2f8f6a87#32, 0xace44642#32, 0x28afadac#32,
  0x28fd270d#32, 0x271d1d60#32, 0x25d7f2f2#32, 0x23dae321#32, 0xa30bcf64#32, 0xa2245df8#32,
  0xa127249f#32, 0xa0f76984#32, 0xa00062e8#32]

def ASIF_HARD_I0 : List (List W) := [[0x3a000000#32, 0x3f800001#32], [0x3f89672b#32, 0x3fa79dce#32],
  [0x412f81d4#32, 0x45dd2c88#32], [0x417347ec#32, 0x48ca3035#32], [0x421c5ae6#32, 0x59ac2d90#32],
  [0x423f9deb#32, 0x5fffadee#32], [0x4246b7f8#32, 0x61393c78#32], [0x42767d62#32, 0x69c2f14a#32],
  [0x427c91be#32, 0x6adc1863#32], [0x4297edcf#32, 0x740db044#32], [0x42b4e0c2#32, 0x7e6f4d51#32]]

def ASIF_BLOOM1_I0 : W64 := 0x0060112009010040#64

def ASIF_BLOOM2_I0 : W64 := 0x100020280004c00a#64

def ASIF_HARD_I1 : List (List W) := [[0x3c024abc#32, 0x3b824aff#32], [0x3c337ff8#32, 0x3bb380a9#32],
  [0x41f6aa95#32, 0x53cb20a2#32], [0x423c8fd1#32, 0x5f6d9dd9#32], [0x424ac198#32, 0x61f916ed#32],
  [0x42b20eba#32, 0x7d6a2ad0#32]]

def ASIF_BLOOM1_I1 : W64 := 0x0008041200088000#64

def ASIF_BLOOM2_I1 : W64 := 0x0000000201002490#64

def ASIF_HARD_I0E : List (List W) := [[0x34200001#32, 0x3f7ffffe#32], [0x34600002#32,
  0x3f7ffffd#32], [0x34f00005#32, 0x3f7ffff9#32], [0x36c7003a#32, 0x3f7fff9d#32], [0x37eec14e#32,
  0x3f7ffe23#32], [0x37f4c15f#32, 0x3f7ffe17#32], [0x38166109#32, 0x3f7ffda7#32], [0x3860624e#32,
  0x3f7ffc7f#32], [0x39a3d5d4#32, 0x3f7feb87#32], [0x3add90d8#32, 0x3f7f915c#32], [0x3b5315ce#32,
  0x3f7f2d6c#32], [0x3d6a2997#32, 0x3f71f911#32], [0x3d8fa920#32, 0x3f6ef393#32], [0x3e4babd4#32,
  0x3f53e815#32], [0x3efbbbbe#32, 0x3f262d66#32], [0x3f42b85f#32, 0x3f0996d7#32], [0x3fa63469#32,
  0x3ecd2925#32], [0x3fec5c35#32, 0x3ea5c9ad#32], [0x41990e7f#32, 0x3dbc0cfc#32], [0x41bf4650#32,
  0x3da7fcc1#32], [0x421c5930#32, 0x3d831bbf#32], [0x4409dffa#32, 0x3c8b321c#32], [0x45b628b1#32,
  0x3bab39cb#32], [0x468a6cc5#32, 0x3b446af9#32], [0x46ef36c2#32, 0x3b156a30#32], [0x491f955b#32,
  0x3a015a59#32], [0x4d6e3a9c#32, 0x37d3bd6c#32], [0x4e5b32ff#32, 0x375cbd60#32], [0x4f2fa792#32,
  0x36f6964a#32], [0x52001b33#32, 0x35905f65#32], [0x5316a5a9#32, 0x3505225b#32]]

def ASIF_BLOOM1_I0E : W64 := 0x025781cb09441398#64

def ASIF_BLOOM2_I0E : W64 := 0x22dcb88967011891#64

def ASIF_HARD_I1E : List (List W) := [[0x333504f3#32, 0x32b504f3#32], [0x36530e01#32,
  0x35d30dd5#32], [0x36f21fde#32, 0x36721f6b#32], [0x37504eeb#32, 0x36d04e41#32], [0x3c14c7ab#32,
  0x3b936fc1#32], [0x3e15d0ec#32, 0x3d81c59b#32], [0x3f66cbd9#32, 0x3e4f128d#32], [0x41fa21fa#32,
  0x3d90589f#32], [0x445a32c5#32, 0x3c5d267d#32], [0x445f3ae1#32, 0x3c5aa557#32], [0x4864e907#32,
  0x3a5801a6#32], [0x488e23df#32, 0x3a41d511#32], [0x4a2570a7#32, 0x397e15da#32], [0x4a4e630a#32,
  0x39637cfd#32], [0x4c30f161#32, 0x3875b00f#32], [0x522b2629#32, 0x3579cfcb#32], [0x526c8b0e#32,
  0x35547e3b#32]]

def ASIF_BLOOM1_I1E : W64 := 0x010a300511049300#64

def ASIF_BLOOM2_I1E : W64 := 0x000075c848020002#64

def asif_ibessel_eval_df (hi : List W) (lo : List W) (deg : W) (u : DF) : DF :=
  let acc : DF := (DF.mk (at1 hi deg) (at1 lo deg))
  let acc := loop (fun k acc =>
      let i : W := (deg - 1#32) - BitVec.ofNat 32 k
      let acc := (asif_df_add (DF.mk (at1 hi i) (at1 lo i)) (asif_df_mul acc u))
      acc
    ) (stepsTo 0#32 (deg - 1#32)) acc
  acc

def as_if_i0f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      ((cond (BitVec.ult 0x7f800000#32 ax) (fadd x x) 0x7f800000#32))
    <|
  cond (BitVec.ult ax 0x39800000#32)
      (0x3f800000#32)
    <|
  cond (BitVec.ule 0x42b80000#32 ax)
      (0x7f800000#32)
    <|
  let next1 := fun _ =>
    let fx : W := ax
    cond (flt fx 0x41000000#32)
        (let v : DF := default
        let v :=
          cond (flt fx 0x40800000#32)
            (let t : DF := (asif_df_2prod fx fx)
            let u : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
            let v := (asif_ibessel_eval_df ASIF_I0_0_4_HI ASIF_I0_0_4_LO 12#32 u)
            v)
            (let v :=
              cond (flt fx 0x40c00000#32)
                (let v := (asif_ibessel_eval_df ASIF_I0_4_6_HI ASIF_I0_4_6_LO 14#32 (DF.mk (fsub fx 0x40a00000#32) 0x00000000#32))
                v)
                (let v := (asif_ibessel_eval_df ASIF_I0_6_8_HI ASIF_I0_6_8_LO 14#32 (DF.mk (fsub fx 0x40e00000#32) 0x00000000#32))
                v)
            v)
        (fadd v.hi v.lo))
      <|
    let e : W := ((ax >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
    let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
    let P : DF := default
    let P :=
      cond (fle 0x41800000#32 fx)
        (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x3f800000#32))
        let P := (asif_ibessel_eval_df ASIF_P0_0_16_HI ASIF_P0_0_16_LO 11#32 u)
        P)
        (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x40400000#32))
        let P := (asif_ibessel_eval_df ASIF_P0_16_8_HI ASIF_P0_16_8_LO 12#32 u)
        P)
    let base : DF := (asif_df_mul P (asif_df_mul isq s2opi))
    let ke : W := 0#32
    let (r2, ke) := (asif_exp_df_scaled (DF.mk fx 0x00000000#32))
    let ev : DF := r2
    (asif_mc_scale_df_pow2 (asif_df_mul base ev) ((ke - k) - 1#32))
  cond ((((ASIF_BLOOM1_I0 >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_I0 >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_I0 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_I0 _hi) 1#32)) none) 11
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_i1f_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ule 0x7f800000#32 ax)
      ((cond (BitVec.ult 0x7f800000#32 ax) (fadd x x) x))
    <|
  cond (BitVec.ult ax 0x1000000#32)
      (cond (BitVec.ult ax 0x800000#32)
          ((sign ||| ((ax + 1#32) >>> 1)))
        <|
      (sign ||| (((0x800000#32 ||| (ax &&& 0x7fffff#32)) + 1#32) >>> 1)))
    <|
  cond (BitVec.ult ax 0x39800000#32)
      ((fmul x 0x3f000000#32))
    <|
  cond (BitVec.ule 0x42b80000#32 ax)
      ((sign ||| 0x7f800000#32))
    <|
  let next1 := fun _ =>
    let fx : W := ax
    let mag : W := default
    let mag :=
      cond (flt fx 0x41000000#32)
        (let v : DF := default
        let v :=
          cond (flt fx 0x40800000#32)
            (let t : DF := (asif_df_2prod fx fx)
            let u : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
            let v := (asif_df_mul_f (asif_ibessel_eval_df ASIF_I1X_0_4_HI ASIF_I1X_0_4_LO 12#32 u) fx)
            v)
            (let v :=
              cond (flt fx 0x40c00000#32)
                (let v := (asif_ibessel_eval_df ASIF_I1_4_6_HI ASIF_I1_4_6_LO 14#32 (DF.mk (fsub fx 0x40a00000#32) 0x00000000#32))
                v)
                (let v := (asif_ibessel_eval_df ASIF_I1_6_8_HI ASIF_I1_6_8_LO 14#32 (DF.mk (fsub fx 0x40e00000#32) 0x00000000#32))
                v)
            v)
        let mag := (fadd v.hi v.lo)
        mag)
        (let e : W := ((ax >>> 23) - 127#32)
        let k : W := (e.sshiftRight 1)
        let em : W := (e - (2#32 * k))
        let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
        let isq : DF := (asif_bessel_inv_sqrt_norm xm)
        let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
        let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
        let P : DF := default
        let P :=
          cond (fle 0x41800000#32 fx)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x3f800000#32))
            let P := (asif_ibessel_eval_df ASIF_P1_0_16_HI ASIF_P1_0_16_LO 11#32 u)
            P)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x40400000#32))
            let P := (asif_ibessel_eval_df ASIF_P1_16_8_HI ASIF_P1_16_8_LO 12#32 u)
            P)
        let base : DF := (asif_df_mul P (asif_df_mul isq s2opi))
        let ke : W := 0#32
        let (r2, ke) := (asif_exp_df_scaled (DF.mk fx 0x00000000#32))
        let ev : DF := r2
        let mag := (asif_mc_scale_df_pow2 (asif_df_mul base ev) ((ke - k) - 1#32))
        mag)
    (sign ||| mag)
  cond ((((ASIF_BLOOM1_I1 >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_I1 >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_I1 _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_I1 _hi) 1#32))) none) 6
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_i0ef_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      ((cond (BitVec.ult 0x7f800000#32 ax) (fadd x x) 0x00000000#32))
    <|
  cond (BitVec.ult ax 0x32800000#32)
      (0x3f800000#32)
    <|
  cond ((BitVec.ule 0x56800000#32 ax) && ((ax &&& 0xffffff#32) == 0xd36d77#32))
      ((0x3f1eedec#32 - ((ax - 0x3ed36d77#32) >>> 1)))
    <|
  let next1 := fun _ =>
    let fx : W := ax
    cond (flt fx 0x41000000#32)
        (let v : DF := default
        let v :=
          cond (flt fx 0x40800000#32)
            (let t : DF := (asif_df_2prod fx fx)
            let u : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
            let v := (asif_ibessel_eval_df ASIF_I0_0_4_HI ASIF_I0_0_4_LO 12#32 u)
            v)
            (let v :=
              cond (flt fx 0x40c00000#32)
                (let v := (asif_ibessel_eval_df ASIF_I0_4_6_HI ASIF_I0_4_6_LO 14#32 (DF.mk (fsub fx 0x40a00000#32) 0x00000000#32))
                v)
                (let v := (asif_ibessel_eval_df ASIF_I0_6_8_HI ASIF_I0_6_8_LO 14#32 (DF.mk (fsub fx 0x40e00000#32) 0x00000000#32))
                v)
            v)
        let ke : W := 0#32
        let (r2, ke) := (asif_exp_df_scaled (DF.mk (fneg fx) 0x00000000#32))
        let ev : DF := r2
        (asif_mc_scale_df_pow2 (asif_df_mul v ev) ke))
      <|
    let e : W := ((ax >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
    let P : DF := default
    let P :=
      cond (flt fx 0x4c800000#32)
        (let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
        let P :=
          cond (fle 0x41800000#32 fx)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x3f800000#32))
            let P := (asif_ibessel_eval_df ASIF_P0_0_16_HI ASIF_P0_0_16_LO 11#32 u)
            P)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x40400000#32))
            let P := (asif_ibessel_eval_df ASIF_P0_16_8_HI ASIF_P0_16_8_LO 12#32 u)
            P)
        P)
        (let P :=
          cond (BitVec.ult ax 0x57800000#32)
            (let P := (asif_df_fast2sum 0x3f800000#32 (fdiv 0x3e000000#32 fx))
            P)
            (let P := (DF.mk 0x3f800000#32 0x00000000#32)
            P)
        P)
    (asif_mc_scale_df_pow2 (asif_df_mul P (asif_df_mul isq s2opi)) ((-k) - 1#32))
  cond ((((ASIF_BLOOM1_I0E >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_I0E >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_I0E _hi) 0#32)) (some (at1 (at2 ASIF_HARD_I0E _hi) 1#32)) none) 31
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_i1ef_cr (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ule 0x7f800000#32 ax)
      ((cond (BitVec.ult 0x7f800000#32 ax) (fadd x x) sign))
    <|
  cond (BitVec.ult ax 0x1000000#32)
      (cond (BitVec.ult ax 0x800000#32)
          ((sign ||| (ax >>> 1)))
        <|
      (sign ||| ((0x800000#32 ||| (ax &&& 0x7fffff#32)) >>> 1)))
    <|
  cond ((BitVec.ule 0x58800000#32 ax) && ((ax &&& 0xffffff#32) == 0xd36d77#32))
      ((sign ||| (0x3f1eedec#32 - ((ax - 0x3ed36d77#32) >>> 1))))
    <|
  let next1 := fun _ =>
    let fx : W := ax
    let mag : W := default
    let mag :=
      cond (flt fx 0x41000000#32)
        (let v : DF := default
        let v :=
          cond (flt fx 0x40800000#32)
            (let t : DF := (asif_df_2prod fx fx)
            let u : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
            let v := (asif_df_mul_f (asif_ibessel_eval_df ASIF_I1X_0_4_HI ASIF_I1X_0_4_LO 12#32 u) fx)
            v)
            (let v :=
              cond (flt fx 0x40c00000#32)
                (let v := (asif_ibessel_eval_df ASIF_I1_4_6_HI ASIF_I1_4_6_LO 14#32 (DF.mk (fsub fx 0x40a00000#32) 0x00000000#32))
                v)
                (let v := (asif_ibessel_eval_df ASIF_I1_6_8_HI ASIF_I1_6_8_LO 14#32 (DF.mk (fsub fx 0x40e00000#32) 0x00000000#32))
                v)
            v)
        let ke : W := 0#32
        let (r2, ke) := (asif_exp_df_scaled (DF.mk (fneg fx) 0x00000000#32))
        let ev : DF := r2
        let mag := (asif_mc_scale_df_pow2 (asif_df_mul v ev) ke)
        mag)
        (let e : W := ((ax >>> 23) - 127#32)
        let k : W := (e.sshiftRight 1)
        let em : W := (e - (2#32 * k))
        let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
        let isq : DF := (asif_bessel_inv_sqrt_norm xm)
        let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
        let P : DF := default
        let P :=
          cond (flt fx 0x4c800000#32)
            (let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
            let P :=
              cond (fle 0x41800000#32 fx)
                (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x3f800000#32))
                let P := (asif_ibessel_eval_df ASIF_P1_0_16_HI ASIF_P1_0_16_LO 11#32 u)
                P)
                (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x40400000#32))
                let P := (asif_ibessel_eval_df ASIF_P1_16_8_HI ASIF_P1_16_8_LO 12#32 u)
                P)
            P)
            (let P :=
              cond (BitVec.ult ax 0x57800000#32)
                (let P := (asif_df_fast2sum 0x3f800000#32 (fdiv (fneg 0x3ec00000#32) fx))
                P)
                (let P := (DF.mk 0x3f800000#32 0x00000000#32)
                P)
            P)
        let mag := (asif_mc_scale_df_pow2 (asif_df_mul P (asif_df_mul isq s2opi)) ((-k) - 1#32))
        mag)
    (sign ||| mag)
  cond ((((ASIF_BLOOM1_I1E >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_I1E >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_I1E _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_I1E _hi) 1#32))) none) 17
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_K0_R0_HI : List W := [0xbe9b742f#32, 0x3eae55aa#32, 0x3d92ffd3#32, 0x3ba596ee#32,
  0x393faf7e#32, 0x36880bf2#32, 0x3382da9d#32, 0x30360d50#32, 0x2cbfd438#32, 0x291e7495#32,
  0x2552c763#32, 0x2166a6fc#32, 0x1d5349f3#32]

def ASIF_K0_R0_LO : List W := [0x3257c329#32, 0x31d10650#32, 0x31006790#32, 0x2e0ba5af#32,
  0x2c9e653c#32, 0x2a31b17e#32, 0xa76a379f#32, 0x22a74a77#32, 0x1fc19c0e#32, 0x9bab7d52#32,
  0x96da3033#32, 0x94cada03#32, 0x8f7d8697#32]

def ASIF_K1_R1_HI : List W := [0xbd6b56d5#32, 0xbdde8b8f#32, 0xbc592a00#32, 0xba304903#32,
  0xb7a04de7#32, 0xb4bbae52#32, 0xb199b729#32, 0xae3a473d#32, 0xaaade549#32, 0xa700f3cb#32,
  0xa31ba1a6#32, 0x9f1bdd38#32, 0x9b039fd9#32]

def ASIF_K1_R1_LO : List W := [0x2f6f8448#32, 0x3147d6b2#32, 0xaffe2dbf#32, 0x2d971241#32,
  0x29cdf435#32, 0x283ef9a4#32, 0xa43a1b6c#32, 0x218f241a#32, 0x1d6be1a3#32, 0x9a041943#32,
  0x96b38581#32, 0x128787f1#32, 0x0e3e837f#32]

def ASIF_Q0_0_8_HI : List W := [0x3f7e10ee#32, 0xbbef9040#32, 0x3970ac0d#32, 0xb754da42#32,
  0x3583fd7e#32, 0xb3cf1b3d#32, 0x32420439#32, 0xb0d12a04#32, 0x2f7bcfce#32, 0xae278754#32,
  0x2d0a6168#32, 0xabdaf39f#32]

def ASIF_Q0_0_8_LO : List W := [0xb2e0e06e#32, 0x2f472447#32, 0x2c94322b#32, 0xa9d1c543#32,
  0xa8bd8dbe#32, 0x272c5a48#32, 0x2398f4ca#32, 0x238d9c6f#32, 0x22edcb16#32, 0xa128b10d#32,
  0xa05e4df8#32, 0x9f4955ad#32]

def ASIF_Q0_8_4_HI : List W := [0x3f7a890f#32, 0xbbd5a2af#32, 0x39339593#32, 0xb6f9df91#32,
  0x34e7b98a#32, 0xb3024649#32, 0x3128a27a#32, 0xaf7361a5#32, 0x2dbf89d3#32, 0xac221612#32,
  0x2a98895c#32, 0xa91120a3#32]

def ASIF_Q0_8_4_LO : List W := [0xb2de48bb#32, 0x2e8febc9#32, 0xac76c65c#32, 0xa987e585#32,
  0xa807b675#32, 0xa6afa42b#32, 0xa4d80383#32, 0x22005c99#32, 0x215ebd88#32, 0x9fbdf9b1#32,
  0x1d9dc70b#32, 0x9cc89c6c#32]

def ASIF_Q0_4_2_HI : List W := [0x3f75e0fc#32, 0xbc395665#32, 0x39fede17#32, 0xb8098607#32,
  0x363e39cd#32, 0xb49abbe0#32, 0x330d66c3#32, 0xb18d2fb0#32, 0x3016f11a#32, 0xaeab300a#32,
  0x2d5c56a5#32, 0xac09593e#32]

def ASIF_Q0_4_2_LO : List W := [0xb197fa69#32, 0x2ecb952d#32, 0x2c65d066#32, 0x2b8a8f0e#32,
  0xa8f9e49a#32, 0x266f52b5#32, 0x258b8357#32, 0xa53ced64#32, 0x23d47ce0#32, 0x21cbc43a#32,
  0xa0ba0c23#32, 0x9fbf9173#32]

def ASIF_Q1_0_8_HI : List W := [0x3f82f1c1#32, 0x3cb90d66#32, 0xb9ce696e#32, 0x37993d90#32,
  0xb5ae6d50#32, 0x340203d4#32, 0xb26b6ab1#32, 0x30f7aad9#32, 0xaf926572#32, 0x2e4004bd#32,
  0xad1c68c6#32, 0x2bf529a7#32]

def ASIF_Q1_0_8_LO : List W := [0x337418ba#32, 0x2fbeaa00#32, 0xad152214#32, 0x2a767d69#32,
  0xa8b319a9#32, 0x26972c54#32, 0x23f6df03#32, 0xa435b789#32, 0x21cc84f7#32, 0xa1f61508#32,
  0xa09867e2#32, 0x9f6c4e68#32]

def ASIF_Q1_8_4_HI : List W := [0x3f888ac8#32, 0x3cadab63#32, 0xb9a17cc8#32, 0x373c0cf6#32,
  0xb51fa8fa#32, 0x332a330b#32, 0xb15488d2#32, 0x2f956df7#32, 0xade69875#32, 0x2c401d4e#32,
  0xaab25c94#32, 0x2927ef38#32]

def ASIF_Q1_8_4_LO : List W := [0x3369b8b4#32, 0xaf4dc84e#32, 0xac146c03#32, 0xaad749e9#32,
  0xa81b9b1c#32, 0x2567dc16#32, 0xa38dbed0#32, 0xa341687a#32, 0x216a6ab4#32, 0x9fea2052#32,
  0x9d99e785#32, 0x1c9b5ac9#32]

def ASIF_Q1_4_2_HI : List W := [0x3f905c93#32, 0x3d20960a#32, 0xba728b05#32, 0x3859eec4#32,
  0xb689721e#32, 0x34d352a9#32, 0xb339cf29#32, 0x31b45d53#32, 0xb03cb67c#32, 0x2ed25d93#32,
  0xad854134#32, 0x2c2434af#32]

def ASIF_Q1_4_2_LO : List W := [0x32c6c6b1#32, 0x30eaaa1f#32, 0xac84d1d1#32, 0x2bdcb4af#32,
  0xa90ffdf6#32, 0xa86475b5#32, 0xa6d1ed4d#32, 0x2517f633#32, 0x23ea3e50#32, 0x21d60020#32,
  0x20a4a2e2#32, 0x9fca13d9#32]

def ASIF_HARD_K0 : List (List W) := [[0x00e5807e#32, 0x42adbcb9#32], [0x01800f87#32, 0x42ac21a5#32],
  [0x01cc2495#32, 0x42ab32e3#32], [0x021d0223#32, 0x42aa5669#32], [0x03eda93a#32, 0x42a5597d#32],
  [0x04115f49#32, 0x42a4f245#32], [0x0ab376ac#32, 0x429280d1#32], [0x140d314b#32, 0x4271495d#32],
  [0x1642ced9#32, 0x4264e89d#32], [0x172c0720#32, 0x425fdc65#32], [0x1b2b90d9#32, 0x4249b0e3#32],
  [0x1cb229ac#32, 0x424138e7#32], [0x1d3dc472#32, 0x423e3281#32], [0x1f3640ef#32, 0x423344bd#32],
  [0x20a6845a#32, 0x422b4fdd#32], [0x20dac391#32, 0x422a386b#32], [0x26e283a9#32, 0x4208cf5f#32],
  [0x2b33cf12#32, 0x41e18f91#32], [0x2b689ad2#32, 0x41df8051#32], [0x2d302c63#32, 0x41cb8b23#32],
  [0x2da97e19#32, 0x41c64ebf#32], [0x2ec37b64#32, 0x41ba1373#32], [0x2ec678c7#32, 0x41b9f45d#32],
  [0x2f29d115#32, 0x41b5a823#32], [0x327a9ab3#32, 0x419145c1#32], [0x32be4113#32, 0x418dee71#32],
  [0x351ad494#32, 0x4167b523#32], [0x376cf69e#32, 0x41348975#32], [0x3827cc43#32, 0x4123e0e9#32],
  [0x38bd651b#32, 0x4116d9db#32], [0x3a53589b#32, 0x40e7a695#32], [0x3ad68d80#32, 0x40d0fcff#32],
  [0x3b44460a#32, 0x40bda849#32], [0x3beb3d84#32, 0x40a1aefb#32], [0x3beb9b5c#32, 0x40a1a23a#32],
  [0x3f42505a#32, 0x3f1a21a1#32], [0x3fc339ea#32, 0x3e53e7cd#32], [0x3fd27ca2#32, 0x3e35da1f#32],
  [0x401d95c0#32, 0x3d8588d1#32], [0x40be591f#32, 0x3aac683e#32], [0x40dee834#32, 0x39e6ffff#32],
  [0x40fe6557#32, 0x3921f9a1#32], [0x4221b60c#32, 0x2120a581#32], [0x423970b5#32, 0x1ccbce81#32],
  [0x423c864e#32, 0x1c3afbe4#32], [0x4255a11f#32, 0x17a92ddc#32], [0x4282cd24#32, 0x0ef7ff40#32],
  [0x428b1737#32, 0x0bf3f64b#32], [0x42b5c998#32, 0x00007aaf#32]]

def ASIF_BLOOM1_K0 : W64 := 0xf7802a9caf397de1#64

def ASIF_BLOOM2_K0 : W64 := 0x975823bb1fef3933#64

def ASIF_HARD_K1 : List (List W) := [[0x3261368b#32, 0x4c917f6f#32], [0x32625473#32, 0x4c90c7a3#32],
  [0x326c7ec7#32, 0x4c8a8e85#32], [0x32702a3b#32, 0x4c887087#32], [0x3270ff0f#32, 0x4c87f809#32],
  [0x327c3237#32, 0x4c81ee3d#32], [0x327e01ff#32, 0x4c810101#32], [0x327fffff#32, 0x4c800001#32],
  [0x32ab8be1#32, 0x4c3f03ef#32], [0x32d0ac19#32, 0x4c1d07eb#32], [0x32d0dd0d#32, 0x4c1ce31d#32],
  [0x32d25d25#32, 0x4c1bc4a9#32], [0x32dc23dd#32, 0x4c14d9c5#32], [0x32de86a9#32, 0x4c134133#32],
  [0x32e05475#32, 0x4c121211#32], [0x332aaaac#32, 0x4bbfffff#32], [0x33b1f990#32, 0x4b381dab#32],
  [0x3567c209#32, 0x498d638f#32], [0x399177ac#32, 0x45614289#32], [0x3a7b145f#32, 0x4482820b#32],
  [0x3c806378#32, 0x427f135f#32], [0x3fea4b21#32, 0x3e3379c1#32], [0x3ffd1a5c#32, 0x3e138dcf#32],
  [0x40016a8c#32, 0x3e0b1f95#32], [0x4157db85#32, 0x35022484#32], [0x41d55f6b#32, 0x2b34c731#32],
  [0x4254ef05#32, 0x17cb87c0#32], [0x42796d09#32, 0x1127eeba#32], [0x42868e0b#32, 0x0d96d78b#32],
  [0x429c0e38#32, 0x05c4a370#32]]

def ASIF_BLOOM1_K1 : W64 := 0x360800b01df67404#64

def ASIF_BLOOM2_K1 : W64 := 0xb4e330a0348188a9#64

def ASIF_HARD_K0E : List (List W) := [[0x00e5807e#32, 0x42adbcb9#32], [0x01800f87#32,
  0x42ac21a5#32], [0x01cc2495#32, 0x42ab32e3#32], [0x021d0223#32, 0x42aa5669#32], [0x03eda93a#32,
  0x42a5597d#32], [0x04115f49#32, 0x42a4f245#32], [0x0ab376ac#32, 0x429280d1#32], [0x140d314b#32,
  0x4271495d#32], [0x1642ced9#32, 0x4264e89d#32], [0x172c0720#32, 0x425fdc65#32], [0x1b2b90d9#32,
  0x4249b0e3#32], [0x1cb229ac#32, 0x424138e7#32], [0x1d3dc472#32, 0x423e3281#32], [0x1f3640ef#32,
  0x423344bd#32], [0x20a6845a#32, 0x422b4fdd#32], [0x20dac391#32, 0x422a386b#32], [0x26e283a9#32,
  0x4208cf5f#32], [0x276ee6d6#32, 0x4205d312#32], [0x2984c321#32, 0x41f49f7f#32], [0x29a5fcde#32,
  0x41f2d611#32], [0x29a77465#32, 0x41f2c40b#32], [0x2a49d007#32, 0x41ebba45#32], [0x2db0ab36#32,
  0x41c5f9d3#32], [0x2deefcdc#32, 0x41c38f0d#32], [0x31e0ed6b#32, 0x4197aeb5#32], [0x34a875e3#32,
  0x417172b3#32], [0x3566fd70#32, 0x41614e9b#32], [0x3a1331ab#32, 0x40f35cf9#32], [0x3a723949#32,
  0x40e37f46#32], [0x3c07e2c3#32, 0x409e5f7e#32], [0x3c52876e#32, 0x4090e8be#32], [0x3db669f5#32,
  0x4031cb21#32], [0x3dc39872#32, 0x402e176b#32], [0x3ee5ff95#32, 0x3fcb7999#32], [0x3ef48ada#32,
  0x3fc6a4e1#32], [0x3ffad772#32, 0x3f59730d#32], [0x428a113c#32, 0x3e1a2ff5#32], [0x44b7df8e#32,
  0x3d05d679#32], [0x44dbd785#32, 0x3cf4cddf#32], [0x489d7f81#32, 0x3b109f77#32], [0x48c9672f#32,
  0x3affc875#32], [0x4a65134e#32, 0x3a299715#32], [0x4aea74cd#32, 0x39ed118d#32], [0x4b0a4c91#32,
  0x39da4357#32], [0x4bdef56a#32, 0x39731ab7#32], [0x4bfe6d12#32, 0x39639324#32], [0x4c76e418#32,
  0x39235b59#32], [0x4d1c538d#32, 0x38cd4af7#32], [0x4f2043f0#32, 0x37cac119#32], [0x513a287b#32,
  0x36bc2044#32], [0x52062bd6#32, 0x365d985a#32], [0x536b7899#32, 0x35a7456b#32], [0x544d186c#32,
  0x35333b03#32], [0x545e6971#32, 0x352c1ca5#32], [0x55965bd7#32, 0x34940443#32], [0x5698825d#32,
  0x3412f829#32], [0x571bffa4#32, 0x33cd8225#32]]

def ASIF_BLOOM1_K0E : W64 := 0xc5d19decb8ed7db0#64

def ASIF_BLOOM2_K0E : W64 := 0x87fcd7f64d973075#64

def ASIF_HARD_K1E : List (List W) := [[0x27c100c1#32, 0x5729c7a1#32], [0x288c1284#32,
  0x5669efb1#32], [0x2bed7352#32, 0x5309ffd3#32], [0x2f865681#32, 0x4f73ec17#32], [0x30842108#32,
  0x4e780001#32], [0x31be0548#32, 0x4d2c71c7#32], [0x32320554#32, 0x4cb81181#32], [0x324fe394#32,
  0x4c9d9f63#32], [0x3255d48d#32, 0x4c993e37#32], [0x325db0d4#32, 0x4c93cf3d#32], [0x329edd2e#32,
  0x4c4e43b7#32], [0x32ac0156#32, 0x4c3e8180#32], [0x32ad3da6#32, 0x4c3d25aa#32], [0x34699784#32,
  0x4a8c4766#32], [0x3655f169#32, 0x489929ab#32], [0x36590caa#32, 0x4896f87f#32], [0x3b43bc23#32,
  0x43a7e7f1#32], [0x3bac2c73#32, 0x433f4e81#32], [0x3c2af615#32, 0x42c1a002#32], [0x3cbb9334#32,
  0x42328879#32], [0x3db6483f#32, 0x4142223d#32], [0x3de52f24#32, 0x411d1759#32], [0x3e579f38#32,
  0x40b27aea#32], [0x42f8d6c0#32, 0x3de6ceab#32], [0x45d3991c#32, 0x3c798f15#32], [0x45fdf70e#32,
  0x3c63caaf#32], [0x46a68afb#32, 0x3c0ca4b9#32], [0x487dd8db#32, 0x3b211a71#32], [0x503c5e95#32,
  0x373b04bf#32], [0x55943a9a#32, 0x34951385#32], [0x5698825d#32, 0x3412f829#32], [0x5765134f#32,
  0x33a99715#32], [0x581bffa4#32, 0x334d8226#32]]

def ASIF_BLOOM1_K1E : W64 := 0x9086988820ec464b#64

def ASIF_BLOOM2_K1E : W64 := 0x49cc38061244c949#64

def as_if_k0f_cr (x : W) : W :=
  let ux : W := x
  cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32))
      ((fadd x x))
    <|
  cond ((ux &&& 0x80000000#32) != 0#32)
      ((cond ((ux &&& 0x7fffffff#32) == 0#32) 0x7f800000#32 0x7fc00000#32))
    <|
  cond (ux == 0#32)
      (0x7f800000#32)
    <|
  cond (BitVec.ule 0x42cc0000#32 ux)
      (0x00000000#32)
    <|
  let next1 := fun _ =>
    cond (flt x 0x40000000#32)
        (let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
        let lnx2 : DF := (asif_df_add (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32)) (DF.mk (fneg ln2.hi) (fneg ln2.lo)))
        let v : DF := default
        let v :=
          cond (BitVec.ult ux 0x32800000#32)
            (let neg_g : DF := (DF.mk 0xbf13c468#32 0x31e4127a#32)
            let v := (asif_df_add neg_g (DF.mk (fneg lnx2.hi) (fneg lnx2.lo)))
            v)
            (let t : DF := (asif_df_2prod x x)
            let u_i : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
            let u_r : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x40000000#32)) 0x3f000000#32)
            let i0 : DF := (asif_ibessel_eval_df ASIF_I0_0_4_HI ASIF_I0_0_4_LO 12#32 u_i)
            let r0 : DF := (asif_ibessel_eval_df ASIF_K0_R0_HI ASIF_K0_R0_LO 12#32 u_r)
            let prod : DF := (asif_df_mul lnx2 i0)
            let v := (asif_df_add r0 (DF.mk (fneg prod.hi) (fneg prod.lo)))
            v)
        (fadd v.hi v.lo))
      <|
    let e : W := ((ux >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ux &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let spio2 : DF := (DF.mk 0x3fa06c99#32 0xaf1d8fa7#32)
    let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
    let Q : DF := default
    let Q :=
      cond (fle 0x41000000#32 x)
        (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x3f800000#32))
        let Q := (asif_ibessel_eval_df ASIF_Q0_0_8_HI ASIF_Q0_0_8_LO 11#32 u)
        Q)
        (let Q :=
          cond (fle 0x40800000#32 x)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x40400000#32))
            let Q := (asif_ibessel_eval_df ASIF_Q0_8_4_HI ASIF_Q0_8_4_LO 11#32 u)
            Q)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41000000#32) (fneg 0x40400000#32))
            let Q := (asif_ibessel_eval_df ASIF_Q0_4_2_HI ASIF_Q0_4_2_LO 11#32 u)
            Q)
        Q)
    let base : DF := (asif_df_mul Q (asif_df_mul isq spio2))
    let ke : W := 0#32
    let (r2, ke) := (asif_exp_df_scaled (DF.mk (fneg x) 0x00000000#32))
    let ev : DF := r2
    (asif_mc_scale_df_pow2 (asif_df_mul base ev) (ke - k))
  cond ((((ASIF_BLOOM1_K0 >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_K0 >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_K0 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_K0 _hi) 1#32)) none) 49
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_k1f_cr (x : W) : W :=
  let ux : W := x
  cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32))
      ((fadd x x))
    <|
  cond ((ux &&& 0x80000000#32) != 0#32)
      ((cond ((ux &&& 0x7fffffff#32) == 0#32) 0x7f800000#32 0x7fc00000#32))
    <|
  cond (BitVec.ule ux 0x200000#32)
      (0x7f800000#32)
    <|
  cond (BitVec.ule 0x42cc0000#32 ux)
      (0x00000000#32)
    <|
  let next1 := fun _ =>
    cond (flt x 0x40000000#32)
        (cond (BitVec.ult ux 0x32000000#32)
            (let k_shift : W := default
            let sx : W := default
            let (sx, k_shift) :=
              cond (BitVec.ult ux 0x800000#32)
                (let lz : W := ((clz ux) - 8#32)
                let sx := ((127#32 <<< 23) ||| ((ux <<< lz.toNat) &&& 0x7fffff#32))
                let k_shift := ((-126#32) - lz)
                (sx, k_shift))
                (let sx := ((127#32 <<< 23) ||| (ux &&& 0x7fffff#32))
                let k_shift := ((ux >>> 23) - 127#32)
                (sx, k_shift))
            let invs : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk sx 0x00000000#32))
            (asif_mc_scale_df_pow2 invs (-k_shift)))
          <|
        let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
        let lnx2 : DF := (asif_df_add (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32)) (DF.mk (fneg ln2.hi) (fneg ln2.lo)))
        let t : DF := (asif_df_2prod x x)
        let u_i : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
        let u_r : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x40000000#32)) 0x3f000000#32)
        let i1 : DF := (asif_df_mul_f (asif_ibessel_eval_df ASIF_I1X_0_4_HI ASIF_I1X_0_4_LO 12#32 u_i) x)
        let r1 : DF := (asif_df_mul_f (asif_ibessel_eval_df ASIF_K1_R1_HI ASIF_K1_R1_LO 12#32 u_r) x)
        let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
        let v : DF := (asif_df_add (asif_df_add invx (asif_df_mul lnx2 i1)) r1)
        (fadd v.hi v.lo))
      <|
    let e : W := ((ux >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ux &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let spio2 : DF := (DF.mk 0x3fa06c99#32 0xaf1d8fa7#32)
    let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
    let Q : DF := default
    let Q :=
      cond (fle 0x41000000#32 x)
        (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x3f800000#32))
        let Q := (asif_ibessel_eval_df ASIF_Q1_0_8_HI ASIF_Q1_0_8_LO 11#32 u)
        Q)
        (let Q :=
          cond (fle 0x40800000#32 x)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x40400000#32))
            let Q := (asif_ibessel_eval_df ASIF_Q1_8_4_HI ASIF_Q1_8_4_LO 11#32 u)
            Q)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41000000#32) (fneg 0x40400000#32))
            let Q := (asif_ibessel_eval_df ASIF_Q1_4_2_HI ASIF_Q1_4_2_LO 11#32 u)
            Q)
        Q)
    let base : DF := (asif_df_mul Q (asif_df_mul isq spio2))
    let ke : W := 0#32
    let (r2, ke) := (asif_exp_df_scaled (DF.mk (fneg x) 0x00000000#32))
    let ev : DF := r2
    (asif_mc_scale_df_pow2 (asif_df_mul base ev) (ke - k))
  cond ((((ASIF_BLOOM1_K1 >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_K1 >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_K1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_K1 _hi) 1#32)) none) 30
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_k0ef_cr (x : W) : W :=
  let ux : W := x
  cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32))
      ((fadd x x))
    <|
  cond ((ux &&& 0x80000000#32) != 0#32)
      ((cond ((ux &&& 0x7fffffff#32) == 0#32) 0x7f800000#32 0x7fc00000#32))
    <|
  cond (ux == 0#32)
      (0x7f800000#32)
    <|
  cond (ux == 0x7f800000#32)
      (0x00000000#32)
    <|
  let next1 := fun _ =>
    cond (flt x 0x40000000#32)
        (let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
        let lnx2 : DF := (asif_df_add (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32)) (DF.mk (fneg ln2.hi) (fneg ln2.lo)))
        let v : DF := default
        let v :=
          cond (BitVec.ult ux 0x32800000#32)
            (let neg_g : DF := (DF.mk 0xbf13c468#32 0x31e4127a#32)
            let v := (asif_df_add neg_g (DF.mk (fneg lnx2.hi) (fneg lnx2.lo)))
            v)
            (let t : DF := (asif_df_2prod x x)
            let u_i : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
            let u_r : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x40000000#32)) 0x3f000000#32)
            let i0 : DF := (asif_ibessel_eval_df ASIF_I0_0_4_HI ASIF_I0_0_4_LO 12#32 u_i)
            let r0 : DF := (asif_ibessel_eval_df ASIF_K0_R0_HI ASIF_K0_R0_LO 12#32 u_r)
            let prod : DF := (asif_df_mul lnx2 i0)
            let v := (asif_df_add r0 (DF.mk (fneg prod.hi) (fneg prod.lo)))
            v)
        cond (BitVec.ult ux 0x28000000#32)
            ((fadd v.hi v.lo))
          <|
        cond (BitVec.ult ux 0x32800000#32)
            (let r : DF := (asif_df_add v (asif_df_mul_f v x))
            (fadd r.hi r.lo))
          <|
        let ke : W := 0#32
        let (r2, ke) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
        let ev : DF := r2
        (asif_mc_scale_df_pow2 (asif_df_mul v ev) ke))
      <|
    let e : W := ((ux >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ux &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let spio2 : DF := (DF.mk 0x3fa06c99#32 0xaf1d8fa7#32)
    let Q : DF := default
    let next3 := fun Q =>
      (asif_mc_scale_df_pow2 (asif_df_mul Q (asif_df_mul isq spio2)) (-k))
    cond (flt x 0x4c800000#32)
        (let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
        let Q :=
          cond (fle 0x41000000#32 x)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x3f800000#32))
            let Q := (asif_ibessel_eval_df ASIF_Q0_0_8_HI ASIF_Q0_0_8_LO 11#32 u)
            Q)
            (let Q :=
              cond (fle 0x40800000#32 x)
                (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x40400000#32))
                let Q := (asif_ibessel_eval_df ASIF_Q0_8_4_HI ASIF_Q0_8_4_LO 11#32 u)
                Q)
                (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41000000#32) (fneg 0x40400000#32))
                let Q := (asif_ibessel_eval_df ASIF_Q0_4_2_HI ASIF_Q0_4_2_LO 11#32 u)
                Q)
            Q)
        next3 Q)
      <|
    let next4 := fun Q =>
      next3 Q
    cond (BitVec.ult ux 0x57800000#32)
        (let Q := (asif_df_fast2sum 0x3f800000#32 (fdiv (fneg 0x3e000000#32) x))
        next4 Q)
      <|
    cond ((ux &&& 0xffffff#32) == 0x98825d#32)
        ((0x3392f829#32 - ((ux - 0x5798825d#32) >>> 1)))
      <|
    cond ((ux &&& 0xffffff#32) == 0x1bffa4#32)
        ((0x334d8225#32 - ((ux - 0x581bffa4#32) >>> 1)))
      <|
    let Q := (DF.mk 0x3f800000#32 0x00000000#32)
    next4 Q
  cond ((((ASIF_BLOOM1_K0E >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_K0E >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found5 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_K0E _hi) 0#32)) (some (at1 (at2 ASIF_HARD_K0E _hi) 1#32)) none) 57
      match found5 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_k1ef_cr (x : W) : W :=
  let ux : W := x
  cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32))
      ((fadd x x))
    <|
  cond ((ux &&& 0x80000000#32) != 0#32)
      ((cond ((ux &&& 0x7fffffff#32) == 0#32) 0x7f800000#32 0x7fc00000#32))
    <|
  cond (BitVec.ule ux 0x200000#32)
      (0x7f800000#32)
    <|
  cond (ux == 0x7f800000#32)
      (0x00000000#32)
    <|
  let next1 := fun _ =>
    cond (flt x 0x40000000#32)
        (cond (BitVec.ult ux 0x32000000#32)
            (let k_shift : W := default
            let sx : W := default
            let (sx, k_shift) :=
              cond (BitVec.ult ux 0x800000#32)
                (let lz : W := ((clz ux) - 8#32)
                let sx := ((127#32 <<< 23) ||| ((ux <<< lz.toNat) &&& 0x7fffff#32))
                let k_shift := ((-126#32) - lz)
                (sx, k_shift))
                (let sx := ((127#32 <<< 23) ||| (ux &&& 0x7fffff#32))
                let k_shift := ((ux >>> 23) - 127#32)
                (sx, k_shift))
            let invs : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk sx 0x00000000#32))
            let invs :=
              cond (BitVec.ule 0x26800000#32 ux)
                (let s2 : W := ((k_shift + 127#32) <<< 23)
                let invs := (asif_df_add_f invs s2)
                invs)
                (invs)
            (asif_mc_scale_df_pow2 invs (-k_shift)))
          <|
        let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
        let lnx2 : DF := (asif_df_add (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32)) (DF.mk (fneg ln2.hi) (fneg ln2.lo)))
        let t : DF := (asif_df_2prod x x)
        let u_i : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
        let u_r : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x40000000#32)) 0x3f000000#32)
        let i1 : DF := (asif_df_mul_f (asif_ibessel_eval_df ASIF_I1X_0_4_HI ASIF_I1X_0_4_LO 12#32 u_i) x)
        let r1 : DF := (asif_df_mul_f (asif_ibessel_eval_df ASIF_K1_R1_HI ASIF_K1_R1_LO 12#32 u_r) x)
        let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
        let v : DF := (asif_df_add (asif_df_add invx (asif_df_mul lnx2 i1)) r1)
        cond (BitVec.ult ux 0x32800000#32)
            (let r : DF := (asif_df_add v (asif_df_mul_f v x))
            (fadd r.hi r.lo))
          <|
        let ke : W := 0#32
        let (r2, ke) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
        let ev : DF := r2
        (asif_mc_scale_df_pow2 (asif_df_mul v ev) ke))
      <|
    let e : W := ((ux >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ux &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let spio2 : DF := (DF.mk 0x3fa06c99#32 0xaf1d8fa7#32)
    let Q : DF := default
    let next3 := fun Q =>
      (asif_mc_scale_df_pow2 (asif_df_mul Q (asif_df_mul isq spio2)) (-k))
    cond (flt x 0x4c800000#32)
        (let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
        let Q :=
          cond (fle 0x41000000#32 x)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x3f800000#32))
            let Q := (asif_ibessel_eval_df ASIF_Q1_0_8_HI ASIF_Q1_0_8_LO 11#32 u)
            Q)
            (let Q :=
              cond (fle 0x40800000#32 x)
                (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x40400000#32))
                let Q := (asif_ibessel_eval_df ASIF_Q1_8_4_HI ASIF_Q1_8_4_LO 11#32 u)
                Q)
                (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41000000#32) (fneg 0x40400000#32))
                let Q := (asif_ibessel_eval_df ASIF_Q1_4_2_HI ASIF_Q1_4_2_LO 11#32 u)
                Q)
            Q)
        next3 Q)
      <|
    let next4 := fun Q =>
      next3 Q
    cond (BitVec.ult ux 0x57800000#32)
        (let Q := (asif_df_fast2sum 0x3f800000#32 (fdiv 0x3ec00000#32 x))
        next4 Q)
      <|
    cond ((ux &&& 0xffffff#32) == 0x98825d#32)
        ((0x3392f829#32 - ((ux - 0x5798825d#32) >>> 1)))
      <|
    cond ((ux &&& 0xffffff#32) == 0x1bffa4#32)
        ((0x334d8225#32 - ((ux - 0x581bffa4#32) >>> 1)))
      <|
    let Q := (DF.mk 0x3f800000#32 0x00000000#32)
    next4 Q
  cond ((((ASIF_BLOOM1_K1E >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_K1E >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found5 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_K1E _hi) 0#32)) (some (at1 (at2 ASIF_HARD_K1E _hi) 1#32)) none) 33
      match found5 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_DIG_1_2_HI : List W := [0x3f737866#32, 0xbe58e5b2#32, 0x3d7650c5#32, 0xbc97f776#32,
  0x3bc28973#32, 0xbafda210#32, 0x3a26f4d6#32, 0xb95cfc57#32, 0x3892b223#32, 0xb7c31aff#32,
  0x3701e262#32, 0xb62cfd60#32, 0x3566590a#32, 0xb499ef2f#32, 0x33ce75b9#32, 0xb3076f83#32,
  0x32310e81#32, 0xb16b4fb9#32, 0x309966be#32, 0xb01ad800#32, 0x2f6b6640#32]

def ASIF_DIG_1_2_LO : List W := [0xb20f193e#32, 0x31ffa107#32, 0xb00e2ca3#32, 0x2fcec7eb#32,
  0xaee50eef#32, 0xad5dc4d2#32, 0xadea2503#32, 0x2cf0145e#32, 0xabc4748b#32, 0xab44a8bd#32,
  0x2a895b90#32, 0xa9db5c48#32, 0x28ad0282#32, 0xa8228743#32, 0xa681ba20#32, 0xa63102c6#32,
  0xa5896d07#32, 0x24b22f58#32, 0x241b4251#32, 0x220ab7d2#32, 0x210750a2#32]

def ASIF_DIG_2_4_HI : List W := [0x3f6c3b98#32, 0x3eca34cc#32, 0xbd9dd002#32, 0x3ca26456#32,
  0xbbba0c76#32, 0x3ae13098#32, 0xba0cb685#32, 0x39336ae5#32, 0xb867cf67#32, 0x37971c84#32,
  0xb6c638aa#32, 0x3602600e#32, 0xb52c76ab#32, 0x3469d91d#32, 0xb39a2914#32, 0x32a576f0#32,
  0xb1e44a3d#32, 0x319ab799#32, 0xb0c6e494#32]

def ASIF_DIG_2_4_LO : List W := [0x31e41276#32, 0x3214c218#32, 0xb17003a3#32, 0xb061242f#32,
  0xaf2a6ea5#32, 0x2e3ce3e9#32, 0x2c3b1ffb#32, 0xac668acd#32, 0x2b117016#32, 0x2b1ddbd7#32,
  0x29e001f8#32, 0x29cb9634#32, 0xa72bc130#32, 0xa6ccd46e#32, 0xa7433156#32, 0xa4249477#32,
  0xa498e2ba#32, 0x2439e69f#32, 0xa3538824#32]

def ASIF_DIG_4_6_HI : List W := [0x3fc0c877#32, 0x3e62a27c#32, 0xbcc7d7be#32, 0x3b6a0c8d#32,
  0xba199b89#32, 0x38d64911#32, 0xb79b2563#32, 0x36664a82#32, 0xb52de9ad#32, 0x34050974#32,
  0xb2cd4803#32, 0x319e28b7#32, 0xb079ab3b#32, 0x2f63777d#32, 0xae2b3be6#32]

def ASIF_DIG_4_6_LO : List W := [0xb30e285c#32, 0x310beba0#32, 0xae3ebdad#32, 0xadedea58#32,
  0x2dff008a#32, 0x2be25011#32, 0xaa8666b4#32, 0xa8bd779e#32, 0xa8d10398#32, 0xa7008684#32,
  0x26711aa8#32, 0x25015f0c#32, 0xa2a1a1cc#32, 0xa2e3e5a8#32, 0xa1f3dd7e#32]

def ASIF_DIG_6_10_HI : List W := [0x40010045#32, 0x3e885512#32, 0xbd10feb0#32, 0x3bcd501b#32,
  0xbaa34c3d#32, 0x398a57f4#32, 0xb873d4f0#32, 0x375cb572#32, 0xb64babc3#32, 0x353ee0a2#32,
  0xb434aedc#32, 0x33285f15#32, 0xb2221070#32, 0x31496b4d#32, 0xb0436314#32]

def ASIF_DIG_6_10_LO : List W := [0x32e88f96#32, 0xb1c006f9#32, 0x301356d6#32, 0x2f75cf14#32,
  0xae510388#32, 0xad79b109#32, 0xab6e88fb#32, 0x2a04e17f#32, 0x29c696a0#32, 0xa8b28b36#32,
  0xa7f79f36#32, 0xa68a84ba#32, 0x25d182de#32, 0xa432483c#32, 0x232a9a72#32]

def ASIF_HARD_SINC : List (List W) := [[0x3ad2f95b#32, 0x3f7fffb9#32], [0x3cbc9c84#32,
  0x3f7fc6de#32], [0x3cc6c79a#32, 0x3f7fc08b#32], [0x3cd80526#32, 0x3f7fb510#32], [0x3ce554b5#32,
  0x3f7fab8c#32], [0x3cf61d95#32, 0x3f7f9ebd#32], [0x40419d08#32, 0xbc08631b#32], [0x42005acf#32,
  0x3b32c80c#32], [0x44f813ae#32, 0x391d5319#32], [0x473454d8#32, 0x365a1ff9#32], [0x47905a41#32,
  0x36907813#32], [0x4940a608#32, 0x34d89169#32]]

def ASIF_BLOOM1_SINC : W64 := 0x020c40090400a190#64

def ASIF_BLOOM2_SINC : W64 := 0x08020000a8409404#64

def ASIF_HARD_LOGIT : List (List W) := [[0x03d2f29f#32, 0xc2a55b2d#32], [0x0b265d7b#32,
  0xc291095f#32], [0x0f61ff63#32, 0xc2855565#32], [0x111c87f8#32, 0xc28085df#32], [0x1344cd4b#32,
  0xc2750a2b#32], [0x13b2d101#32, 0xc272a687#32], [0x145cb6d4#32, 0xc26f092f#32], [0x16a57ea8#32,
  0xc262531b#32], [0x16c5ee7a#32, 0xc2619bd4#32], [0x18b06f2a#32, 0xc256fa6f#32], [0x195a8a50#32,
  0xc253597d#32], [0x1a21db87#32, 0xc24f0163#32], [0x1b1cdfa8#32, 0xc24995d9#32], [0x1b81ab52#32,
  0xc2479316#32], [0x1dc9bc00#32, 0xc23ab763#32], [0x1dc9e7c1#32, 0xc23ab685#32], [0x1e0b6c02#32,
  0xc2396beb#32], [0x1e9977ac#32, 0xc23643d9#32], [0x22925ad4#32, 0xc220462d#32], [0x2423c085#32,
  0xc21781d1#32], [0x2758eec4#32, 0xc205bf23#32], [0x28e3fa26#32, 0xc1fa75df#32], [0x29bd4f07#32,
  0xc1f0db65#32], [0x2b33df5c#32, 0xc1e0a16b#32], [0x2b93dbd5#32, 0xc1dca73d#32], [0x2c7f0b54#32,
  0xc1d2bf25#32], [0x2f650197#32, 0xc1b2564d#32], [0x303bb647#32, 0xc1a8d665#32], [0x31f401d5#32,
  0xc1961a87#32], [0x3489cc36#32, 0xc172cec5#32], [0x35c418a7#32, 0xc156fb5b#32], [0x3798e284#32,
  0xc12e9a59#32], [0x39b07568#32, 0xc0ffe24b#32], [0x3b4e9c2c#32, 0xc0b83423#32]]

def ASIF_BLOOM1_LOGIT : W64 := 0x08a275e90c22c52a#64

def ASIF_BLOOM2_LOGIT : W64 := 0x81132b5097f42345#64

def ASIF_HARD_LOG1MEXP : List (List W) := [[0x03d2f29f#32, 0xc2a55b2d#32], [0x0b265d7b#32,
  0xc291095f#32], [0x0f61ff63#32, 0xc2855565#32], [0x111c87f8#32, 0xc28085df#32], [0x1344cd4b#32,
  0xc2750a2b#32], [0x13b2d101#32, 0xc272a687#32], [0x145cb6d4#32, 0xc26f092f#32], [0x16a57ea8#32,
  0xc262531b#32], [0x16c5ee7a#32, 0xc2619bd4#32], [0x18b06f2a#32, 0xc256fa6f#32], [0x195a8a50#32,
  0xc253597d#32], [0x1a21db87#32, 0xc24f0163#32], [0x1b1cdfa8#32, 0xc24995d9#32], [0x1b81ab52#32,
  0xc2479316#32], [0x1dc9bc00#32, 0xc23ab763#32], [0x1dc9e7c1#32, 0xc23ab685#32], [0x1e0b6c02#32,
  0xc2396beb#32], [0x1e9977ac#32, 0xc23643d9#32], [0x22925ad4#32, 0xc220462d#32], [0x2423c085#32,
  0xc21781d1#32], [0x2758eec4#32, 0xc205bf23#32], [0x2c5e79a6#32, 0xc1d3d6f3#32], [0x2c7eff20#32,
  0xc1d2bf87#32], [0x2d187065#32, 0xc1cbc611#32], [0x2ec7e29d#32, 0xc1b8f867#32], [0x31d3d20a#32,
  0xc1973c3d#32], [0x32baf231#32, 0xc18d24f1#32], [0x341b7ddf#32, 0xc17bf715#32], [0x34e1011d#32,
  0xc16af65f#32], [0x35a3775f#32, 0xc159e4d5#32], [0x35cddaa1#32, 0xc1563475#32], [0x3851c235#32,
  0xc11e73f1#32], [0x3dd295a5#32, 0xc014d854#32], [0x3f6f084e#32, 0xbeffadbb#32], [0x3fd7d2ae#32,
  0xbe51c66e#32], [0x404f5fcd#32, 0xbd239a9e#32], [0x407b5aff#32, 0xbca2f1f2#32], [0x4085fd60#32,
  0xbc7ac457#32], [0x4140c44a#32, 0xb6c484ed#32], [0x41c402c9#32, 0xadc9222d#32], [0x41d97e37#32,
  0xabdb7c75#32]]

def ASIF_BLOOM1_LOG1MEXP : W64 := 0x0cba75f90d63a12a#64

def ASIF_BLOOM2_LOG1MEXP : W64 := 0xe0836b5092bf2541#64

def ASIF_HARD_DIGAMMA : List (List W) := [[0x2914f105#32, 0xd5dc0181#32], [0x296401c8#32,
  0xd58fb705#32], [0x2f85faf4#32, 0xcf7492c3#32], [0x30918469#32, 0xce612ed7#32], [0x32cbe92d#32,
  0xcc20b29b#32], [0x35c03f6c#32, 0xc92a7267#32], [0x36e4de65#32, 0xc80f2ca1#32], [0x3a6f6560#32,
  0xc488f325#32], [0x3a7879b6#32, 0xc483f2bb#32], [0x3e4f2685#32, 0xc0a75741#32], [0x3ecab682#32,
  0xc025d80d#32], [0x43771e46#32, 0x40b0403f#32], [0x4516dc6a#32, 0x40f93d5d#32], [0x45368ff4#32,
  0x40ff5823#32], [0x46424dbd#32, 0x4116da2d#32], [0x4d54cbc0#32, 0x4199c945#32], [0x4d8c65b9#32,
  0x419c0129#32], [0x4efb2070#32, 0x41abbf2b#32], [0x52916f5c#32, 0x41d3bd03#32], [0x52ac42f6#32,
  0x41d517b5#32], [0x65d890d3#32, 0x4254d1f9#32], [0x6f31a8ec#32, 0x42845a89#32], [0xa72d1367#32,
  0x57bd53d5#32], [0xa7384a93#32, 0x57b1ce33#32], [0xa7423dc3#32, 0x57a8b28b#32], [0xa7543d43#32,
  0x579a644b#32], [0xa761368b#32, 0x57917f6f#32], [0xa7625473#32, 0x5790c7a3#32], [0xa76c7ec7#32,
  0x578a8e85#32], [0xa7702a3b#32, 0x57887087#32], [0xa770ff0f#32, 0x5787f809#32], [0xa77c3237#32,
  0x5781ee3d#32], [0xa77e01ff#32, 0x57810101#32], [0xa77fffff#32, 0x57800001#32], [0xa7ad1367#32,
  0x573d53d5#32], [0xa7b84a93#32, 0x5731ce33#32], [0xa7c23dc3#32, 0x5728b28b#32], [0xa7d43d43#32,
  0x571a644b#32], [0xa7de86a9#32, 0x57134133#32], [0xa7e05475#32, 0x57121211#32], [0xa7ee4bc5#32,
  0x57098279#32], [0xa7f00ff1#32, 0x57087f77#32], [0xa807cc45#32, 0x56f14cb9#32], [0xa8109909#32,
  0x56e29d63#32], [0xa8186799#32, 0x56d701ab#32], [0xa820ddd1#32, 0x56cbb267#32], [0xa97ffffd#32,
  0x55800001#32], [0xa9de9bd0#32, 0x55133335#32], [0xa9e58fd0#32, 0x550ebdd5#32], [0xb04f48eb#32,
  0x4e9e14fd#32], [0xb0c67ca9#32, 0x4e2516c5#32], [0xb354fa58#32, 0x4b99db39#32], [0xb35c5b28#32,
  0x4b94b46b#32], [0xb48575ba#32, 0x4a7586e7#32], [0xb6753bc4#32, 0x48859e8d#32], [0xb6c35dc7#32,
  0x4827b9b3#32], [0xb865d70c#32, 0x468e9071#32], [0xb8ff88dc#32, 0x4600395f#32], [0xb9848951#32,
  0x4577339f#32], [0xb9f2dd84#32, 0x4506e2eb#32], [0xba43d667#32, 0x44a74005#32], [0xba7a446e#32,
  0x4482dc13#32], [0xbd85a51f#32, 0x416a259b#32], [0xbda7ccf9#32, 0x4137bf7c#32], [0xbefa29fc#32,
  0x3e0da581#32], [0xbf700def#32, 0xc1777a51#32], [0xbfba92bd#32, 0x3f8d31e0#32], [0xbfc9503a#32,
  0x3bf0296a#32], [0xbfc96867#32, 0xb5b2289d#32], [0xc027160d#32, 0xb34ea2b0#32], [0xc09523b0#32,
  0xbdbd06ed#32], [0xc0953226#32, 0xbdeb08e4#32], [0xc0b56f96#32, 0xbd113592#32], [0xc0c2faef#32,
  0x41450fb0#32], [0xc0d5b484#32, 0x3aeca923#32], [0xc0d5b59a#32, 0x3543e87b#32], [0xc0d5b5da#32,
  0xb9d9883e#32], [0xc1c6e6e9#32, 0xc0661a23#32], [0xc1ce0cda#32, 0xb60475b5#32], [0xc207183c#32,
  0xbde72601#32], [0xc25b277f#32, 0xb94a8441#32], [0xc272d3a9#32, 0x3fdd5520#32], [0xc2859781#32,
  0xb1e59384#32], [0xc2ac1509#32, 0x41e552fb#32], [0xc2bb8177#32, 0x3fac77c6#32], [0xc2bf9dcf#32,
  0x3367e4d2#32], [0xc2cb9ed4#32, 0xbaaad3f5#32], [0xc302d12a#32, 0x3cdfb251#32], [0xc354d4d8#32,
  0xbb7acf2a#32], [0xc39eeba5#32, 0x3be4d283#32], [0xc3b6ec13#32, 0x396d49bf#32], [0xc3e4ec79#32,
  0x3da8e517#32], [0xc4b5dbe6#32, 0xbdbd9c5c#32], [0xc4bb7bde#32, 0x393e75d9#32], [0xc4e4dbf7#32,
  0x3ae8bee2#32], [0xc5a13719#32, 0x3d696e6b#32], [0xc5a60943#32, 0x416641af#32], [0xc7391ce9#32,
  0xbd8978b9#32], [0xc73f27f5#32, 0xc145539f#32], [0xc740a803#32, 0x42c033a5#32], [0xc7a64d75#32,
  0xb8f71d5a#32], [0xc7a65275#32, 0xb4d51e34#32]]

def ASIF_BLOOM1_DIGAMMA : List W := [0x49b00026#32, 0xda015f03#32, 0xc2391039#32, 0x4e222dc0#32,
  0x14541150#32, 0xc0161082#32, 0xc57f3a02#32, 0x09108852#32]

def ASIF_BLOOM2_DIGAMMA : List W := [0xa44e0099#32, 0x9514474e#32, 0x872224c2#32, 0xb078893d#32,
  0x0000c504#32, 0xe1a0d220#32, 0x00028309#32, 0x46399114#32]

def as_if_sincf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ule 0x4b000000#32 ax)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  let next1 := fun _ =>
    let fx : W := ax
    let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
    cond (BitVec.ult ax 0x3d000000#32)
        (let t : DF := (asif_df_mul_f pi_df fx)
        let t2 : DF := (asif_df_mul t t)
        let p : DF := (asif_df_add_f (asif_df_mul_f t2 (fneg 0x39500d01#32)) 0x3c088889#32)
        let p := (asif_df_add (asif_df_mul p t2) (DF.mk 0xbe2aaaab#32 0x31aaaab0#32))
        let res : DF := (asif_df_add_f (asif_df_mul p t2) 0x3f800000#32)
        (fadd res.hi res.lo))
      <|
    let nf : W := (rintf fx)
    let r : W := (fsub fx nf)
    cond (feq r 0x00000000#32)
        (0x00000000#32)
      <|
    let n_odd : W := ((toInt nf) &&& 1#32)
    let r_neg : W := (r &&& 0x80000000#32)
    let ar : W := (fabsf r)
    let sv : DF := (asif_lgamma_sinpi_half_df ar)
    let sv :=
      cond (((n_odd <<< 31) ^^^ r_neg) != 0)
        (let sv := { sv with hi := (fneg sv.hi) }
        let sv := { sv with lo := (fneg sv.lo) }
        sv)
        (sv)
    let den : DF := (asif_df_mul_f pi_df fx)
    let q : DF := (asif_df_div sv den)
    (fadd q.hi q.lo)
  cond ((((ASIF_BLOOM1_SINC >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_SINC >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_SINC _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SINC _hi) 1#32)) none) 12
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_logitf_cr (x : W) : W :=
  let ux : W := x
  cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32))
      ((fadd x x))
    <|
  cond ((ux &&& 0x7fffffff#32) == 0#32)
      (0xff800000#32)
    <|
  cond (((ux &&& 0x80000000#32) != 0#32) || (BitVec.ult 0x3f800000#32 ux))
      (0x7fc00000#32)
    <|
  cond (ux == 0x3f800000#32)
      (0x7f800000#32)
    <|
  cond (ux == 0x3f000000#32)
      (0x00000000#32)
    <|
  let flip : W := 0#32
  let (x, ux, flip) :=
    cond (BitVec.ult 0x3f000000#32 ux)
      (let x := (fsub 0x3f800000#32 x)
      let ux := x
      let flip := 0x80000000#32
      (x, ux, flip))
      ((x, ux, flip))
  let next1 := fun _ =>
    let res : DF := default
    let res :=
      cond (BitVec.ult ux 0x3e800000#32)
        (let lnx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
        let res :=
          cond (BitVec.ult ux 0x26800000#32)
            (let res := lnx
            res)
            (let ln1mx : DF := (asif_lgamma_log1p_df (DF.mk (fneg x) 0x00000000#32))
            let res := (asif_df_add lnx (DF.mk (fneg ln1mx.hi) (fneg ln1mx.lo)))
            res)
        res)
        (let t : W := (fmaf 0x40000000#32 x (fneg 0x3f800000#32))
        let res :=
          cond (flt (fabsf t) 0x3d800000#32)
            (let t2 : DF := (asif_df_2prod t t)
            let pt : W := (fmaf t2.hi (fdiv 0x3f800000#32 0x41300000#32) (fdiv 0x3f800000#32 0x41100000#32))
            let pt := (fmaf t2.hi pt (fdiv 0x3f800000#32 0x40e00000#32))
            let p : DF := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul_f t2 pt))
            let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p t2))
            let p := (asif_df_add_f (asif_df_mul p t2) 0x3f800000#32)
            let res := (asif_df_mul_f p (fmul 0x40000000#32 t))
            res)
            (let q : DF := (asif_df_div (DF.mk x 0x00000000#32) (asif_df_2sum 0x3f800000#32 (fneg x)))
            let res := (asif_lgamma_log_df_pos q)
            res)
        res)
    ((fadd res.hi res.lo) ^^^ flip)
  cond ((((ASIF_BLOOM1_LOGIT >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOGIT >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOGIT _hi) 0#32)) (some ((at1 (at2 ASIF_HARD_LOGIT _hi) 1#32) ^^^ flip)) none) 34
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_log1mexpf_cr (x : W) : W :=
  let ux : W := x
  cond (BitVec.ult 0x7f800000#32 (ux &&& 0x7fffffff#32))
      ((fadd x x))
    <|
  cond ((ux &&& 0x7fffffff#32) == 0#32)
      (0xff800000#32)
    <|
  cond ((ux &&& 0x80000000#32) != 0#32)
      (0x7fc00000#32)
    <|
  cond (BitVec.ule 0x42d00000#32 ux)
      (0x80000000#32)
    <|
  cond (BitVec.ule 0x42180000#32 ux)
      ((fneg (as_if_expf_cr (fneg x))))
    <|
  let next1 := fun _ =>
    cond (BitVec.ult ux 0x26800000#32)
        (let lnx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
        (fadd lnx.hi lnx.lo))
      <|
    cond (BitVec.ult ux 0x3d800000#32)
        (let lnx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
        let x2 : DF := (asif_df_2prod x x)
        let p : W := (fmaf x2.hi (fdiv 0x3f800000#32 0x48313000#32) (fdiv (fneg 0x3f800000#32) 0x45340000#32))
        let c : DF := (asif_df_add (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (asif_df_mul_f x2 p))
        let tail : DF := (asif_df_add_f (asif_df_mul c x2) (fmul (fneg 0x3f000000#32) x))
        let res : DF := (asif_df_add lnx tail)
        (fadd res.hi res.lo))
      <|
    let ke : W := 0#32
    let (r2, ke) := (asif_exp_df_scaled (DF.mk (fneg x) 0x00000000#32))
    let em : DF := r2
    let sc : W := ((ke + 127#32) <<< 23)
    let e : DF := (DF.mk (fmul em.hi sc) (fmul em.lo sc))
    let res : DF := default
    let res :=
      cond (flt x 0x3f400000#32)
        (let u : DF := (asif_df_add_f (DF.mk (fneg e.hi) (fneg e.lo)) 0x3f800000#32)
        let res := (asif_lgamma_log_df_pos u)
        res)
        (let res := (asif_lgamma_log1p_df (DF.mk (fneg e.hi) (fneg e.lo)))
        res)
    (fadd res.hi res.lo)
  cond ((((ASIF_BLOOM1_LOG1MEXP >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOG1MEXP >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOG1MEXP _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOG1MEXP _hi) 1#32)) none) 41
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def asif_digamma_ge1_df (x : DF) : DF :=
  cond (flt x.hi 0x40000000#32)
      (let x0_hi : W := 0x3fbb16c3#32
      let x0_mid : W := 0x3255af90#32
      let x0_lo : W := 0xa511e563#32
      let d1 : DF := (asif_df_add_f x (fneg x0_hi))
      let d : DF := (asif_df_add (asif_df_add_f d1 (fneg x0_mid)) (DF.mk (fneg x0_lo) 0x00000000#32))
      let u : DF := (asif_df_add_f (asif_df_mul_f x 0x40000000#32) (fneg 0x40400000#32))
      let p : DF := (asif_ibessel_eval_df ASIF_DIG_1_2_HI ASIF_DIG_1_2_LO 20#32 u)
      (asif_df_mul d p))
    <|
  cond (flt x.hi 0x40800000#32)
      (let u : DF := (asif_df_add_f x (fneg 0x40400000#32))
      (asif_ibessel_eval_df ASIF_DIG_2_4_HI ASIF_DIG_2_4_LO 18#32 u))
    <|
  cond (flt x.hi 0x40c00000#32)
      (let u : DF := (asif_df_add_f x (fneg 0x40a00000#32))
      (asif_ibessel_eval_df ASIF_DIG_4_6_HI ASIF_DIG_4_6_LO 14#32 u))
    <|
  cond (flt x.hi 0x41200000#32)
      (let u : DF := (asif_df_add_f (asif_df_mul_f x 0x3f000000#32) (fneg 0x40800000#32))
      (asif_ibessel_eval_df ASIF_DIG_6_10_HI ASIF_DIG_6_10_LO 14#32 u))
    <|
  let lnx : DF := (asif_lgamma_log_df_pos x)
  cond (fle 0x57800000#32 x.hi)
      (lnx)
    <|
  let inv : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) x)
  let res : DF := (asif_df_add lnx (DF.mk (fmul (fneg 0x3f000000#32) inv.hi) (fmul (fneg 0x3f000000#32) inv.lo)))
  let res :=
    cond (flt x.hi 0x4b800000#32)
      (let inv2 : DF := (asif_df_mul inv inv)
      let p : W := (fmaf inv2.hi (fdiv (fneg 0x3f800000#32) 0x41400000#32) (fdiv 0x442cc000#32 0x46fff000#32))
      let p := (fmaf inv2.hi p (fdiv (fneg 0x3f800000#32) 0x43040000#32))
      let p := (fmaf inv2.hi p (fdiv 0x3f800000#32 0x43700000#32))
      let p := (fmaf inv2.hi p (fdiv (fneg 0x3f800000#32) 0x437c0000#32))
      let s : DF := (asif_df_add (DF.mk 0x3c088889#32 0xaf888889#32) (asif_df_mul_f inv2 p))
      let s := (asif_df_add (DF.mk 0xbdaaaaab#32 0x312aaaab#32) (asif_df_mul s inv2))
      let res := (asif_df_add res (asif_df_mul s inv2))
      res)
      (res)
  res

def asif_digamma_pos_df (x : DF) : DF :=
  cond (flt x.hi 0x3f800000#32)
      (let psi1 : DF := (asif_digamma_ge1_df (asif_df_add_f x 0x3f800000#32))
      let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) x)
      (asif_df_add psi1 (DF.mk (fneg invx.hi) (fneg invx.lo))))
    <|
  (asif_digamma_ge1_df x)

def as_if_digammaf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      ((cond (sgn != 0) 0x7f800000#32 0xff800000#32))
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sgn != 0) 0x7fc00000#32 x))
    <|
  cond ((sgn != 0) && (BitVec.ule 0x4b000000#32 ax))
      (0x7fc00000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x32800000#32)
        (cond (BitVec.ule ax 0x200000#32)
            ((cond (sgn != 0) 0x7f800000#32 0xff800000#32))
          <|
        let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let invs : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk sx 0x00000000#32))
        let invs :=
          cond (!(sgn != 0))
            (let invs := { invs with hi := (fneg invs.hi) }
            let invs := { invs with lo := (fneg invs.lo) }
            invs)
            (invs)
        let invs :=
          cond (BitVec.ule 0x26800000#32 ax)
            (let sc : W := ((k_shift + 127#32) <<< 23)
            let neg_g : DF := (DF.mk 0xbf13c468#32 0x31e4127a#32)
            let invs := (asif_df_add invs (asif_df_mul_f neg_g sc))
            invs)
            (invs)
        (asif_mc_scale_df_pow2 invs (-k_shift)))
      <|
    cond (!(sgn != 0))
        (cond (BitVec.ule 0x57800000#32 ux)
            ((as_if_logf_cr x))
          <|
        let r : DF := (asif_digamma_pos_df (DF.mk x 0x00000000#32))
        (fadd r.hi r.lo))
      <|
    let nf : W := (rintf x)
    let r : W := (fsub x nf)
    cond (feq r 0x00000000#32)
        (0x7fc00000#32)
      <|
    let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
    let ar : W := (fabsf r)
    let sv : DF := default
    let cv : DF := default
    let (sv, cv) :=
      cond (fle ar 0x3e800000#32)
        (let th : DF := (asif_df_mul_f pi_df ar)
        let (sv, cv) := (asif_mc_sincos_reduced th)
        (sv, cv))
        (let th : DF := (asif_df_mul_f pi_df (fsub 0x3f000000#32 ar))
        let (cv, sv) := (asif_mc_sincos_reduced th)
        (sv, cv))
    let picot : DF := (asif_df_mul pi_df (asif_df_div cv sv))
    let picot :=
      cond (flt r 0x00000000#32)
        (let picot := { picot with hi := (fneg picot.hi) }
        let picot := { picot with lo := (fneg picot.lo) }
        picot)
        (picot)
    let psi1mx : DF := (asif_digamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x)))
    let res : DF := (asif_df_add psi1mx (DF.mk (fneg picot.hi) (fneg picot.lo)))
    (fadd res.hi res.lo)
  cond (((((at1 ASIF_BLOOM1_DIGAMMA (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_DIGAMMA (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_DIGAMMA _hi) 0#32)) (some (at1 (at2 ASIF_HARD_DIGAMMA _hi) 1#32)) none) 102
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_TRIGAMMA : List (List W) := [[0x3251da38#32, 0x59be7c4b#32], [0x32d1da38#32,
  0x58be7c4b#32], [0x33b479ca#32, 0x5700c5b1#32], [0x3579e4ff#32, 0x538654c1#32], [0x3585bc31#32,
  0x536a839b#32], [0x38f51450#32, 0x4c8ba953#32], [0x3acfeb7b#32, 0x48c20b37#32], [0x3df53839#32,
  0x428e4be9#32], [0x3fb85c24#32, 0x3f7ca631#32], [0x3fc1af13#32, 0x3f6c8c8f#32], [0x402ad2c0#32,
  0x3ee82163#32], [0x402c108d#32, 0x3ee62329#32], [0x40413293#32, 0x3ec8bd88#32], [0x40d09a9d#32,
  0x3e29be6d#32], [0x40decdd2#32, 0x3e1e22d2#32], [0x40edc0f7#32, 0x3e13834f#32], [0x411bd2fd#32,
  0x3ddd7407#32], [0x41222ebf#32, 0x3dd45654#32], [0x41398d99#32, 0x3db86dbf#32], [0x413cab7e#32,
  0x3db54052#32], [0x416fa60f#32, 0x3d8d6643#32], [0x42cfc019#32, 0x3c1e7d49#32], [0x430d09e9#32,
  0x3be928b3#32], [0x4a2aaaae#32, 0x34bfffff#32], [0x4a87cc46#32, 0x34714cb9#32], [0x4a90990a#32,
  0x34629d63#32], [0x4a9beab0#32, 0x345229d9#32], [0x4aa24cf8#32, 0x3449e59d#32], [0x4aa644a0#32,
  0x34451451#32], [0x4aad1368#32, 0x343d53d5#32], [0x4ab84a94#32, 0x3431ce33#32], [0x4ae1368c#32,
  0x34117f6f#32], [0x4ae25474#32, 0x3410c7a3#32], [0x4aec7ec8#32, 0x340a8e85#32], [0x4af02a3c#32,
  0x34087087#32], [0x4af0ff10#32, 0x3407f809#32], [0x4afc3238#32, 0x3401ee3d#32], [0x4afe0200#32,
  0x34010101#32], [0x4b000000#32, 0x34000001#32], [0x4ba05f6a#32, 0x334c52f5#32], [0x4bc43a90#32,
  0x3326fd21#32], [0x4c343fa6#32, 0x32b5cb19#32], [0x4d52986d#32, 0x319b98d1#32], [0x4df5e14a#32,
  0x310544ab#32], [0x4e6ef28a#32, 0x30892281#32], [0x4ea48e2a#32, 0x3047216f#32], [0xb251da38#32,
  0x59be7c4b#32], [0xb2d1da38#32, 0x58be7c4b#32], [0xb3b479ca#32, 0x5700c5b1#32], [0xb579e4ff#32,
  0x538654c1#32], [0xb585bc31#32, 0x536a839b#32], [0xb98e592c#32, 0x4b4efe28#32], [0xbaa8624f#32,
  0x4913ee59#32], [0xbcbc1617#32, 0x44ed5638#32], [0xbef257ee#32, 0x410fb57f#32], [0xc049c19f#32,
  0x4238d2cd#32], [0xc1c4edea#32, 0x41345426#32], [0xc2249562#32, 0x4249979f#32], [0xc28804de#32,
  0x462cf467#32], [0xc5d7e5f9#32, 0x419a97bf#32], [0xc89dbc9c#32, 0x4286c9a9#32]]

def ASIF_BLOOM1_TRIGAMMA : List W := [0x22410005#32, 0x00220844#32, 0x03680024#32, 0x2012507c#32,
  0x20c004a6#32, 0x00020820#32, 0x0c204860#32, 0x20ac1218#32]

def ASIF_BLOOM2_TRIGAMMA : List W := [0x0a28c6c0#32, 0x22494820#32, 0x03400404#32, 0x80410068#32,
  0x290001f0#32, 0xe2202401#32, 0x04048014#32, 0x80228200#32]

def asif_trigamma_ge1_df (x : DF) : DF :=
  let acc : DF := (DF.mk 0x00000000#32 0x00000000#32)
  let (acc, x) := (whileLoop (fun (acc, x) => (flt x.hi 0x41200000#32)) (fun (acc, x) =>
      let x2 : DF := (asif_df_mul x x)
      let inv : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) x2)
      let acc := (asif_df_add acc inv)
      let x := (asif_df_add_f x 0x3f800000#32)
      (acc, x)
    ) 64 (acc, x)).getD default
  let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) x)
  let inv2 : DF := (asif_df_mul invx invx)
  let w : W := inv2.hi
  let p_tail : W := (fmaf w 0x3f955555#32 0xbe819608#32)
  let p_tail := (fmaf w p_tail 0x3d9b13b1#32)
  let p_tail := (fmaf w p_tail 0xbd088889#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3cc30c31#32 0xb073cf3d#32) (fmul w p_tail))
  let p := (asif_df_add (DF.mk 0xbd088889#32 0x30888889#32) (asif_df_mul p inv2))
  let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul p inv2))
  let inv3 : DF := (asif_df_mul inv2 invx)
  let res : DF := (asif_df_add invx (asif_df_mul_f inv2 0x3f000000#32))
  let res := (asif_df_add res (asif_df_mul inv3 p))
  (asif_df_add acc res)

def asif_trigamma_pos_df (x : DF) : DF :=
  cond (flt x.hi 0x3f800000#32)
      (let x2 : DF := (asif_df_mul x x)
      let inv : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) x2)
      (asif_df_add (asif_trigamma_ge1_df (asif_df_add_f x 0x3f800000#32)) inv))
    <|
  (asif_trigamma_ge1_df x)

def asif_mc_sig (u : W) : W :=
  ((u &&& 0x7fffff#32) ||| 0x800000#32)

def asif_mc_recip_gap (m : W) (q : W) (upward : W) : W :=
  let r : W := (cond (m == 0x800000#32) 0x1000000#32 (asif_mc_sig q))
  (cond (upward != 0) (m * ((2#32 * r) + 1#32)) (0#32 - (m * ((2#32 * r) - 1#32))))

def asif_mc_trigamma_tail (ux : W) (q : W) : W :=
  let e : W := ((ux >>> 23) - 127#32)
  cond (BitVec.sle 48#32 e)
      (q)
    <|
  let m : W := (asif_mc_sig ux)
  let r : W := q
  let gap : W := (asif_mc_recip_gap m r 1#32)
  (r + (bit (BitVec.ule ((BitVec.setWidth 64 gap) * (BitVec.setWidth 64 m)) ((BitVec.signExtend 64 1#32) <<< (70#32 - e).toNat))))

def asif_mc_e1e_tail (ux : W) (q : W) : W :=
  let e : W := ((ux >>> 23) - 127#32)
  cond (BitVec.sle 48#32 e)
      (q)
    <|
  let m : W := (asif_mc_sig ux)
  let r : W := q
  let gap : W := (asif_mc_recip_gap m r 0#32)
  let p : W64 := (((BitVec.setWidth 64 gap) * (BitVec.setWidth 64 m)) + (BitVec.setWidth 64 (gap >>> (e - 23#32).toNat)))
  (r - (bit (BitVec.ult p ((BitVec.signExtend 64 1#32) <<< (71#32 - e).toNat))))

def asif_mc_dawson_tail (ax : W) (q : W) : W :=
  let e : W := ((ax >>> 23) - 127#32)
  cond (BitVec.sle 24#32 e)
      (q)
    <|
  let m : W := (asif_mc_sig ax)
  let r : W := q
  let gap : W := (asif_mc_recip_gap m r 1#32)
  cond (BitVec.ule (1#32 <<< 19) gap)
      (q)
    <|
  let square : W64 := ((BitVec.setWidth 64 m) * (BitVec.setWidth 64 m))
  let p : W64 := (((BitVec.setWidth 64 gap) * (square >>> 4)) + (((BitVec.setWidth 64 gap) * (square &&& (BitVec.setWidth 64 15#32))) >>> 4))
  (r + (bit (BitVec.ult p ((BitVec.signExtend 64 1#32) <<< (89#32 - (2#32 * e)).toNat))))

def as_if_trigammaf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0x7f800000#32)
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sgn != 0) 0x7fc00000#32 0x00000000#32))
    <|
  cond ((sgn != 0) && (BitVec.ule 0x4b000000#32 ax))
      (0x7f800000#32)
    <|
  cond (BitVec.ule ax 0x1f800000#32)
      (0x7f800000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x34800000#32)
        (let k_shift : W := ((ax >>> 23) - 127#32)
        let sx : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
        let s2 : DF := (asif_df_2prod sx sx)
        let invs2 : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) s2)
        let invs2 :=
          cond (BitVec.ule 0x33000000#32 ax)
            (let sc : W := (((2#32 * k_shift) + 127#32) <<< 23)
            let zeta2 : DF := (DF.mk 0x3fd28d33#32 0x322582c3#32)
            let invs2 := (asif_df_add invs2 (asif_df_mul_f zeta2 sc))
            invs2)
            (invs2)
        (asif_mc_scale_df_pow2 invs2 ((-2#32) * k_shift)))
      <|
    cond (!(sgn != 0))
        (cond (BitVec.ule 0x50000000#32 ux)
            ((asif_mc_trigamma_tail ux (fdiv 0x3f800000#32 x)))
          <|
        let r : DF := (asif_trigamma_pos_df (DF.mk x 0x00000000#32))
        (fadd r.hi r.lo))
      <|
    let nf : W := (rintf x)
    let r : W := (fsub x nf)
    cond (feq r 0x00000000#32)
        (0x7f800000#32)
      <|
    let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
    let ar : W := (fabsf r)
    let sv : DF := default
    let cv : DF := default
    let (sv, cv) :=
      cond (fle ar 0x3e800000#32)
        (let th : DF := (asif_df_mul_f pi_df ar)
        let (sv, cv) := (asif_mc_sincos_reduced th)
        (sv, cv))
        (let th : DF := (asif_df_mul_f pi_df (fsub 0x3f000000#32 ar))
        let (cv, sv) := (asif_mc_sincos_reduced th)
        (sv, cv))
    let p_over_s : DF := (asif_df_div pi_df sv)
    let csc2 : DF := (asif_df_mul p_over_s p_over_s)
    let p1mx : DF := (asif_trigamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x)))
    let res : DF := (asif_df_add csc2 (DF.mk (fneg p1mx.hi) (fneg p1mx.lo)))
    (fadd res.hi res.lo)
  cond (((((at1 ASIF_BLOOM1_TRIGAMMA (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_TRIGAMMA (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_TRIGAMMA _hi) 0#32)) (some (at1 (at2 ASIF_HARD_TRIGAMMA _hi) 1#32)) none) 61
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LOGNDTR : List (List W) := [[0x33162bec#32, 0xbf317217#32], [0x3445f795#32,
  0xbf317215#32], [0x38c1b7ae#32, 0xbf316d43#32], [0x3a88273e#32, 0xbf313bcd#32], [0x3dc9fb66#32,
  0xbf1e159f#32], [0x3e66f4ba#32, 0xbf076977#32], [0x3eb5a512#32, 0xbee59a7b#32], [0x3fd1130c#32,
  0xbd573ea6#32], [0x3fee28f9#32, 0xbd02abb9#32], [0x403a474d#32, 0xbaec9faa#32], [0x40e38fb9#32,
  0xab21ca9b#32], [0x41385351#32, 0x8d29121f#32], [0x413be4ee#32, 0x8b463f42#32], [0x4144a258#32,
  0x8688def9#32], [0x414588d0#32, 0x8608439e#32], [0x4145bc28#32, 0x85e933b1#32], [0xb82ff0e8#32,
  0xbf317449#32], [0xb93eb031#32, 0xbf317b9b#32], [0xb9c27da1#32, 0xbf31857f#32], [0xbac184b9#32,
  0xbf31bf57#32], [0xbb060838#32, 0xbf31dd1f#32], [0xbc2b73b2#32, 0xbf339793#32], [0xbdcb99a5#32,
  0xbf4690f5#32], [0xc0050ebf#32, 0xc07e4dcb#32], [0xc22075bf#32, 0xc44a4de9#32], [0xc3b83031#32,
  0xc78488b9#32], [0xc43b84a6#32, 0xc8895c00#32], [0xc658c325#32, 0xccb789e5#32], [0xc78bf1ca#32,
  0xcf1900eb#32], [0xc78c185f#32, 0xcf195555#32], [0xc8624de3#32, 0xd0c80d9c#32], [0xc8a4b8b7#32,
  0xd153fa5f#32]]

def ASIF_BLOOM1_LOGNDTR : List W := [0x00002000#32, 0x00584080#32, 0x24002201#32, 0x38020000#32,
  0x08000020#32, 0x49000100#32, 0x05004a0c#32, 0x02080010#32]

def ASIF_BLOOM2_LOGNDTR : List W := [0x004a0010#32, 0x00004002#32, 0x20082210#32, 0x22000800#32,
  0x64420000#32, 0x64101000#32, 0x00209041#32, 0x21000000#32]

def as_if_logndtrf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0xbf317218#32)
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sgn != 0) 0xff800000#32 0x80000000#32))
    <|
  cond ((!(sgn != 0)) && (fle 0x4164cccd#32 x))
      (0x80000000#32)
    <|
  cond ((sgn != 0) && (BitVec.ule 0x4b000000#32 ax))
      ((fmaf (fmul (fneg 0x3f000000#32) x) x (fneg 0x41880000#32)))
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let inv_sq2 : DF := (DF.mk 0x3f3504f3#32 0x324fe77a#32)
    let two_over_sqrtpi : DF := (DF.mk 0x3f906eba#32 0x3282265e#32)
    let neg_ln2 : DF := (DF.mk 0xbf317218#32 0x3102e308#32)
    let a : W := (fabsf x)
    cond (flt a 0x400ccccd#32)
        (let z : DF := (asif_df_mul_f inv_sq2 a)
        let e0 : DF := (asif_eval_erf_pos_df z.hi)
        let ek : W := 0#32
        let nz2 : DF := (asif_df_2prod (fmul (fneg 0x3f000000#32) a) a)
        let (r2, ek) := (asif_exp_df_scaled nz2)
        let exp_nz2 : DF := r2
        let exp_f : W := (asif_mc_scale_df_pow2 exp_nz2 ek)
        let corr : W := (fmul (fmul two_over_sqrtpi.hi exp_f) z.lo)
        let erf_z : DF := (asif_df_add_f e0 corr)
        cond (!(sgn != 0))
            (let p : DF := (asif_df_mul_f (asif_df_add_f erf_z 0x3f800000#32) 0x3f000000#32)
            let r : DF := (asif_log_df p 0#32)
            (fadd r.hi r.lo))
          <|
        let p : DF := (asif_df_mul_f (asif_df_add (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk (fneg erf_z.hi) (fneg erf_z.lo))) 0x3f000000#32)
        let r : DF := (asif_log_df p 0#32)
        (fadd r.hi r.lo))
      <|
    let z : DF := (asif_df_mul_f inv_sq2 a)
    let ecx0 : DF := (asif_eval_erfcx_pos_df z.hi)
    let d_ecx : W := (fmul (fmaf (fmul 0x40000000#32 z.hi) ecx0.hi (fneg two_over_sqrtpi.hi)) z.lo)
    let ecx : DF := (asif_df_add_f ecx0 d_ecx)
    cond (sgn != 0)
        (let nz2 : DF := (asif_df_2prod (fmul (fneg 0x3f000000#32) a) a)
        let l_ecx : DF := (asif_log_df ecx 0#32)
        let res : DF := (asif_df_add nz2 (asif_df_add neg_ln2 l_ecx))
        (fadd res.hi res.lo))
      <|
    let ek : W := 0#32
    let nz2 : DF := (asif_df_2prod (fmul (fneg 0x3f000000#32) a) a)
    let (r3, ek) := (asif_exp_df_scaled nz2)
    let exp_nz2 : DF := r3
    let u : DF := (asif_df_mul_f (asif_df_mul ecx exp_nz2) 0x3f000000#32)
    cond (fle 0x40f00000#32 x)
        (let neg_u : DF := (DF.mk (fneg u.hi) (fneg u.lo))
        (asif_mc_scale_df_pow2 neg_u ek))
      <|
    let sc : W := ((ek + 127#32) <<< 23)
    let us : DF := (DF.mk (fmul u.hi sc) (fmul u.lo sc))
    let res : DF := (asif_lgamma_log1p_df (DF.mk (fneg us.hi) (fneg us.lo)))
    (fadd res.hi res.lo)
  cond (((((at1 ASIF_BLOOM1_LOGNDTR (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_LOGNDTR (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found4 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOGNDTR _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOGNDTR _hi) 1#32)) none) 32
      match found4 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_EXPREL : List (List W) := [[0x34000000#32, 0x3f800001#32], [0x351ffffe#32,
  0x3f800003#32], [0x35cffff9#32, 0x3f800007#32], [0x3607fffa#32, 0x3f800009#32], [0x3647fff3#32,
  0x3f80000d#32], [0x36c3ffe7#32, 0x3f800019#32], [0x3701ffea#32, 0x3f800021#32], [0x3741ffcf#32,
  0x3f800031#32], [0x37c0ff9f#32, 0x3f800061#32], [0x38007faa#32, 0x3f800081#32], [0x38dbbe09#32,
  0x3f8001b7#32], [0x3a2ebe0f#32, 0x3f800aed#32], [0x3aef6ea9#32, 0x3f801df3#32], [0x3b15fcb1#32,
  0x3f802587#32], [0x3cb7d8b0#32, 0x3f817275#32], [0x3d45051f#32, 0x3f8320df#32], [0x3d707c5e#32,
  0x3f83d50c#32], [0x3da484a9#32, 0x3f85481b#32], [0x3de36259#32, 0x3f87604e#32], [0x41b7f625#32,
  0x4dc91a19#32], [0x41c3c1de#32, 0x4ece67cc#32], [0x41efaf12#32, 0x529fa8c3#32], [0x41f94d49#32,
  0x537f64a4#32], [0x424e81a6#32, 0x61dd89c0#32], [0x42611e7f#32, 0x652692dd#32], [0x4282b41d#32,
  0x6b987c98#32], [0x42a8d7fd#32, 0x79285d45#32], [0xb4e00002#32, 0x3f7ffffd#32], [0xb5f8000a#32,
  0x3f7ffff1#32], [0xb6fe002a#32, 0x3f7fffc1#32], [0xb874c138#32, 0x3f7ffe17#32], [0xb907f181#32,
  0x3f7ffbc1#32], [0xba199bae#32, 0x3f7feccd#32], [0xbab54f65#32, 0x3f7fd2b1#32], [0xbd3027a4#32,
  0x3f7a92bf#32], [0xbd3c9b75#32, 0x3f7a3209#32], [0xbd40b80f#32, 0x3f7a1226#32], [0xbf33204e#32,
  0x3f382121#32]]

def ASIF_BLOOM1_EXPREL : List W := [0x49004000#32, 0x20c3c800#32, 0x08046004#32, 0x00064202#32,
  0x52004140#32, 0x08000200#32, 0x00040840#32, 0x80100000#32]

def ASIF_BLOOM2_EXPREL : List W := [0x00008000#32, 0x00000300#32, 0x04429081#32, 0x00e18120#32,
  0x00000400#32, 0x50088200#32, 0x02006802#32, 0x02921401#32]

def as_if_exprelf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0x3f800000#32)
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sgn != 0) 0x00000000#32 x))
    <|
  cond ((!(sgn != 0)) && (fle 0x42ba999a#32 x))
      (0x7f800000#32)
    <|
  cond (BitVec.ult ax 0x33000000#32)
      ((fadd 0x3f800000#32 (fmul 0x3f000000#32 x)))
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x3d000000#32)
        (let p_tail : W := (fmaf x 0x37d00d01#32 0x39500d01#32)
        let p_tail := (fmaf x p_tail 0x3ab60b61#32)
        let p_tail := (fmaf x p_tail 0x3c088889#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (fmul x p_tail))
        let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul_f p x))
        let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul_f p x))
        let res : DF := (asif_df_add_f (asif_df_mul_f p x) 0x3f800000#32)
        (fadd res.hi res.lo))
      <|
    cond ((sgn != 0) && (fle x (fneg 0x41f00000#32)))
        (let q : W := (fdiv (fneg 0x3f800000#32) x)
        cond ((flt (fneg 0x42000000#32) x) && ((asif_mc_recip_gap (asif_mc_sig ax) q 0#32) == 1#32))
            ((q - 1#32))
          <|
        q)
      <|
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
    let ex : DF := r2
    cond ((!(sgn != 0)) && (fle 0x41f00000#32 x))
        (let q : DF := (asif_df_div ex (DF.mk x 0x00000000#32))
        (asif_mc_scale_df_pow2 q k))
      <|
    let sc : W := ((k + 127#32) <<< 23)
    let es : DF := (DF.mk (fmul ex.hi sc) (fmul ex.lo sc))
    let em1 : DF := (asif_df_add_f es (fneg 0x3f800000#32))
    let res : DF := (asif_df_div em1 (DF.mk x 0x00000000#32))
    (fadd res.hi res.lo)
  cond (((((at1 ASIF_BLOOM1_EXPREL (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_EXPREL (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_EXPREL _hi) 0#32)) (some (at1 (at2 ASIF_HARD_EXPREL _hi) 1#32)) none) 38
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LOGERFC : List (List W) := [[0x272a320c#32, 0xa7400b89#32], [0x282ea3d2#32,
  0xa8450f5f#32], [0x29d23202#32, 0xa9ed2e17#32], [0x2b078e17#32, 0xab18f51d#32], [0x311972ca#32,
  0xb12d25e1#32], [0x33dda987#32, 0xb3fa1e79#32], [0x365de59a#32, 0xb67a6260#32], [0x3963aae0#32,
  0xb980769f#32], [0x3a7d5224#32, 0xba8effba#32], [0x3abb7aef#32, 0xbad3b833#32], [0x3b769298#32,
  0xbb8b68c1#32], [0x3ba91468#32, 0xbbbf5786#32], [0x3c3b1dda#32, 0xbc54805f#32], [0x3cb047e7#32,
  0xbcc955bd#32], [0x3cd0a5ae#32, 0xbceed480#32], [0x3cd1de58#32, 0xbcf03f89#32], [0x3cdd29e9#32,
  0xbcfd5fca#32], [0x3dabf143#32, 0xbdcb5431#32], [0x3f221aca#32, 0xbf7e2c41#32], [0x4276e6ce#32,
  0xc56e6b83#32], [0x4342b6c0#32, 0xc7141f55#32], [0x43e440d9#32, 0xc84b853f#32], [0x456e03d8#32,
  0xcb5d4b2f#32], [0x4a74843e#32, 0xd5698c5b#32], [0xab4bebc6#32, 0x2b6619a7#32], [0xac602ecd#32,
  0x2c7cf695#32], [0xadc1ba70#32, 0x2dda9955#32], [0xadfe83cf#32, 0x2e0f983b#32], [0xaffacf7a#32,
  0x300d8130#32], [0xba6251e2#32, 0x3a7f4010#32], [0xbc69ce92#32, 0x3c82da11#32], [0xbc6dfe6e#32,
  0x3c852d02#32], [0xbc7affd3#32, 0x3c8c63e8#32], [0xbc823c98#32, 0x3c91a443#32], [0xbc89ec8d#32,
  0x3c9a2804#32], [0xbc92d925#32, 0x3ca4078f#32], [0xbce1e0c7#32, 0x3cfaedc9#32], [0xbcf82b3e#32,
  0x3d09a20d#32], [0xbd144824#32, 0x3d23ebba#32], [0xbd40a8d1#32, 0x3d53ab08#32], [0xbd45785e#32,
  0x3d58cee1#32], [0xbd69749b#32, 0x3d7f08c1#32], [0xbda65501#32, 0x3db33334#32], [0xbe637e97#32,
  0x3e61b9e3#32], [0xbf5c8d7f#32, 0x3f132ba2#32]]

def ASIF_BLOOM1_LOGERFC : List W := [0x01804900#32, 0x45046010#32, 0x81109080#32, 0x01401410#32,
  0x80080c24#32, 0x92011052#32, 0x00441020#32, 0x00000006#32]

def ASIF_BLOOM2_LOGERFC : List W := [0x20910100#32, 0x40000020#32, 0x0090150a#32, 0xce010100#32,
  0x00480400#32, 0xa4a01200#32, 0x20a22000#32, 0x002c0882#32]

def as_if_logerfcf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0x00000000#32)
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sgn != 0) 0x3f317218#32 0xff800000#32))
    <|
  cond ((!(sgn != 0)) && (BitVec.ule 0x4b000000#32 ax))
      ((fmaf (fneg x) x (fneg 0x41880000#32)))
    <|
  cond ((sgn != 0) && (fle x (fneg 0x40a00000#32)))
      (0x3f317218#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x32800000#32)
        (let c1 : DF := (DF.mk 0x3f906ebb#32 0xb37bd649#32)
        let k_shift : W := default
        let sx : W := default
        let (sx, k_shift) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
            let k_shift := ((-126#32) - lz)
            (sx, k_shift))
            (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
            let k_shift := ((ax >>> 23) - 127#32)
            (sx, k_shift))
        let coeff : DF := (cond (BitVec.ule 0x20000000#32 ax) (asif_df_add_f c1 (fmul 0x3f22f983#32 x)) c1)
        let p : DF := (asif_df_mul_f coeff sx)
        let v : W := (asif_mc_scale_df_pow2 p k_shift)
        (v ^^^ (sgn ^^^ 0x80000000#32)))
      <|
    let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
    let a : W := (fabsf x)
    cond (flt a 0x3fc00000#32)
        (let e : DF := (asif_eval_erf_pos_df a)
        cond (!(sgn != 0))
            (cond (flt a 0x3e800000#32)
                (let r : DF := (asif_lgamma_log1p_df (DF.mk (fneg e.hi) (fneg e.lo)))
                (fadd r.hi r.lo))
              <|
            let ec : DF := (asif_df_add (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk (fneg e.hi) (fneg e.lo)))
            let r : DF := (asif_log_df ec 0#32)
            (fadd r.hi r.lo))
          <|
        cond (flt a 0x3e800000#32)
            (let r : DF := (asif_lgamma_log1p_df e)
            (fadd r.hi r.lo))
          <|
        let ec : DF := (asif_df_add_f e 0x3f800000#32)
        let r : DF := (asif_log_df ec 0#32)
        (fadd r.hi r.lo))
      <|
    let ecx : DF := (asif_eval_erfcx_pos_df a)
    cond (!(sgn != 0))
        (let nx2 : DF := (asif_df_2prod (fneg a) a)
        let l_ecx : DF := (asif_log_df ecx 0#32)
        let res : DF := (asif_df_add nx2 l_ecx)
        (fadd res.hi res.lo))
      <|
    let ek : W := 0#32
    let nx2 : DF := (asif_df_2prod (fneg a) a)
    let (r2, ek) := (asif_exp_df_scaled nx2)
    let exp_nx2 : DF := r2
    let sc : W := ((ek + 127#32) <<< 23)
    let u : DF := (asif_df_mul_f (asif_df_mul ecx exp_nx2) (fmul 0x3f000000#32 sc))
    let res : DF := (asif_df_add ln2 (asif_lgamma_log1p_df (DF.mk (fneg u.hi) (fneg u.lo))))
    (fadd res.hi res.lo)
  cond (((((at1 ASIF_BLOOM1_LOGERFC (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_LOGERFC (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOGERFC _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOGERFC _hi) 1#32)) none) 45
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LAMBERT_W0 : List (List W) := [[0x333504f4#32, 0x333504f3#32], [0x34e6c15f#32,
  0x34e6c159#32], [0x357bf7eb#32, 0x357bf7db#32], [0x3750ec49#32, 0x3750eb9f#32], [0x386cdb21#32,
  0x386cd7b5#32], [0x3d450091#32, 0x3d3c2843#32], [0x3dc02caf#32, 0x3db05253#32], [0x3e1faebd#32,
  0x3e0b5d37#32], [0x3e9786bd#32, 0x3e6fc8e7#32], [0x403aaa4b#32, 0x3f848c15#32], [0x47d30a33#32,
  0x4115ac15#32], [0x4be85455#32, 0x4168dc63#32], [0x4f82a0d7#32, 0x4199f365#32], [0x550bd7c6#32,
  0x41d4e647#32], [0x59dbcafd#32, 0x42045745#32], [0x5e1b8a1f#32, 0x421b4598#32], [0x60a1db51#32,
  0x4228f4c9#32], [0x617a0740#32, 0x422d5d7d#32], [0x63658958#32, 0x4237e0c5#32], [0x63663051#32,
  0x4237e39d#32], [0x63872c11#32, 0x423884c6#32], [0x6c0d8170#32, 0x4266f02f#32], [0x6f674456#32,
  0x42793bd5#32], [0x71a6c81d#32, 0x4282cc39#32], [0x789c4b8b#32, 0x4295cdfb#32], [0x789c772f#32,
  0x4295ce89#32], [0x7a0d1072#32, 0x4299b4ff#32], [0x7ccddc0e#32, 0x42a14c4b#32], [0x7d4d3566#32,
  0x42a2a941#32], [0xb44a62c0#32, 0xb44a62c3#32], [0xb507c3b3#32, 0xb507c3b7#32], [0xb840bded#32,
  0xb840c031#32], [0xbe3778b9#32, 0xbe65950b#32], [0xbebbd965#32, 0xbf6db1fb#32]]

def ASIF_BLOOM1_LAMBERT_W0 : List W := [0xc00c0048#32, 0x00000006#32, 0x08012100#32, 0x40101020#32,
  0x01802284#32, 0x00100200#32, 0x84040040#32, 0x00a00109#32]

def ASIF_BLOOM2_LAMBERT_W0 : List W := [0x00004000#32, 0x00200000#32, 0x00005000#32, 0x00285084#32,
  0xa404a408#32, 0x00040060#32, 0x41182050#32, 0x04208101#32]

def as_if_lambert_w0f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sgn != 0) 0x7fc00000#32 x))
    <|
  cond ((sgn != 0) && (BitVec.ule 0x3ebc5ab2#32 ax))
      (0x7fc00000#32)
    <|
  cond (BitVec.ult ax 0x32800000#32)
      (x)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let w0 : W := default
    let w0 :=
      cond (flt x (fneg 0x3ea3d70a#32))
        (let e_df : DF := (DF.mk 0x402df854#32 0x33a2bb56#32)
        let ex1 : DF := (asif_df_add_f (asif_df_mul_f e_df x) 0x3f800000#32)
        let p2 : W := (fmul 0x40000000#32 (fadd ex1.hi ex1.lo))
        let p : W := (cond (flt 0x00000000#32 p2) (fmul p2 (as_if_rsqrtf_cr p2)) 0x00000000#32)
        let w0 := (fadd (fneg 0x3f800000#32) (fmul p (fadd 0x3f800000#32 (fmul p (fadd (fneg 0x3eaaaaab#32) (fmul p 0x3e1c71c7#32))))))
        w0)
        (let w0 :=
          cond (flt x 0x40400000#32)
            (let num : W := (fmul x (fadd 0x3f800000#32 (fmul x (fadd 0x3fcccccd#32 (fmul 0x3eb33333#32 x)))))
            let den : W := (fadd 0x3f800000#32 (fmul x (fadd 0x40266666#32 (fmul x (fadd 0x3fb9999a#32 (fmul 0x3e0f5c29#32 x))))))
            let w0 := (fdiv num den)
            w0)
            (let lx : W := (as_if_logf_cr x)
            let llx : W := (as_if_logf_cr lx)
            let w0 := (fadd (fsub lx llx) (fdiv llx lx))
            w0)
        w0)
    let w : DF := (DF.mk w0 0x00000000#32)
    let n_it : W := (cond (flt x (fneg 0x3eb33333#32)) 4#32 3#32)
    let w := loop (fun k w =>
        let it : W := BitVec.ofNat 32 k
        let k : W := 0#32
        let (r2, k) := (asif_exp_df_scaled w)
        let eu : DF := r2
        let inv2k : W := ((127#32 - k) <<< 23)
        let xs : DF := (DF.mk (fmul x inv2k) 0x00000000#32)
        let f : DF := (asif_df_add (asif_df_mul w eu) (DF.mk (fneg xs.hi) (fneg xs.lo)))
        let wp1 : DF := (asif_df_add_f w 0x3f800000#32)
        let wp2 : DF := (asif_df_add_f w 0x40000000#32)
        let denom : DF := (asif_df_add (asif_df_mul eu wp1) (asif_df_mul_f (asif_df_div (asif_df_mul wp2 f) wp1) (fneg 0x3f000000#32)))
        let dw : DF := (asif_df_div f denom)
        let w := (asif_df_add w (DF.mk (fneg dw.hi) (fneg dw.lo)))
        w
      ) (steps 0#32 n_it) w
    (fadd w.hi w.lo)
  cond (((((at1 ASIF_BLOOM1_LAMBERT_W0 (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_LAMBERT_W0 (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LAMBERT_W0 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LAMBERT_W0 _hi) 1#32)) none) 34
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_CLOGLOG : List (List W) := [[0x03d2f29f#32, 0xc2a55b2d#32], [0x0b265d7b#32,
  0xc291095f#32], [0x0f61ff63#32, 0xc2855565#32], [0x111c87f8#32, 0xc28085df#32], [0x1344cd4b#32,
  0xc2750a2b#32], [0x13b2d101#32, 0xc272a687#32], [0x145cb6d4#32, 0xc26f092f#32], [0x16a57ea8#32,
  0xc262531b#32], [0x16c5ee7a#32, 0xc2619bd4#32], [0x18b06f2a#32, 0xc256fa6f#32], [0x195a8a50#32,
  0xc253597d#32], [0x1a21db87#32, 0xc24f0163#32], [0x1b1cdfa8#32, 0xc24995d9#32], [0x1b81ab52#32,
  0xc2479316#32], [0x1dc9bc00#32, 0xc23ab763#32], [0x1dc9e7c1#32, 0xc23ab685#32], [0x1e0b6c02#32,
  0xc2396beb#32], [0x1e9977ac#32, 0xc23643d9#32], [0x22925ad4#32, 0xc220462d#32], [0x2423c085#32,
  0xc21781d1#32], [0x2758eec4#32, 0xc205bf23#32], [0x28e3fa26#32, 0xc1fa75df#32], [0x29bd4f07#32,
  0xc1f0db65#32], [0x29fd22f8#32, 0xc1ee8859#32], [0x2c01c360#32, 0xc1d82708#32], [0x3251d4d0#32,
  0xc191c3ff#32], [0x33ccc052#32, 0xc181537d#32], [0x3837e13d#32, 0xc1208f17#32], [0x395b42e7#32,
  0xc1078fab#32], [0x3b6cab0e#32, 0xc0b3e681#32], [0x3bd7d00c#32, 0xc0a09fb3#32], [0x3c5d09cc#32,
  0xc08990ec#32], [0x3e8a9e9d#32, 0xbf939180#32], [0x3f218b50#32, 0xbb41ec78#32], [0x3f21d279#32,
  0xb6faea9f#32], [0x3f21d2a6#32, 0xb448acfd#32], [0x3f21d2a7#32, 0xb2d5a542#32], [0x3f21d2aa#32,
  0x34f79a2a#32], [0x3f21d2ad#32, 0x357e4754#32], [0x3f21de44#32, 0x39fc8847#32], [0x3f24f3af#32,
  0x3d081d4d#32]]

def ASIF_BLOOM1_CLOGLOG : List W := [0x00000040#32, 0x12000002#32, 0x01640011#32, 0x10008402#32,
  0x1881c122#32, 0x13001104#32, 0x00d28080#32, 0x00409000#32]

def ASIF_BLOOM2_CLOGLOG : List W := [0x02000825#32, 0x10200228#32, 0x8a042800#32, 0x01080180#32,
  0x42020010#32, 0x0031c029#32, 0x00000086#32, 0x40000002#32]

def as_if_cloglogf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0xff800000#32)
    <|
  cond ((sgn != 0) || (BitVec.ult 0x3f800000#32 ax))
      (0x7fc00000#32)
    <|
  cond (ux == 0x3f800000#32)
      (0x7f800000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ux 0x32800000#32)
        (let lx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
        let res : DF := (asif_df_add_f lx (fmul 0x3f000000#32 x))
        (fadd res.hi res.lo))
      <|
    let ml : DF := default
    let ml :=
      cond (BitVec.ule ux 0x3f000000#32)
        (let l1m : DF := (asif_lgamma_log1p_df (DF.mk (fneg x) 0x00000000#32))
        let ml := (DF.mk (fneg l1m.hi) (fneg l1m.lo))
        ml)
        (let l1m : DF := (asif_lgamma_log_df_pos (DF.mk (fsub 0x3f800000#32 x) 0x00000000#32))
        let ml := (DF.mk (fneg l1m.hi) (fneg l1m.lo))
        ml)
    let res : DF := (asif_lgamma_log_df_pos ml)
    (fadd res.hi res.lo)
  cond (((((at1 ASIF_BLOOM1_CLOGLOG (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_CLOGLOG (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_CLOGLOG _hi) 0#32)) (some (at1 (at2 ASIF_HARD_CLOGLOG _hi) 1#32)) none) 41
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_INVCLOGLOG : List (List W) := [[0x33711e07#32, 0x3f21d2a7#32], [0x36477bd7#32,
  0x3f21d2b9#32], [0x37702692#32, 0x3f21d2ff#32], [0x3be416ff#32, 0x3f227a79#32], [0x3e5b3a5b#32,
  0x3f35d2e3#32], [0xb6dd03f0#32, 0x3f21d27f#32], [0xb84cfeac#32, 0x3f21d179#32], [0xb8c13856#32,
  0x3f21d06f#32], [0xbc2e7756#32, 0x3f20d1ed#32], [0xbe873898#32, 0x3f093801#32], [0xc0367d62#32,
  0x3d65e503#32], [0xc043e8b4#32, 0x3d3b6bf1#32], [0xc046f1ce#32, 0x3d32eea5#32], [0xc054317a#32,
  0x3d121414#32], [0xc057b32a#32, 0x3d0a6c57#32], [0xc06682fa#32, 0x3cdc6d10#32], [0xc07ff5f6#32,
  0x3c94c42d#32], [0xc0849ffa#32, 0x3c80d3b3#32], [0xc1ae2374#32, 0x2fc18781#32], [0xc233e0f0#32,
  0x1f0b578e#32], [0xc236e4b4#32, 0x1e832866#32], [0xc27d58d9#32, 0x11c550d9#32], [0xc29749e5#32,
  0x08e9aaa0#32], [0xc2abb454#32, 0x018d2f96#32], [0xc2ac0052#32, 0x01736c63#32], [0xc2b27dd9#32,
  0x0012f7ef#32], [0xc2b2e798#32, 0x000f6dce#32]]

def ASIF_BLOOM1_INVCLOGLOG : List W := [0x40040000#32, 0xc0000000#32, 0x00400004#32, 0x00504000#32,
  0x60050400#32, 0x50050000#32, 0x44002400#32, 0x00048400#32]

def ASIF_BLOOM2_INVCLOGLOG : List W := [0x10180090#32, 0x00000801#32, 0x01400081#32, 0x49000800#32,
  0x82000808#32, 0x00000000#32, 0x04000000#32, 0x08243012#32]

def as_if_invcloglogf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sgn != 0) 0x00000000#32 0x3f800000#32))
    <|
  cond ((!(sgn != 0)) && (fle 0x40400000#32 x))
      (0x3f800000#32)
    <|
  cond ((sgn != 0) && (fle x (fneg 0x42d00000#32)))
      (0x00000000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
    let eu : DF := r2
    cond ((sgn != 0) && (fle x (fneg 0x42080000#32)))
        ((asif_mc_scale_df_pow2 eu k))
      <|
    let sc : W := ((k + 127#32) <<< 23)
    let ex : DF := (DF.mk (fmul eu.hi sc) (fmul eu.lo sc))
    cond (flt ex.hi 0x3d800000#32)
        (let t : W := ex.hi
        let tail : W := (fmaf t 0x39500d01#32 0xbab60b61#32)
        let tail := (fmaf t tail 0x3c088889#32)
        let tail := (fmaf t tail 0xbd2aaaab#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (fmul t tail))
        let p := (asif_df_add (DF.mk (fneg 0x3f000000#32) 0x00000000#32) (asif_df_mul p ex))
        let p := (asif_df_add_f (asif_df_mul p ex) 0x3f800000#32)
        let res : DF := (asif_df_mul eu p)
        (asif_mc_scale_df_pow2 res k))
      <|
    let k2 : W := 0#32
    let (r3, k2) := (asif_exp_df_scaled (DF.mk (fneg ex.hi) (fneg ex.lo)))
    let em : DF := r3
    let sc2 : W := ((k2 + 127#32) <<< 23)
    let ems : DF := (DF.mk (fmul em.hi sc2) (fmul em.lo sc2))
    let res : DF := (asif_df_add_f (DF.mk (fneg ems.hi) (fneg ems.lo)) 0x3f800000#32)
    (fadd res.hi res.lo)
  cond (((((at1 ASIF_BLOOM1_INVCLOGLOG (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_INVCLOGLOG (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found4 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_INVCLOGLOG _hi) 0#32)) (some (at1 (at2 ASIF_HARD_INVCLOGLOG _hi) 1#32)) none) 27
      match found4 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SOFTSIGN : List (List W) := [[0x33ddb3d8#32, 0x33ddb3d7#32], [0x344a62c3#32,
  0x344a62c1#32], [0x38c61ed5#32, 0x38c61a0b#32], [0x3a191650#32, 0x3a18ff71#32], [0x3a77fe00#32,
  0x3a77c1ff#32], [0x3ae51df4#32, 0x3ae4b79b#32], [0x3b2bb3af#32, 0x3b2b40d3#32], [0x3bb0db38#32,
  0x3bafe82b#32], [0x3c0b8116#32, 0x3c0a5391#32], [0x3c43b37f#32, 0x3c416423#32], [0x3e4cccce#32,
  0x3e2aaaab#32], [0xb3ddb3d8#32, 0xb3ddb3d7#32], [0xb44a62c3#32, 0xb44a62c1#32], [0xb8c61ed5#32,
  0xb8c61a0b#32], [0xba191650#32, 0xba18ff71#32], [0xba77fe00#32, 0xba77c1ff#32], [0xbae51df4#32,
  0xbae4b79b#32], [0xbb2bb3af#32, 0xbb2b40d3#32], [0xbbb0db38#32, 0xbbafe82b#32], [0xbc0b8116#32,
  0xbc0a5391#32], [0xbc43b37f#32, 0xbc416423#32], [0xbe4cccce#32, 0xbe2aaaab#32]]

def ASIF_BLOOM1_SOFTSIGN : List W := [0x12000430#32, 0x00442000#32, 0x00000008#32, 0x08000004#32,
  0x12000430#32, 0x00442000#32, 0x00000008#32, 0x08000004#32]

def ASIF_BLOOM2_SOFTSIGN : List W := [0x82080020#32, 0x00000400#32, 0x10100100#32, 0x00001000#32,
  0x82080020#32, 0x00000400#32, 0x10100100#32, 0x00001000#32]

def as_if_softsignf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      ((sgn ||| 0x3f800000#32))
    <|
  cond (BitVec.ult ax 0x33000000#32)
      (x)
    <|
  cond (BitVec.ule 0x4c000000#32 ax)
      ((sgn ||| 0x3f800000#32))
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let den : DF := (asif_df_2sum 0x3f800000#32 ax)
    let res : DF := (asif_df_div (DF.mk x 0x00000000#32) den)
    (fadd res.hi res.lo)
  cond (((((at1 ASIF_BLOOM1_SOFTSIGN (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SOFTSIGN (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_SOFTSIGN _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SOFTSIGN _hi) 1#32)) none) 22
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def asif_e1_le_df (x : W) : DF :=
  let neg_gamma : DF := (DF.mk 0xbf13c468#32 0x31e4127a#32)
  let lx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
  let base : DF := (asif_df_add neg_gamma (DF.mk (fneg lx.hi) (fneg lx.lo)))
  cond (flt x 0x32800000#32)
      ((asif_df_add_f base x))
    <|
  let term : DF := (DF.mk x 0x00000000#32)
  let sum : DF := term
  let (term, sum) := loop (fun k (term, sum) =>
      let k : W := 2#32 + BitVec.ofNat 32 k
      let num : DF := (asif_df_mul_f (asif_df_mul_f term (fneg x)) (ofInt (k - 1#32)))
      let term := (asif_df_div num (DF.mk (ofInt (k * k)) 0x00000000#32))
      let sum := (asif_df_add sum term)
      (term, sum)
    ) 17 (term, sum)
  (asif_df_add base sum)

def asif_e1e_gt_df (x : W) : DF :=
  let n : W := (cond (fle 0x41800000#32 x) 10#32 (cond (fle 0x40c00000#32 x) 18#32 (cond (fle 0x40200000#32 x) 32#32 52#32)))
  let cf_f : W := 0x00000000#32
  let cf_f := loop (fun k cf_f =>
      let k : W := n - BitVec.ofNat 32 k
      let fk : W := (ofInt k)
      let cf_f := (fdiv (fmul fk fk) (fsub (fadd x (ofInt ((2#32 * k) + 1#32))) cf_f))
      cf_f
    ) (stepsTo 17#32 n) cf_f
  let cf : DF := (DF.mk cf_f 0x00000000#32)
  let ktop : W := (cond (BitVec.slt n 16#32) n 16#32)
  let cf := loop (fun k cf =>
      let k : W := ktop - BitVec.ofNat 32 k
      let den : DF := (asif_df_add (asif_df_2sum x (ofInt ((2#32 * k) + 1#32))) (DF.mk (fneg cf.hi) (fneg cf.lo)))
      let cf := (asif_df_div (DF.mk (ofInt (k * k)) 0x00000000#32) den)
      cf
    ) (stepsTo 1#32 ktop) cf
  let den0 : DF := (asif_df_add (asif_df_2sum x 0x3f800000#32) (DF.mk (fneg cf.hi) (fneg cf.lo)))
  (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) den0)

def ASIF_HARD_E1 : List (List W) := [[0x0072c03f#32, 0x42adbcb9#32], [0x01000f87#32, 0x42ac21a5#32],
  [0x019d0223#32, 0x42aa5669#32], [0x036da93a#32, 0x42a5597d#32], [0x03915f49#32, 0x42a4f245#32],
  [0x0a3376ac#32, 0x429280d1#32], [0x0ed05d57#32, 0x4285ba57#32], [0x12ce5574#32, 0x42755073#32],
  [0x138d314b#32, 0x4271495d#32], [0x13da7dd4#32, 0x426f8a43#32], [0x15c2ced9#32, 0x4264e89d#32],
  [0x1aab90d9#32, 0x4249b0e3#32], [0x1cbdc472#32, 0x423e3281#32], [0x1eb640ef#32, 0x423344bd#32],
  [0x2026845a#32, 0x422b4fdd#32], [0x229a569e#32, 0x421dc0b9#32], [0x22f88aea#32, 0x421bd8d1#32],
  [0x26eee6d6#32, 0x4205d311#32], [0x2af6b59a#32, 0x41df07c1#32], [0x2c6dc6b8#32, 0x41ceb097#32],
  [0x2d73837d#32, 0x41c368a1#32], [0x2da61c44#32, 0x41c0ec77#32], [0x301f8291#32, 0x41a585ad#32],
  [0x30cbd555#32, 0x419e03f3#32], [0x3242b47d#32, 0x418dbf16#32], [0x32bb3e5c#32, 0x4188838c#32],
  [0x34d35165#32, 0x4162bb25#32], [0x34f22e6e#32, 0x41608cc3#32], [0x358030b1#32, 0x41548c43#32],
  [0x3672e6d0#32, 0x413f3b38#32], [0x39c4b66b#32, 0x40e9f573#32], [0x3a0b2bf4#32, 0x40dedb30#32],
  [0x3dd487cd#32, 0x3fe50d11#32], [0x3f4dcabf#32, 0x3e9dea7e#32], [0x3f94a589#32, 0x3e2c8505#32],
  [0x413a023c#32, 0x353f0518#32], [0x417150ab#32, 0x329705f5#32], [0x422d8fca#32, 0x1d73c567#32],
  [0x425a7f62#32, 0x15287b9b#32], [0x427f7bd9#32, 0x0e6442a9#32], [0x429ae094#32, 0x047d9991#32],
  [0x42a318cc#32, 0x017d17a8#32]]

def ASIF_BLOOM1_E1 : List W := [0x20000080#32, 0x04100046#32, 0x08400100#32, 0x46040c29#32,
  0x00100005#32, 0x08302000#32, 0x16400022#32, 0x84020881#32]

def ASIF_BLOOM2_E1 : List W := [0x00a00008#32, 0x06098c00#32, 0x22404814#32, 0x10012902#32,
  0x00801000#32, 0x00200080#32, 0x18850a00#32, 0xe0010000#32]

def as_if_e1f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0x7f800000#32)
    <|
  cond (sgn != 0)
      (0x7fc00000#32)
    <|
  cond ((ax == 0x7f800000#32) || (fle 0x42c80000#32 x))
      (0x00000000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (fle x 0x3fa00000#32)
        (let r : DF := (asif_e1_le_df x)
        (fadd r.hi r.lo))
      <|
    let e1e : DF := (asif_e1e_gt_df x)
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk (fneg x) 0x00000000#32))
    let emx : DF := r2
    (asif_mc_scale_df_pow2 (asif_df_mul e1e emx) k)
  cond (((((at1 ASIF_BLOOM1_E1 (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_E1 (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_E1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_E1 _hi) 1#32)) none) 42
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_E1E : List (List W) := [[0x0072c03f#32, 0x42adbcb9#32], [0x01000f87#32,
  0x42ac21a5#32], [0x019d0223#32, 0x42aa5669#32], [0x036da93a#32, 0x42a5597d#32], [0x03915f49#32,
  0x42a4f245#32], [0x0a3376ac#32, 0x429280d1#32], [0x0ed05d57#32, 0x4285ba57#32], [0x12ce5574#32,
  0x42755073#32], [0x138d314b#32, 0x4271495d#32], [0x13da7dd4#32, 0x426f8a43#32], [0x15c2ced9#32,
  0x4264e89d#32], [0x1aab90d9#32, 0x4249b0e3#32], [0x1cbdc472#32, 0x423e3281#32], [0x1eb640ef#32,
  0x423344bd#32], [0x2026845a#32, 0x422b4fdd#32], [0x229a569e#32, 0x421dc0b9#32], [0x22f88aea#32,
  0x421bd8d1#32], [0x26eee6d6#32, 0x4205d311#32], [0x291bddd6#32, 0x41f356e9#32], [0x2eba8708#32,
  0x41b4e7eb#32], [0x2f7795da#32, 0x41ad1867#32], [0x306deeca#32, 0x41a252b7#32], [0x32cbb81a#32,
  0x4187d6d5#32], [0x32cc6d28#32, 0x4187cfbd#32], [0x34920702#32, 0x4168a4eb#32], [0x360d5405#32,
  0x4147e599#32], [0x38896e5e#32, 0x4110e70f#32], [0x3a0a8e9b#32, 0x40df1d9b#32], [0x3c4afe80#32,
  0x4077eafd#32], [0x3e2d7eaf#32, 0x3fce5078#32], [0x3ef341d0#32, 0x3f735e53#32], [0x3fa39949#32,
  0x3f00c78b#32], [0x3fa859d6#32, 0x3efc5d0e#32], [0x424ebb1f#32, 0x3c9b8d09#32], [0x47fc6997#32,
  0x3701d179#32]]

def ASIF_BLOOM1_E1E : List W := [0x0820008c#32, 0x00000006#32, 0x08210000#32, 0x46001c19#32,
  0x00100004#32, 0x08900000#32, 0x00408040#32, 0x80500805#32]

def ASIF_BLOOM2_E1E : List W := [0x01a00050#32, 0x05000802#32, 0x02084000#32, 0x90012802#32,
  0x00800020#32, 0x08a00804#32, 0x18a40800#32, 0x20010000#32]

def as_if_e1ef_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0x7f800000#32)
    <|
  cond (sgn != 0)
      (0x7fc00000#32)
    <|
  cond (ax == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ule 0x4c000000#32 ux)
      (cond (BitVec.ult ux 0x7e800000#32)
          ((asif_mc_e1e_tail ux (fdiv 0x3f800000#32 x)))
        <|
      let e : W := ((ux >>> 23) - 127#32)
      let m : W := ((127#32 <<< 23) ||| (ux &&& 0x7fffff#32))
      (asif_mc_scale_df_pow2 (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk m 0x00000000#32)) (-e)))
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (fle x 0x3fa00000#32)
        (let e1 : DF := (asif_e1_le_df x)
        let k : W := 0#32
        let (r2, k) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
        let ex : DF := r2
        (asif_mc_scale_df_pow2 (asif_df_mul e1 ex) k))
      <|
    let r : DF := (asif_e1e_gt_df x)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_E1E (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_E1E (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_E1E _hi) 0#32)) (some (at1 (at2 ASIF_HARD_E1E _hi) 1#32)) none) 35
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_eluf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (!(sgn != 0))
      (x)
    <|
  (as_if_expm1f_cr x)

def ASIF_HARD_SELU : List (List W) := [[0x80395b45#32, 0x8064d6a5#32], [0xa7f421f9#32,
  0xa8569ad3#32], [0xae78e911#32, 0xaedacdfb#32], [0xaf6a54f8#32, 0xafcdfd49#32], [0xb1be9910#32,
  0xb2278b87#32], [0xb924945e#32, 0xb990a989#32], [0xbc43d719#32, 0xbcab20e4#32], [0xbcc0b6e9#32,
  0xbd276db5#32], [0xbebf7704#32, 0xbf0c6b5a#32]]

def ASIF_BLOOM1_SELU : List W := [0x00000000#32, 0x00010000#32, 0x01000000#32, 0x40000800#32,
  0x00000000#32, 0x20020000#32, 0x88000000#32, 0x00200000#32]

def ASIF_BLOOM2_SELU : List W := [0x10010000#32, 0x00000004#32, 0x00000080#32, 0x08000004#32,
  0x00000002#32, 0x00000200#32, 0x00000000#32, 0x00000200#32]

def asif_selu_mul3_rto (c0 : W) (c1 : W) (c2 : W) (x : W) : W :=
  let p : DF := (asif_df_2prod c0 x)
  let q : DF := (asif_df_2prod c1 x)
  let s : DF := (asif_df_2sum p.lo q.hi)
  let tail : W := (fadd (fmaf c2 x q.lo) s.lo)
  let top : DF := (asif_df_2sum p.hi s.hi)
  (asif_mc_rto_add3 top.hi top.lo tail)

def as_if_seluf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  let lam0 : W := 0x3f867d5f#32
  let lam1 : W := 0xb3156eed#32
  let lam2 : W := 0x260b7e3f#32
  let la0 : W := 0x3fe10966#32
  let la1 : W := 0x32c81e06#32
  let la2 : W := 0x258828b1#32
  let la : DF := (DF.mk la0 la1)
  cond (!(sgn != 0))
      (cond (ax == 0x7f800000#32)
          (x)
        <|
      cond (BitVec.ule 0x7f700000#32 ax)
          ((fmul (asif_selu_mul3_rto lam0 lam1 lam2 (fmul x 0x3d800000#32)) 0x41800000#32))
        <|
      cond (BitVec.ult ax 0x800000#32)
          (let lz : W := ((clz ax) - 8#32)
          let e : W := ((-126#32) - lz)
          let m : W := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
          let p : DF := (asif_df_2prod lam0 m)
          let q : DF := (asif_df_2prod lam1 m)
          let s : DF := (asif_df_2sum p.lo q.hi)
          let t : W := (fadd (fmaf lam2 m q.lo) s.lo)
          let top : DF := (asif_df_2sum p.hi s.hi)
          (asif_mc_scale_df_pow2 (DF.mk top.hi (fadd top.lo t)) e))
        <|
      cond (BitVec.ult ax 0x1c000000#32)
          (let e : W := ((ax >>> 23) - 127#32)
          let m : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
          let y : W := (asif_selu_mul3_rto lam0 lam1 lam2 m)
          (y + (e <<< 23)))
        <|
      (asif_selu_mul3_rto lam0 lam1 lam2 x))
    <|
  cond ((ax == 0x7f800000#32) || (fle x (fneg 0x41a00000#32)))
      (0xbfe10966#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x800000#32)
        (let lz : W := ((clz ax) - 8#32)
        let e : W := ((-126#32) - lz)
        let m : W := ((0x80000000#32 ||| (127#32 <<< 23)) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
        let p : DF := (asif_df_2prod la0 m)
        let q : DF := (asif_df_2prod la1 m)
        let s : DF := (asif_df_2sum p.lo q.hi)
        let t : W := (fadd (fmaf la2 m q.lo) s.lo)
        let top : DF := (asif_df_2sum p.hi s.hi)
        (asif_mc_scale_df_pow2 (DF.mk top.hi (fadd top.lo t)) e))
      <|
    cond (BitVec.ult ax 0x1c000000#32)
        (let e : W := ((ax >>> 23) - 127#32)
        let m : W := ((0x80000000#32 ||| (127#32 <<< 23)) ||| (ax &&& 0x7fffff#32))
        let y : W := (asif_selu_mul3_rto la0 la1 la2 m)
        (y + (e <<< 23)))
      <|
    cond (BitVec.ult ax 0x26000000#32)
        ((asif_selu_mul3_rto la0 la1 la2 x))
      <|
    cond (BitVec.ult ax 0x3d000000#32)
        (let tail : W := (fmaf x 0x39500d01#32 0x3ab60b61#32)
        let tail := (fmaf x tail 0x3c088889#32)
        let tail := (fmaf x tail 0x3d2aaaab#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (fmul x tail))
        let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul_f p x))
        let p := (asif_df_add_f (asif_df_mul_f p x) 0x3f800000#32)
        let em1 : DF := (asif_df_mul_f p x)
        let r : DF := (asif_df_mul la em1)
        (fadd r.hi r.lo))
      <|
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
    let eu : DF := r2
    let sc : W := ((k + 127#32) <<< 23)
    let em1 : DF := (asif_df_add_f (DF.mk (fmul eu.hi sc) (fmul eu.lo sc)) (fneg 0x3f800000#32))
    let r : DF := (asif_df_mul la em1)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_SELU (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SELU (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_SELU _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SELU _hi) 1#32)) none) 9
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_INVSOFTPLUS : List (List W) := [[0x03d2f29f#32, 0xc2a55b2d#32], [0x0b265d7b#32,
  0xc291095f#32], [0x0f61ff63#32, 0xc2855565#32], [0x111c87f8#32, 0xc28085df#32], [0x1344cd4b#32,
  0xc2750a2b#32], [0x13b2d101#32, 0xc272a687#32], [0x145cb6d4#32, 0xc26f092f#32], [0x16a57ea8#32,
  0xc262531b#32], [0x16c5ee7a#32, 0xc2619bd4#32], [0x18b06f2a#32, 0xc256fa6f#32], [0x195a8a50#32,
  0xc253597d#32], [0x1a21db87#32, 0xc24f0163#32], [0x1b1cdfa8#32, 0xc24995d9#32], [0x1b81ab52#32,
  0xc2479316#32], [0x1dc9bc00#32, 0xc23ab763#32], [0x1dc9e7c1#32, 0xc23ab685#32], [0x1e0b6c02#32,
  0xc2396beb#32], [0x1e9977ac#32, 0xc23643d9#32], [0x22925ad4#32, 0xc220462d#32], [0x2423c085#32,
  0xc21781d1#32], [0x2758eec4#32, 0xc205bf23#32], [0x28e3fa26#32, 0xc1fa75df#32], [0x29bd4f07#32,
  0xc1f0db65#32], [0x29fd22f8#32, 0xc1ee8859#32], [0x2c01c360#32, 0xc1d82708#32], [0x3251d4d0#32,
  0xc191c3ff#32], [0x33ccc052#32, 0xc181537d#32], [0x35fc8ba5#32, 0xc152ef21#32], [0x3634a360#32,
  0xc14d348d#32], [0x3ac65102#32, 0xc0cfc5af#32], [0x3c27aa30#32, 0xc092768f#32], [0x3d1ff4ce#32,
  0xc04e4a29#32], [0x3d31e49c#32, 0xc04758b8#32], [0x3d443a2e#32, 0xc040eca5#32], [0x3d54d17c#32,
  0xc03b9960#32], [0x3d648814#32, 0xc036ea8b#32], [0x3d67eb63#32, 0xc035f299#32], [0x3d6938e1#32,
  0xc0359432#32], [0x3d7ea53a#32, 0xc02fc917#32], [0x3ec09432#32, 0xbf48ab6b#32], [0x3ec9cdaa#32,
  0xbf3a3cf3#32], [0x3f317218#32, 0x3182e308#32], [0x3f324f6c#32, 0x3bdcf4ad#32], [0x3f3e9f68#32,
  0x3dcdabab#32], [0x3f6f084e#32, 0x3ede62e1#32], [0x408ac403#32, 0x408a5821#32]]

def ASIF_BLOOM1_INVSOFTPLUS : List W := [0x0c000144#32, 0x92022002#32, 0x00600499#32, 0x90008408#32,
  0x1881c9a2#32, 0x02201104#32, 0x00900084#32, 0x00009080#32]

def ASIF_BLOOM2_INVSOFTPLUS : List W := [0x02000425#32, 0x10282009#32, 0x8a040d20#32, 0x00090080#32,
  0x06820004#32, 0x8030402b#32, 0x02002087#32, 0x40400000#32]

def as_if_invsoftplusf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (0xff800000#32)
    <|
  cond (sgn != 0)
      (0x7fc00000#32)
    <|
  cond ((ax == 0x7f800000#32) || (fle 0x41900000#32 x))
      (x)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ux 0x32800000#32)
        (let lx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
        let r : DF := (asif_df_add_f lx (fmul 0x3f000000#32 x))
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule ux 0x3f317218#32)
        (let em1 : DF := default
        let em1 :=
          cond (BitVec.ult ux 0x3d800000#32)
            (let tail : W := (fmaf x 0x37d00d01#32 0x39500d01#32)
            let tail := (fmaf x tail 0x3ab60b61#32)
            let tail := (fmaf x tail 0x3c088889#32)
            let tail := (fmaf x tail 0x3d2aaaab#32)
            let p : DF := (asif_df_add_f (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (fmul x tail))
            let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul_f p x))
            let p := (asif_df_add_f (asif_df_mul_f p x) 0x3f800000#32)
            let em1 := (asif_df_mul_f p x)
            em1)
            (let k : W := 0#32
            let (r2, k) := (asif_exp_df_scaled (DF.mk x 0x00000000#32))
            let eu : DF := r2
            let sc : W := ((k + 127#32) <<< 23)
            let em1 := (asif_df_add_f (DF.mk (fmul eu.hi sc) (fmul eu.lo sc)) (fneg 0x3f800000#32))
            em1)
        let r : DF := (asif_lgamma_log_df_pos em1)
        (fadd r.hi r.lo))
      <|
    let k : W := 0#32
    let (r3, k) := (asif_exp_df_scaled (DF.mk (fneg x) 0x00000000#32))
    let eu : DF := r3
    let sc : W := ((k + 127#32) <<< 23)
    let l1m : DF := (asif_lgamma_log1p_df (DF.mk (fmul (fneg eu.hi) sc) (fmul (fneg eu.lo) sc)))
    let r : DF := (asif_df_add (DF.mk x 0x00000000#32) l1m)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_INVSOFTPLUS (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_INVSOFTPLUS (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found4 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_INVSOFTPLUS _hi) 0#32)) (some (at1 (at2 ASIF_HARD_INVSOFTPLUS _hi) 1#32)) none) 46
      match found4 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_EXP_NEG_SQ : List (List W) := [[0x3a07c3b7#32, 0x3f7ffffb#32], [0x3afaf34f#32,
  0x3f7fffc3#32], [0x3d5de82e#32, 0x3f7f3fed#32], [0x3fecfb76#32, 0x3d04f3f5#32], [0x40065814#32,
  0x3c47e1ff#32], [0x40da1f49#32, 0x1dfa980f#32], [0x40ffe2e9#32, 0x115730a6#32], [0x4101f175#32,
  0x0fe59283#32], [0x410bf545#32, 0x08435541#32], [0xba07c3b7#32, 0x3f7ffffb#32], [0xbafaf34f#32,
  0x3f7fffc3#32], [0xbd5de82e#32, 0x3f7f3fed#32], [0xbfecfb76#32, 0x3d04f3f5#32], [0xc0065814#32,
  0x3c47e1ff#32], [0xc0da1f49#32, 0x1dfa980f#32], [0xc0ffe2e9#32, 0x115730a6#32], [0xc101f175#32,
  0x0fe59283#32], [0xc10bf545#32, 0x08435541#32]]

def ASIF_BLOOM1_EXP_NEG_SQ : List W := [0x00410100#32, 0x00400000#32, 0x00000200#32, 0x000a1100#32,
  0x00410100#32, 0x00400000#32, 0x00000200#32, 0x000a1100#32]

def ASIF_BLOOM2_EXP_NEG_SQ : List W := [0x60008004#32, 0x00000008#32, 0x12000080#32, 0x00001000#32,
  0x60008004#32, 0x00000008#32, 0x12000080#32, 0x00001000#32]

def as_if_exp_neg_sqf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  cond ((ax == 0x7f800000#32) || (BitVec.ule 0x41233333#32 ax))
      (0x00000000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    let x2 : DF := (asif_df_2prod a a)
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk (fneg x2.hi) (fneg x2.lo)))
    let em : DF := r2
    (asif_mc_scale_df_pow2 em k)
  cond (((((at1 ASIF_BLOOM1_EXP_NEG_SQ (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_EXP_NEG_SQ (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_EXP_NEG_SQ _hi) 0#32)) (some (at1 (at2 ASIF_HARD_EXP_NEG_SQ _hi) 1#32)) none) 18
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_GELU_TANH : List (List W) := [[0x37b0a46f#32, 0x3730a531#32], [0x37f5c377#32,
  0x3775c4ef#32], [0x38028e89#32, 0x37828f5d#32], [0x386412d5#32, 0x37e4155d#32], [0x387f9a4d#32,
  0x37ff9d7b#32], [0x38880c2e#32, 0x38080dfb#32], [0x38bb2b8a#32, 0x383b2ef3#32], [0x38ca1be2#32,
  0x384a1fdc#32], [0x38d5f710#32, 0x3855fb85#32], [0x38d69ec1#32, 0x3856a33d#32], [0x38de82b0#32,
  0x385e8782#32], [0x38e6644a#32, 0x38666975#32], [0x38e6d398#32, 0x3866d8c8#32], [0x38e8d0eb#32,
  0x3868d632#32], [0x38f05c13#32, 0x387061b3#32], [0x38f9ee2b#32, 0x3879f440#32], [0x3c6feb06#32,
  0x3bf2b89b#32], [0x3f414d8f#32, 0x3f15c5dd#32], [0x40878b38#32, 0x40878b0b#32], [0xb7b0a46f#32,
  0xb730a3ad#32], [0xb7f5c377#32, 0xb775c1ff#32], [0xb8028e89#32, 0xb7828db5#32], [0xb86412d5#32,
  0xb7e4104d#32], [0xb87f9a4d#32, 0xb7ff971f#32], [0xb8880c2e#32, 0xb8080a61#32], [0xb8bb2b8a#32,
  0xb83b2821#32], [0xb8ca1be2#32, 0xb84a17e8#32], [0xb8d5f710#32, 0xb855f29b#32], [0xb8d69ec1#32,
  0xb8569a45#32], [0xb8de82b0#32, 0xb85e7dde#32], [0xb8e6644a#32, 0xb8665f1f#32], [0xb8e6d398#32,
  0xb866ce68#32], [0xb8e8d0eb#32, 0xb868cba4#32], [0xb8f05c13#32, 0xb8705673#32], [0xb8f9ee2b#32,
  0xb879e816#32], [0xb95b5b3e#32, 0xb8db51df#32], [0xbb9377a9#32, 0xbb12f01b#32], [0xbb97333a#32,
  0xbb16a4b9#32], [0xbc9bda7e#32, 0xbc197ce1#32], [0xc0a49500#32, 0xb3b71cb9#32], [0xc0a7ff19#32,
  0xb32a26ce#32], [0xc0c19573#32, 0xae6b6a8c#32], [0xc0dcd423#32, 0xa8063a31#32], [0xc0e1b3bc#32,
  0xa6b00b3c#32], [0xc0ed24c3#32, 0xa37426d5#32], [0xc0f66767#32, 0xa094eae5#32], [0xc102ef09#32,
  0x9b5b8390#32], [0xc103f097#32, 0x9aa157d2#32], [0xc10dc7a9#32, 0x930b0662#32], [0xc116b7e5#32,
  0x8b35473c#32], [0xc11eea76#32, 0x833f8107#32], [0xc1217cc8#32, 0x809914b8#32]]

def ASIF_BLOOM1_GELU_TANH : List W := [0x10201000#32, 0x08960080#32, 0x00510c10#32, 0x085000a4#32,
  0x18001020#32, 0x4c828400#32, 0x09110c90#32, 0x89500066#32]

def ASIF_BLOOM2_GELU_TANH : List W := [0x88e34000#32, 0xc1040200#32, 0x92000021#32, 0x48144300#32,
  0x8a234088#32, 0x81040020#32, 0x52810060#32, 0x48040000#32]

def as_if_gelu_tanhf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sgn != 0) 0x80000000#32 x))
    <|
  cond (BitVec.ult ax 0x1000000#32)
      (cond (!(sgn != 0))
          (((ax >>> 1) + (ax &&& 1#32)))
        <|
      (0x80000000#32 ||| (ax >>> 1)))
    <|
  cond (BitVec.ult ax 0x33000000#32)
      ((fmul 0x3f000000#32 x))
    <|
  cond ((!(sgn != 0)) && (fle 0x40e00000#32 x))
      (x)
    <|
  cond ((sgn != 0) && (fle x (fneg 0x41400000#32)))
      (0x80000000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let s2pi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
    let c044 : DF := (DF.mk 0x3d372713#32 0x30d4801f#32)
    cond (BitVec.ult ax 0x39000000#32)
        (let x2 : DF := (asif_df_2prod x x)
        let q : DF := (asif_df_mul s2pi (DF.mk (fmul 0x3f000000#32 x2.hi) (fmul 0x3f000000#32 x2.lo)))
        let s : DF := (asif_df_2sum (fmul 0x3f000000#32 x) q.hi)
        (asif_mc_rto_add3 s.hi s.lo q.lo))
      <|
    let x2 : DF := (asif_df_2prod x x)
    let inner : DF := (asif_df_add_f (asif_df_mul c044 x2) 0x3f800000#32)
    let z : DF := (asif_df_mul s2pi (asif_df_mul_f inner x))
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk (fmul (fneg 0x40000000#32) z.hi) (fmul (fneg 0x40000000#32) z.lo)))
    let eu : DF := r2
    cond ((sgn != 0) && (BitVec.sle 55#32 k))
        (let inv : DF := (asif_df_div (DF.mk x 0x00000000#32) eu)
        (asif_mc_scale_df_pow2 inv (-k)))
      <|
    let sc : W := ((k + 127#32) <<< 23)
    let den : DF := (asif_df_add_f (DF.mk (fmul eu.hi sc) (fmul eu.lo sc)) 0x3f800000#32)
    let res : DF := (asif_df_div (DF.mk x 0x00000000#32) den)
    (fadd res.hi res.lo)
  cond (((((at1 ASIF_BLOOM1_GELU_TANH (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_GELU_TANH (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_GELU_TANH _hi) 0#32)) (some (at1 (at2 ASIF_HARD_GELU_TANH _hi) 1#32)) none) 52
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LOGCOSH : List (List W) := [[0x3e126b39#32, 0x3c26eba3#32], [0x3e18b199#32,
  0x3c357af7#32], [0x3e1f982f#32, 0x3c462fe3#32], [0x3e25c293#32, 0x3c55ba77#32], [0x3e28b13a#32,
  0x3c5d5299#32], [0x3e2b8925#32, 0x3c64cfd2#32], [0x3e2e32c1#32, 0x3c6bef96#32], [0x3e45f3a1#32,
  0x3c981f38#32], [0x3e5c2585#32, 0x3cbbdfb7#32], [0x3e62cbae#32, 0x3cc74d27#32], [0x3e7eb4b7#32,
  0x3cfad8f8#32], [0x3ed39415#32, 0x3daa1a89#32], [0xbe126b39#32, 0x3c26eba3#32], [0xbe18b199#32,
  0x3c357af7#32], [0xbe1f982f#32, 0x3c462fe3#32], [0xbe25c293#32, 0x3c55ba77#32], [0xbe28b13a#32,
  0x3c5d5299#32], [0xbe2b8925#32, 0x3c64cfd2#32], [0xbe2e32c1#32, 0x3c6bef96#32], [0xbe45f3a1#32,
  0x3c981f38#32], [0xbe5c2585#32, 0x3cbbdfb7#32], [0xbe62cbae#32, 0x3cc74d27#32], [0xbe7eb4b7#32,
  0x3cfad8f8#32], [0xbed39415#32, 0x3daa1a89#32]]

def ASIF_BLOOM1_LOGCOSH : List W := [0x00600000#32, 0x00810000#32, 0x53520000#32, 0x04000000#32,
  0x00600000#32, 0x00810000#32, 0x53520000#32, 0x04000000#32]

def ASIF_BLOOM2_LOGCOSH : List W := [0x00012018#32, 0x00000000#32, 0x00012002#32, 0x00100240#32,
  0x00012018#32, 0x00000000#32, 0x00012002#32, 0x00100240#32]

def as_if_logcoshf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x7f800000#32)
    <|
  cond (BitVec.ult ax 0x1a000000#32)
      (0x00000000#32)
    <|
  let a : W := ax
  cond (BitVec.ule 0x4c000000#32 ax)
      (a)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x20800000#32)
        (let e : W := ((ax >>> 23) - 127#32)
        let m : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
        let m2 : DF := (asif_df_2prod m m)
        let t : DF := (asif_df_2sum m2.lo (fneg 0x21800000#32))
        let t :=
          cond (!(feq t.lo 0x00000000#32))
            (let ut : W := t.hi
            let (ut, t) :=
              cond (((ut &&& 1#32) == 0#32) && ((ut &&& 0x7fffffff#32) != 0#32))
                (let ut := (cond ((flt 0x00000000#32 t.hi) == (flt 0x00000000#32 t.lo)) (ut + 1#32) (ut - 1#32))
                let t := { t with hi := ut }
                (ut, t))
                ((ut, t))
            t)
            (t)
        (asif_mc_scale_df_pow2 (DF.mk m2.hi t.hi) ((2#32 * e) - 1#32)))
      <|
    cond (BitVec.ult ax 0x39000000#32)
        (let e : W := ((ax >>> 23) - 127#32)
        let m : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
        let m2 : DF := (asif_df_2prod m m)
        let corr : W := (cond (BitVec.ule 0x32800000#32 ax) (fmul (fmul (fneg 0x3e2aaaab#32) (fmul a a)) m2.hi) (fneg 0x21800000#32))
        let y : W := (asif_mc_rto_add3 m2.hi m2.lo corr)
        (y + (((2#32 * e) - 1#32) <<< 23)))
      <|
    cond (BitVec.ule ax 0x3e000000#32)
        (let x2 : DF := (asif_df_2prod a a)
        let t : W := x2.hi
        let tail : W := (fmaf t 0x39957817#32 0xba419ece#32)
        let tail := (fmaf t tail 0x3b0f52ea#32)
        let tail := (fmaf t tail 0xbbdd0dd1#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3cb60b61#32 0xb013e93f#32) (fmul t tail))
        let p := (asif_df_add (DF.mk 0xbdaaaaab#32 0x312aaaab#32) (asif_df_mul p x2))
        let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul p x2))
        let r : DF := (asif_df_mul x2 p)
        (fadd r.hi r.lo))
      <|
    let neg_ln2 : DF := (DF.mk 0xbf317218#32 0x3102e308#32)
    cond (BitVec.ule 0x41900000#32 ax)
        (let r : DF := (asif_df_add (DF.mk a 0x00000000#32) neg_ln2)
        (fadd r.hi r.lo))
      <|
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk (fmul (fneg 0x40000000#32) a) 0x00000000#32))
    let eu : DF := r2
    let sc : W := ((k + 127#32) <<< 23)
    let lp : DF := (asif_lgamma_log1p_df (DF.mk (fmul eu.hi sc) (fmul eu.lo sc)))
    let r : DF := (asif_df_add (asif_df_add (DF.mk a 0x00000000#32) neg_ln2) lp)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_LOGCOSH (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_LOGCOSH (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOGCOSH _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOGCOSH _hi) 1#32)) none) 24
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def asif_rsqrt_df_pos (y : DF) : DF :=
  let r0 : W := (fdiv 0x3f800000#32 (sqrtf y.hi))
  let r : DF := (DF.mk r0 0x00000000#32)
  let r := loop (fun k r =>
      let it : W := BitVec.ofNat 32 k
      let r2 : DF := (asif_df_mul r r)
      let yr2 : DF := (asif_df_mul y r2)
      let diff : DF := (asif_df_add_f (DF.mk (fneg yr2.hi) (fneg yr2.lo)) 0x3f800000#32)
      let step : DF := (asif_df_mul r (DF.mk (fmul 0x3f000000#32 diff.hi) (fmul 0x3f000000#32 diff.lo)))
      let r := (asif_df_add r step)
      r
    ) 2 r
  r

def ASIF_DAWSN_M0 : List (List W) := [[0x3f800000#32, 0x00000000#32], [0xbf2aaaab#32,
  0x32aaaaab#32], [0x3e888889#32, 0xb26eeeef#32], [0xbd9c09c1#32, 0x3147ec7f#32], [0x3c8ab356#32,
  0xaf7fbaa6#32], [0xbb49bf09#32, 0x2ee8a0f7#32], [0x39f84d94#32, 0x2d3a4d95#32], [0xb8846da4#32,
  0xac6be51c#32], [0x36f946db#32, 0x29e17ca7#32], [0xb551ead4#32, 0x28e46d33#32], [0x339fefde#32,
  0x268b8a5d#32], [0xb1de8562#32, 0x2556949e#32], [0x300e69d8#32, 0x22541152#32], [0xae28c94c#32,
  0x20b1bcd9#32], [0x2c3a3f39#32, 0x1f912d02#32], [0xaa404143#32, 0x9dc76844#32], [0x283a6dd5#32,
  0x9b84741b#32], [0xa62a730c#32, 0x19b39d5b#32], [0x24136a6b#32, 0x96766a3b#32], [0xa1f1e9b6#32,
  0x93e1c7d4#32], [0x1fbccf62#32, 0x1344db4d#32]]

def ASIF_DAWSN_P1 : List (List W) := [[0x3eb8080d#32, 0xb10393ba#32], [0xbe841c2d#32,
  0xb20cdeba#32], [0x3dbca509#32, 0x30bb50c6#32], [0x3d843543#32, 0x3134f600#32], [0xbdd20120#32,
  0x3173bae3#32], [0x3d3c3d5d#32, 0xb0a7cf71#32], [0x3bf1924c#32, 0x2d407944#32], [0xbc89c312#32,
  0x2ff93ede#32], [0x3bb4b0dc#32, 0x2ed186bd#32], [0x3ad0bfa9#32, 0x2ded4802#32], [0xbad99fa6#32,
  0xada1af28#32], [0x397a2992#32, 0xab53c90c#32], [0x39599004#32, 0x2c579436#32], [0xb8c0fd95#32,
  0x2c6c598d#32], [0xb6fec35e#32, 0xaa21af28#32], [0x375a128b#32, 0xaab45ce4#32], [0xb523286c#32,
  0x28579436#32], [0xb50f5111#32, 0x2892ecbc#32], [0xb4ca1af3#32, 0x287286bd#32]]

def ASIF_DAWSN_P2 : List (List W) := [[0x3e3ffb99#32, 0xb195a662#32], [0xbd9fcd5c#32,
  0xb08e0d2f#32], [0x3d16ee6f#32, 0xaf0812c2#32], [0xbc986e5e#32, 0xb02c29ca#32], [0x3c086071#32,
  0x2f928d98#32], [0xbb0b8da8#32, 0x2cb88497#32], [0xba406359#32, 0xada52264#32], [0x3a9ec2e3#32,
  0xae146c9d#32], [0xba341f45#32, 0x2dc0dce4#32], [0x3932125e#32, 0x2be1f0e0#32], [0x3826cf80#32,
  0x2b1e86a6#32], [0xb858bc4e#32, 0x2b6b5184#32], [0x37983333#32, 0x2b63fba8#32], [0xb371dfd1#32,
  0xa6aabc72#32], [0xb62dcc45#32, 0x29bbd1e0#32], [0x3582ddcb#32, 0x28be15b9#32], [0xb203387e#32,
  0x24b674d3#32], [0xb3cee131#32, 0xa6a1f400#32], [0x32cbe294#32, 0xa61e79bc#32]]

def ASIF_DAWSN_P3 : List (List W) := [[0x3df0ba78#32, 0x312d4fe6#32], [0xbce97e74#32,
  0x2f9c2715#32], [0x3bea7d66#32, 0xae2d6331#32], [0xbaf51cd1#32, 0xae1cd23f#32], [0x3a06687c#32,
  0x2c7a0566#32], [0xb91c7f2d#32, 0x2b78c836#32], [0x38440def#32, 0x2b425571#32], [0xb7846de3#32,
  0x2adf7afb#32], [0x36bb451d#32, 0xaa31d31d#32], [0xb600b445#32, 0x29ff7efe#32], [0x3516cf31#32,
  0x28a708bb#32], [0xb3d2f054#32, 0x26d566d7#32], [0xb2bb9d04#32, 0xa4cd6cae#32], [0x32ffad47#32,
  0x266712cc#32], [0xb286ccf4#32, 0xa5c24a79#32], [0x31b769ba#32, 0xa5326c80#32], [0xb05a0df7#32,
  0xa307e27c#32], [0xafc77149#32, 0xa1aff938#32], [0x2f4c1329#32, 0xa25ce206#32]]

def ASIF_DAWSN_P4 : List (List W) := [[0x3d9c6409#32, 0xb126fe61#32], [0xbc416b97#32,
  0xafdaabe7#32], [0x3af2442f#32, 0xae7ad3ab#32], [0xb999bd42#32, 0x2c49b33e#32], [0x3845d46a#32,
  0x2b6c912e#32], [0xb70121e7#32, 0xa9894ad7#32], [0x35ab27da#32, 0x2922f6cd#32], [0xb4668207#32,
  0x2746fe28#32], [0x331dde94#32, 0x26fbfec2#32], [0xb1dc2573#32, 0xa4529677#32], [0x309c6b7f#32,
  0xa40c1baa#32], [0xaf6387cc#32, 0xa2dcf5d2#32], [0x2e2a57bf#32, 0xa12c5997#32], [0xacfc38e4#32,
  0xa06b80f6#32], [0x2bb68a09#32, 0x1e611c1d#32], [0xaaab6977#32, 0x9df90bbd#32], [0x29b17e5b#32,
  0x1b7c6144#32], [0xa8995d9f#32, 0x1c366b3d#32], [0x278350bd#32, 0x1b5aee99#32]]

def asif_dawsn_eval_df_poly (c : List (List W)) (deg : W) (t : DF) : DF :=
  let pf : W := (at1 (at2 c deg) 0#32)
  let pf := loop (fun k pf =>
      let i : W := (deg - 1#32) - BitVec.ofNat 32 k
      let pf := (fmaf pf t.hi (at1 (at2 c i) 0#32))
      pf
    ) (stepsTo 10#32 (deg - 1#32)) pf
  let p : DF := (DF.mk pf 0x00000000#32)
  let p := loop (fun k p =>
      let i : W := 9#32 - BitVec.ofNat 32 k
      let p := (asif_df_add (asif_df_mul p t) (DF.mk (at1 (at2 c i) 0#32) (at1 (at2 c i) 1#32)))
      p
    ) 10 p
  p

def ASIF_HARD_DAWSN : List (List W) := [[0x399285ff#32, 0x399285ff#32], [0x39d352c7#32,
  0x39d352c5#32], [0x3a59099d#32, 0x3a590997#32], [0x3a88b9a0#32, 0x3a88b999#32], [0x3b50b93e#32,
  0x3b50b8e1#32], [0x3d63612a#32, 0x3d62e9b9#32], [0x3da0bfd4#32, 0x3da01739#32], [0x3f365150#32,
  0x3f038d35#32], [0x3f9912c7#32, 0x3f021709#32], [0x40a8eba0#32, 0x3dc5ac1d#32], [0x411e78d5#32,
  0x3d4fd85c#32], [0x417f799e#32, 0x3d00841b#32], [0x42b5df40#32, 0x3bb42e77#32], [0x4405fa2c#32,
  0x3a74944d#32], [0x4618e832#32, 0x38564cd9#32], [0xb99285ff#32, 0xb99285ff#32], [0xb9d352c7#32,
  0xb9d352c5#32], [0xba59099d#32, 0xba590997#32], [0xba88b9a0#32, 0xba88b999#32], [0xbb50b93e#32,
  0xbb50b8e1#32], [0xbd63612a#32, 0xbd62e9b9#32], [0xbda0bfd4#32, 0xbda01739#32], [0xbf365150#32,
  0xbf038d35#32], [0xbf9912c7#32, 0xbf021709#32], [0xc0a8eba0#32, 0xbdc5ac1d#32], [0xc11e78d5#32,
  0xbd4fd85c#32], [0xc17f799e#32, 0xbd00841b#32], [0xc2b5df40#32, 0xbbb42e77#32], [0xc405fa2c#32,
  0xba74944d#32], [0xc618e832#32, 0xb8564cd9#32]]

def ASIF_BLOOM1_DAWSN : List W := [0x00002000#32, 0x0e406020#32, 0x01000004#32, 0x08800808#32,
  0x00002000#32, 0x0e406020#32, 0x01000004#32, 0x08800808#32]

def ASIF_BLOOM2_DAWSN : List W := [0x00480100#32, 0x50010500#32, 0x80a00400#32, 0x30000000#32,
  0x00480100#32, 0x50010500#32, 0x80a00400#32, 0x30000000#32]

def as_if_dawsnf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond (ax == 0x7f800000#32)
      (sgn)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (x)
    <|
  let a : W := ax
  cond (BitVec.ule 0x46800000#32 ax)
      (cond (BitVec.ult ax 0x7e000000#32)
          ((sgn ||| (asif_mc_dawson_tail ax (fdiv 0x3f000000#32 a))))
        <|
      let e : W := ((ax >>> 23) - 127#32)
      let m : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
      let mag : W := (asif_mc_scale_df_pow2 (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk m 0x00000000#32)) ((-e) - 1#32))
      (sgn ||| mag))
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let res : DF := default
    let res :=
      cond (fle a 0x3fa00000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let res := (asif_df_mul_f (asif_dawsn_eval_df_poly ASIF_DAWSN_M0 20#32 a2) a)
        res)
        (let res :=
          cond (flt a 0x40100000#32)
            (let res := (asif_dawsn_eval_df_poly ASIF_DAWSN_P1 18#32 (DF.mk (fsub a 0x3fe00000#32) 0x00000000#32))
            res)
            (let res :=
              cond (flt a 0x40600000#32)
                (let res := (asif_dawsn_eval_df_poly ASIF_DAWSN_P2 18#32 (DF.mk (fsub a 0x40380000#32) 0x00000000#32))
                res)
                (let res :=
                  cond (flt a 0x40a80000#32)
                    (let res := (asif_dawsn_eval_df_poly ASIF_DAWSN_P3 18#32 (DF.mk (fsub a 0x408c0000#32) 0x00000000#32))
                    res)
                    (let res :=
                      cond (flt a 0x41000000#32)
                        (let res := (asif_dawsn_eval_df_poly ASIF_DAWSN_P4 18#32 (DF.mk (fsub a 0x40d40000#32) 0x00000000#32))
                        res)
                        (let a2 : DF := (asif_df_2prod a a)
                        let w : DF := (asif_df_div (DF.mk 0x3f000000#32 0x00000000#32) a2)
                        let term : DF := (DF.mk 0x3f800000#32 0x00000000#32)
                        let sum : DF := term
                        let (term, sum) := loop (fun k (term, sum) =>
                            let k : W := 1#32 + BitVec.ofNat 32 k
                            let term := (asif_df_mul_f (asif_df_mul term w) (ofInt ((2#32 * k) - 1#32)))
                            let sum := (asif_df_add sum term)
                            (term, sum)
                          ) 15 (term, sum)
                        let res := (asif_df_div sum (DF.mk (fmul 0x40000000#32 a) 0x00000000#32))
                        res)
                    res)
                res)
            res)
        res)
    (sgn ||| (fadd res.hi res.lo))
  cond (((((at1 ASIF_BLOOM1_DAWSN (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_DAWSN (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_DAWSN _hi) 0#32)) (some (at1 (at2 ASIF_HARD_DAWSN _hi) 1#32)) none) 30
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_RSQRT1P : List (List W) := [[0x3923d4ea#32, 0x3f7ffae1#32], [0x39f84e92#32,
  0x3f7ff07d#32], [0x3cb47c5a#32, 0x3f7d39c5#32], [0x3dac1f09#32, 0x3f75e053#32], [0x5037f408#32,
  0x3716ffef#32], [0x54a72f00#32, 0x34e00003#32], [0x557dbbac#32, 0x3480920d#32], [0xbaba7901#32,
  0x3f801755#32], [0xbd823d3b#32, 0x3f844665#32], [0xbda16241#32, 0x3f855cc1#32]]

def ASIF_BLOOM1_RSQRT1P : List W := [0x00000008#32, 0x00800080#32, 0x00000040#32, 0x00008000#32,
  0x28000400#32, 0x00000020#32, 0x08000000#32, 0x00000000#32]

def ASIF_BLOOM2_RSQRT1P : List W := [0x00000000#32, 0x00001004#32, 0x00000000#32, 0x00020000#32,
  0x00110000#32, 0x00040000#32, 0x02200102#32, 0x00000000#32]

def as_if_rsqrt1pf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond ((sgn != 0) && (BitVec.ult 0x3f800000#32 ax))
      (0x7fc00000#32)
    <|
  cond (ux == 0xbf800000#32)
      (0x7f800000#32)
    <|
  cond (ux == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x33000000#32)
      (0x3f800000#32)
    <|
  cond ((!(sgn != 0)) && (BitVec.ule 0x5c000000#32 ax))
      ((as_if_rsqrtf_cr x))
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x38000000#32)
        (let x2 : DF := (asif_df_2prod x x)
        let c : DF := (asif_df_2sum 0x3ec00000#32 (fmul (fneg 0x3ea00000#32) x))
        let tail : DF := (asif_df_mul x2 c)
        let s1 : DF := (asif_df_2sum 0x3f800000#32 (fmul (fneg 0x3f000000#32) x))
        let s2 : DF := (asif_df_2sum s1.lo tail.hi)
        (asif_mc_rto_add3 s1.hi s2.hi (fadd s2.lo tail.lo)))
      <|
    let y : DF := (asif_df_2sum 0x3f800000#32 x)
    let r : DF := (asif_rsqrt_df_pos y)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_RSQRT1P (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_RSQRT1P (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_RSQRT1P _hi) 0#32)) (some (at1 (at2 ASIF_HARD_RSQRT1P _hi) 1#32)) none) 10
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SQRT1PM1 : List (List W) := [[0x397299a0#32, 0x38f29609#32], [0x397ff3ff#32,
  0x38ffefff#32], [0x3b0eed6b#32, 0x3a8ed97d#32], [0x3b90d5cf#32, 0x3b10aced#32], [0x3c9f6821#32,
  0x3c1ea385#32], [0x416fffff#32, 0x403fffff#32], [0x427bffff#32, 0x40dfffff#32], [0x437effff#32,
  0x416fffff#32], [0x447fbfff#32, 0x41f7ffff#32], [0x457fefff#32, 0x427bffff#32], [0x467ffbff#32,
  0x42fdffff#32], [0x477ffeff#32, 0x437effff#32], [0x487fffbf#32, 0x43ff7fff#32], [0x497fffef#32,
  0x447fbfff#32], [0x4a7ffffb#32, 0x44ffdfff#32], [0x4b7ffffe#32, 0x457fefff#32], [0x4c0fffff#32,
  0x45bff7ff#32], [0x4d60ffff#32, 0x466ffbff#32], [0x4e780fff#32, 0x46fbfdff#32], [0x4f7e00ff#32,
  0x477efeff#32], [0x507f800f#32, 0x47ffbf7f#32], [0x517fe000#32, 0x487fefbf#32], [0x51a1f6ff#32,
  0x488ffbdf#32], [0x5281fffb#32, 0x4900feef#32], [0x54705e84#32, 0x49f80fb7#32], [0x54d461f1#32,
  0x4a24e0eb#32], [0x55b0c6c3#32, 0x4a966c89#32], [0x593951fc#32, 0x4c59cfd3#32], [0x5b472b06#32,
  0x4d61cd95#32], [0x5b8872da#32, 0x4d842825#32], [0x5c25c5b5#32, 0x4dce010f#32], [0x5d17e058#32,
  0x4e452e55#32], [0x5d35bb4b#32, 0x4e57b14d#32], [0x5dffe178#32, 0x4eb4fa27#32], [0x606a3736#32,
  0x4ff4dd9f#32], [0x67042c81#32, 0x5337f26f#32], [0x69c8ba2e#32, 0x54a04a67#32], [0x6aa3f60b#32,
  0x5510de75#32], [0x6bcdaeb2#32, 0x55a241cd#32], [0x6c3b8bcc#32, 0x55db1daf#32], [0x6c925859#32,
  0x5608dd93#32], [0x6dfc114a#32, 0x56b39fa5#32], [0x707fffff#32, 0x57ffffff#32], [0x717fffff#32,
  0x587fffff#32], [0x727fffff#32, 0x58ffffff#32], [0x737fffff#32, 0x597fffff#32], [0x747fffff#32,
  0x59ffffff#32], [0x757fffff#32, 0x5a7fffff#32], [0x767fffff#32, 0x5affffff#32], [0x777fffff#32,
  0x5b7fffff#32], [0x787fffff#32, 0x5bffffff#32], [0x797fffff#32, 0x5c7fffff#32], [0x7a7fffff#32,
  0x5cffffff#32], [0x7b7fffff#32, 0x5d7fffff#32], [0x7c7fffff#32, 0x5dffffff#32], [0x7d7fffff#32,
  0x5e7fffff#32], [0x7e7fffff#32, 0x5effffff#32], [0xbaa225b1#32, 0xba223289#32], [0xbd227514#32,
  0xbca419d9#32]]

def ASIF_BLOOM1_SQRT1PM1 : List W := [0xa2085211#32, 0x00040260#32, 0xc9200030#32, 0x009340c1#32,
  0x00152102#32, 0x24030490#32, 0x08078005#32, 0x8060ac0a#32]

def ASIF_BLOOM2_SQRT1PM1 : List W := [0x09020802#32, 0x020e4984#32, 0x0a201005#32, 0x80251100#32,
  0x12e0022e#32, 0x000c2000#32, 0x05880201#32, 0x40004c50#32]

def as_if_sqrt1pm1f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      (x)
    <|
  cond ((sgn != 0) && (BitVec.ult 0x3f800000#32 ax))
      (0x7fc00000#32)
    <|
  cond (ux == 0xbf800000#32)
      ((fneg 0x3f800000#32))
    <|
  cond (ux == 0x7f800000#32)
      (x)
    <|
  cond (BitVec.ult ax 0x1000000#32)
      (cond (!(sgn != 0))
          ((ax >>> 1))
        <|
      (0x80000000#32 ||| ((ax >>> 1) + (ax &&& 1#32))))
    <|
  cond (BitVec.ult ax 0x33000000#32)
      ((fmul 0x3f000000#32 x))
    <|
  cond ((!(sgn != 0)) && (BitVec.ule 0x7e800000#32 ax))
      ((sqrtf x))
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x38000000#32)
        (let x2 : DF := (asif_df_2prod x x)
        let c : DF := (asif_df_2sum (fneg 0x3e000000#32) (fmaf (fmul (fneg 0x3d200000#32) x) x (fmul 0x3d800000#32 x)))
        let q : DF := (asif_df_mul x2 c)
        let s : DF := (asif_df_2sum (fmul 0x3f000000#32 x) q.hi)
        (asif_mc_rto_add3 s.hi s.lo q.lo))
      <|
    let y : DF := (asif_df_2sum 0x3f800000#32 x)
    let sy : DF := (asif_sqrt_df2 y)
    cond ((!(sgn != 0)) && (fle 0x41800000#32 x))
        (let r : DF := (asif_df_add_f sy (fneg 0x3f800000#32))
        (fadd r.hi r.lo))
      <|
    let den : DF := (asif_df_add_f sy 0x3f800000#32)
    let r : DF := (asif_df_div (DF.mk x 0x00000000#32) den)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_SQRT1PM1 (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SQRT1PM1 (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_SQRT1PM1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SQRT1PM1 _hi) 1#32)) none) 59
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_HYPOT1 : List (List W) := [[0x3a1cc471#32, 0x3f800001#32], [0xba1cc471#32,
  0x3f800001#32]]

def ASIF_BLOOM1_HYPOT1 : List W := [0x00000000#32, 0x02000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x02000000#32, 0x00000000#32, 0x00000000#32]

def ASIF_BLOOM2_HYPOT1 : List W := [0x00000020#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000020#32, 0x00000000#32, 0x00000000#32, 0x00000000#32]

def as_if_hypot1f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x7f800000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  let a : W := ax
  cond (BitVec.ule 0x45800000#32 ax)
      (a)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a2 : DF := (asif_df_2prod a a)
    let rad : DF := (asif_df_add_f a2 0x3f800000#32)
    let r : DF := (asif_sqrt_df2 rad)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_HYPOT1 (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_HYPOT1 (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_HYPOT1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_HYPOT1 _hi) 1#32)) none) 2
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def asif_atan_pos_df (fx : W) : DF :=
  let recip : W := 0#32
  let t : DF := default
  let (recip, t) :=
    cond (flt 0x3f800000#32 fx)
      (let recip := 1#32
      let t := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
      (recip, t))
      (let t := (DF.mk fx 0x00000000#32)
      (recip, t))
  let k : W := (toInt (rintf (fmul t.hi 0x41000000#32)))
  let k :=
    cond (BitVec.slt k 0#32)
      (let k := 0#32
      k)
      (k)
  let k :=
    cond (BitVec.slt 8#32 k)
      (let k := 8#32
      k)
      (k)
  let ck : W := (fmul (ofInt k) 0x3e000000#32)
  let u : DF := (cond (k == 0#32) t (asif_df_div (asif_df_add_f t (fneg ck)) (asif_df_add_f (asif_df_mul_f t ck) 0x3f800000#32)))
  let u2 : DF := (asif_df_mul u u)
  let u2h : W := u2.hi
  let pt : W := (fmaf u2h 0x3d9d89d9#32 0xbdba2e8c#32)
  let pt := (fmaf u2h pt 0x3de38e39#32)
  let p : DF := (asif_df_add_f (DF.mk 0xbe124925#32 0x31db6db7#32) (fmul u2h pt))
  let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul p u2))
  let p := (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p u2))
  let at_u : DF := (asif_df_add u (asif_df_mul (asif_df_mul u u2) p))
  let at_t : DF := (cond (k == 0#32) at_u (asif_df_add (DF.mk (at1 ASIF_ATAN8_HI k) (at1 ASIF_ATAN8_LO k)) at_u))
  cond (recip != 0)
      (let pi2 : DF := (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)
      (asif_df_add pi2 (DF.mk (fneg at_t.hi) (fneg at_t.lo))))
    <|
  at_t

def ASIF_HARD_LOG1P_DIV_X : List (List W) := [[0x3fd0f05b#32, 0x3f17cab3#32], [0x41f35902#32,
  0x3de81acb#32], [0x4558b7ae#32, 0x3b1a1075#32], [0x461afeb4#32, 0x3a73302b#32], [0x48a05f6b#32,
  0x38223594#32], [0x4ab12092#32, 0x36341283#32], [0x4b0487d6#32, 0x35f6e54f#32], [0x4d4677ff#32,
  0x33c5a556#32], [0x4e23e08f#32, 0x32fe4bf7#32], [0x4feef823#32, 0x31437131#32], [0x50db7e1a#32,
  0x3060ed2b#32], [0x521bc6bc#32, 0x2f29e0ed#32], [0x53d675ac#32, 0x2d86d97b#32], [0x5c1805a2#32,
  0x2585a4ef#32], [0x5d048d1a#32, 0x249e19dd#32], [0x5d59e5ea#32, 0x2442afe5#32], [0x60ddda58#32,
  0x20d5b1e7#32], [0x632b6a4f#32, 0x1e93de31#32], [0x6374f655#32, 0x1e506fe7#32], [0x66562c25#32,
  0x1b80d283#32], [0x67f6f04f#32, 0x19e8abcd#32], [0x69fbc833#32, 0x17ef8cf0#32], [0x6c8a7178#32,
  0x1566fffb#32], [0x6ebcf020#32, 0x13319eb5#32], [0x704bc71e#32, 0x11aa1985#32], [0x72305d9f#32,
  0x0fcc2adf#32], [0x73ab115a#32, 0x0e589f75#32], [0x740fdc7e#32, 0x0e01b859#32], [0x77b58487#32,
  0x0a5bf5d7#32], [0x7927e68d#32, 0x08f3e721#32], [0x7d534040#32, 0x04cfd92b#32], [0x7d6aacdb#32,
  0x04bb54cc#32], [0xb8de3bfb#32, 0x3f8001bd#32], [0xb9b045e2#32, 0x3f800583#32], [0xbe6a511b#32,
  0x3f915961#32], [0xbe71d9f6#32, 0x3f920447#32], [0xbe77b71e#32, 0x3f928ac6#32], [0xbead2953#32,
  0x3f9c3b55#32], [0xbf6b5b58#32, 0x402f45af#32]]

def ASIF_BLOOM1_LOG1P_DIV_X : List W := [0x04004880#32, 0x02284012#32, 0x08002020#32, 0x1100c000#32,
  0x00002000#32, 0x0800c101#32, 0x04084231#32, 0x52001042#32]

def ASIF_BLOOM2_LOG1P_DIV_X : List W := [0x12505018#32, 0x40000020#32, 0x00cc2212#32, 0x00110848#32,
  0x0008020a#32, 0x08020010#32, 0x00002102#32, 0x8022a010#32]

def as_if_log1p_div_xf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond ((sgn != 0) && (BitVec.ult 0x3f800000#32 ax))
      (0x7fc00000#32)
    <|
  cond (ux == 0xbf800000#32)
      (0x7f800000#32)
    <|
  cond (ux == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x33000000#32)
      (0x3f800000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ult ax 0x38800000#32)
        (let x2 : DF := (asif_df_2prod x x)
        let c : DF := (asif_df_add_f (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (fmul (fneg 0x3e800000#32) x))
        let tail : DF := (asif_df_mul x2 c)
        let s1 : DF := (asif_df_2sum 0x3f800000#32 (fmul (fneg 0x3f000000#32) x))
        let s2 : DF := (asif_df_2sum s1.lo tail.hi)
        (asif_mc_rto_add3 s1.hi s2.hi (fadd s2.lo tail.lo)))
      <|
    cond (BitVec.ule ax 0x3e800000#32)
        (let den : DF := (asif_df_2sum 0x40000000#32 x)
        let inv : DF := (asif_df_div (DF.mk 0x40000000#32 0x00000000#32) den)
        let u : DF := (asif_df_div (DF.mk x 0x00000000#32) den)
        let u2 : DF := (asif_df_mul u u)
        let t : W := u2.hi
        let tail : W := (fmaf t 0x3d9d89d9#32 0x3dba2e8c#32)
        let tail := (fmaf t tail 0x3de38e39#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3e124925#32 0xb1db6db7#32) (fmul t tail))
        let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul p u2))
        let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p u2))
        let p := (asif_df_add_f (asif_df_mul p u2) 0x3f800000#32)
        let r : DF := (asif_df_mul inv p)
        (fadd r.hi r.lo))
      <|
    cond ((!(sgn != 0)) && (BitVec.ule 0x5c000000#32 ax))
        (let e : W := ((ax >>> 23) - 127#32)
        let m : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
        let lx : DF := (asif_log_df (DF.mk m 0x00000000#32) e)
        let q : DF := (asif_df_div lx (DF.mk m 0x00000000#32))
        (asif_mc_scale_df_pow2 q (-e)))
      <|
    let y : DF := (asif_df_2sum 0x3f800000#32 x)
    let ly : DF := (asif_lgamma_log_df_pos y)
    let r : DF := (asif_df_div ly (DF.mk x 0x00000000#32))
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_LOG1P_DIV_X (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_LOG1P_DIV_X (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOG1P_DIV_X _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOG1P_DIV_X _hi) 1#32)) none) 39
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_TANH_OVER_X : List (List W) := [[0x399cc471#32, 0x3f7fffff#32], [0x3a4f623c#32,
  0x3f7ffffd#32], [0x3afaf34c#32, 0x3f7fffeb#32], [0x3b5cd5d5#32, 0x3f7fffc1#32], [0x3ee09fb8#32,
  0x3f70bfa9#32], [0x3f0f0fba#32, 0x3f684e67#32], [0xb99cc471#32, 0x3f7fffff#32], [0xba4f623c#32,
  0x3f7ffffd#32], [0xbafaf34c#32, 0x3f7fffeb#32], [0xbb5cd5d5#32, 0x3f7fffc1#32], [0xbee09fb8#32,
  0x3f70bfa9#32], [0xbf0f0fba#32, 0x3f684e67#32]]

def ASIF_BLOOM1_TANH_OVER_X : List W := [0x00020020#32, 0x00000000#32, 0x00080000#32, 0x02000011#32,
  0x00020020#32, 0x00000000#32, 0x00080000#32, 0x02000011#32]

def ASIF_BLOOM2_TANH_OVER_X : List W := [0x00000010#32, 0x08000000#32, 0x08018000#32, 0x20000000#32,
  0x00000010#32, 0x08000000#32, 0x08018000#32, 0x20000000#32]

def as_if_tanh_over_xf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  let a : W := ax
  cond (BitVec.ule 0x41a00000#32 ax)
      (cond (BitVec.ult ax 0x7e800000#32)
          ((fdiv 0x3f800000#32 a))
        <|
      let e : W := ((ax >>> 23) - 127#32)
      let m : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
      (asif_mc_scale_df_pow2 (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk m 0x00000000#32)) (-e)))
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (fle a 0x3e800000#32)
        (let x2 : DF := (asif_df_2prod a a)
        let t : W := x2.hi
        let tf : W := (fmaf t (fdiv (fneg 0x4962f210#32) 0x4e183bbc#32) (fdiv 0x46aaa800#32 0x4ab99466#32))
        let tf := (fmaf t tf (fdiv (fneg 0x44acc000#32) 0x48184540#32))
        let tf := (fmaf t tf (fdiv 0x42780000#32 0x45313000#32))
        let p : DF := (asif_df_add_f (DF.mk 0xbd5d0dd1#32 0x300bc8bc#32) (fmul t tf))
        let p := (asif_df_add (DF.mk 0x3e088889#32 0xb1eeeeef#32) (asif_df_mul p x2))
        let p := (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p x2))
        let r : DF := (asif_df_add_f (asif_df_mul p x2) 0x3f800000#32)
        (fadd r.hi r.lo))
      <|
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk (fmul (fneg 0x40000000#32) a) 0x00000000#32))
    let em : DF := r2
    let sc : W := ((k + 127#32) <<< 23)
    let e2 : DF := (DF.mk (fmul em.hi sc) (fmul em.lo sc))
    let num : DF := (asif_df_add_f (DF.mk (fneg e2.hi) (fneg e2.lo)) 0x3f800000#32)
    let den : DF := (asif_df_mul_f (asif_df_add_f e2 0x3f800000#32) a)
    let r : DF := (asif_df_div num den)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_TANH_OVER_X (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_TANH_OVER_X (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_TANH_OVER_X _hi) 0#32)) (some (at1 (at2 ASIF_HARD_TANH_OVER_X _hi) 1#32)) none) 12
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_ATAN_OVER_X : List (List W) := [[0x399cc471#32, 0x3f7fffff#32], [0x3d44094b#32,
  0x3f7fce07#32], [0x401114d0#32, 0x3f0278f3#32], [0x40f3535d#32, 0x3e41ecf9#32], [0x4465c346#32,
  0x3adfddd5#32], [0x504d0578#32, 0x2efb0e59#32], [0xb99cc471#32, 0x3f7fffff#32], [0xbd44094b#32,
  0x3f7fce07#32], [0xc01114d0#32, 0x3f0278f3#32], [0xc0f3535d#32, 0x3e41ecf9#32], [0xc465c346#32,
  0x3adfddd5#32], [0xd04d0578#32, 0x2efb0e59#32]]

def ASIF_BLOOM1_ATAN_OVER_X : List W := [0x00000800#32, 0x02800200#32, 0x00002000#32, 0x00000001#32,
  0x00000800#32, 0x02800200#32, 0x00002000#32, 0x00000001#32]

def ASIF_BLOOM2_ATAN_OVER_X : List W := [0x00000002#32, 0x00080000#32, 0x00010200#32, 0x10001000#32,
  0x00000002#32, 0x00080000#32, 0x00010200#32, 0x10001000#32]

def as_if_atan_over_xf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  let a : W := ax
  let pi2 : DF := (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    cond (BitVec.ule 0x5c000000#32 ax)
        (let e : W := ((ax >>> 23) - 127#32)
        let m : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
        (asif_mc_scale_df_pow2 (asif_df_div pi2 (DF.mk m 0x00000000#32)) (-e)))
      <|
    cond (BitVec.ule 0x4c000000#32 ax)
        (let «at» : DF := (asif_df_add_f pi2 (fdiv (fneg 0x3f800000#32) a))
        let r : DF := (asif_df_div «at» (DF.mk a 0x00000000#32))
        (fadd r.hi r.lo))
      <|
    cond (fle a 0x3e000000#32)
        (let x2 : DF := (asif_df_2prod a a)
        let t : W := x2.hi
        let pt : W := (fmaf t 0x3d9d89d9#32 0xbdba2e8c#32)
        let pt := (fmaf t pt 0x3de38e39#32)
        let p : DF := (asif_df_add_f (DF.mk 0xbe124925#32 0x31db6db7#32) (fmul t pt))
        let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul p x2))
        let p := (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p x2))
        let r : DF := (asif_df_add_f (asif_df_mul p x2) 0x3f800000#32)
        (fadd r.hi r.lo))
      <|
    let «at» : DF := (asif_atan_pos_df a)
    let r : DF := (asif_df_div «at» (DF.mk a 0x00000000#32))
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_ATAN_OVER_X (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_ATAN_OVER_X (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_ATAN_OVER_X _hi) 0#32)) (some (at1 (at2 ASIF_HARD_ATAN_OVER_X _hi) 1#32)) none) 12
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SINH_OVER_X : List (List W) := [[0x3c6e3123#32, 0x3f800127#32], [0x3d97540a#32,
  0x3f801dd3#32], [0x413dc5f0#32, 0x45ba8cdd#32], [0x41df74a2#32, 0x50b432bd#32], [0x424e81a6#32,
  0x615d89c0#32], [0x42611e7f#32, 0x64a692dd#32], [0x4282b41d#32, 0x6b187c98#32], [0x42a8d7fd#32,
  0x78a85d45#32], [0xbc6e3123#32, 0x3f800127#32], [0xbd97540a#32, 0x3f801dd3#32], [0xc13dc5f0#32,
  0x45ba8cdd#32], [0xc1df74a2#32, 0x50b432bd#32], [0xc24e81a6#32, 0x615d89c0#32], [0xc2611e7f#32,
  0x64a692dd#32], [0xc282b41d#32, 0x6b187c98#32], [0xc2a8d7fd#32, 0x78a85d45#32]]

def ASIF_BLOOM1_SINH_OVER_X : List W := [0x00000020#32, 0x08100000#32, 0x08400004#32, 0x00140000#32,
  0x00000020#32, 0x08100000#32, 0x08400004#32, 0x00140000#32]

def ASIF_BLOOM2_SINH_OVER_X : List W := [0x00200000#32, 0x00000000#32, 0x04402000#32, 0x60000440#32,
  0x00200000#32, 0x00000000#32, 0x04402000#32, 0x60000440#32]

def as_if_sinh_over_xf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x7f800000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  cond (BitVec.ule 0x42bc0000#32 ax)
      (0x7f800000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    cond (fle a 0x3f000000#32)
        (let x2 : DF := (asif_df_2prod a a)
        let t : W := x2.hi
        let tf : W := (fmaf t (fdiv 0x3f800000#32 0x53983bbc#32) (fdiv 0x3f800000#32 0x4fb99466#32))
        let tf := (fmaf t tf (fdiv 0x3f800000#32 0x4c184540#32))
        let tf := (fmaf t tf (fdiv 0x3f800000#32 0x48b13000#32))
        let p : DF := (asif_df_add_f (DF.mk 0x39500d01#32 0xac3a682a#32) (fmul t tf))
        let p := (asif_df_add (DF.mk 0x3c088889#32 0xafeeeef0#32) (asif_df_mul p x2))
        let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul p x2))
        let r : DF := (asif_df_add_f (asif_df_mul p x2) 0x3f800000#32)
        (fadd r.hi r.lo))
      <|
    let kp : W := 0#32
    let (r2, kp) := (asif_exp_df_scaled (DF.mk a 0x00000000#32))
    let ep : DF := r2
    cond (fle 0x41a00000#32 a)
        (let q : DF := (asif_df_div ep (DF.mk a 0x00000000#32))
        (asif_mc_scale_df_pow2 q (kp - 1#32)))
      <|
    let km : W := 0#32
    let (r3, km) := (asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32))
    let em : DF := r3
    let sc : W := (((km - kp) + 127#32) <<< 23)
    let diff : DF := (asif_df_add ep (DF.mk (fmul (fneg em.hi) sc) (fmul (fneg em.lo) sc)))
    let q : DF := (asif_df_div diff (DF.mk a 0x00000000#32))
    (asif_mc_scale_df_pow2 q (kp - 1#32))
  cond (((((at1 ASIF_BLOOM1_SINH_OVER_X (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SINH_OVER_X (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found4 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_SINH_OVER_X _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SINH_OVER_X _hi) 1#32)) none) 16
      match found4 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SIGMOID_DERIV : List (List W) := [[0x39b504f4#32, 0x3e7fffff#32], [0x3c8de7a9#32,
  0x3e7ffb15#32], [0x3da1f8c0#32, 0x3e7f99a0#32], [0x3e7c17eb#32, 0x3e7c28f5#32], [0x3ef4fb33#32,
  0x3e71e3a1#32], [0x40154f1e#32, 0x3da5170a#32], [0x405f584a#32, 0x3ceb57e9#32], [0x406803a3#32,
  0x3ccf1457#32], [0x416aee19#32, 0x34e1757d#32], [0x41b88e3e#32, 0x2ed28519#32], [0x4233e0f0#32,
  0x1f0b578e#32], [0x4236e4b4#32, 0x1e832866#32], [0x427d58d9#32, 0x11c550d9#32], [0x429749e5#32,
  0x08e9aaa0#32], [0x42abb454#32, 0x018d2f96#32], [0x42ac0052#32, 0x01736c63#32], [0x42b27dd9#32,
  0x0012f7ef#32], [0x42b2e798#32, 0x000f6dce#32], [0xb9b504f4#32, 0x3e7fffff#32], [0xbc8de7a9#32,
  0x3e7ffb15#32], [0xbda1f8c0#32, 0x3e7f99a0#32], [0xbe7c17eb#32, 0x3e7c28f5#32], [0xbef4fb33#32,
  0x3e71e3a1#32], [0xc0154f1e#32, 0x3da5170a#32], [0xc05f584a#32, 0x3ceb57e9#32], [0xc06803a3#32,
  0x3ccf1457#32], [0xc16aee19#32, 0x34e1757d#32], [0xc1b88e3e#32, 0x2ed28519#32], [0xc233e0f0#32,
  0x1f0b578e#32], [0xc236e4b4#32, 0x1e832866#32], [0xc27d58d9#32, 0x11c550d9#32], [0xc29749e5#32,
  0x08e9aaa0#32], [0xc2abb454#32, 0x018d2f96#32], [0xc2ac0052#32, 0x01736c63#32], [0xc2b27dd9#32,
  0x0012f7ef#32], [0xc2b2e798#32, 0x000f6dce#32]]

def ASIF_BLOOM1_SIGMOID_DERIV : List W := [0x300c0108#32, 0x50400000#32, 0x04400014#32,
  0x80140010#32, 0x300c0108#32, 0x50400000#32, 0x04400014#32, 0x80140010#32]

def ASIF_BLOOM2_SIGMOID_DERIV : List W := [0x10100088#32, 0x20200202#32, 0x000080b0#32,
  0x48040002#32, 0x10100088#32, 0x20200202#32, 0x000080b0#32, 0x48040002#32]

def as_if_sigmoid_derivf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3e800000#32)
    <|
  cond (BitVec.ule 0x42d00000#32 ax)
      (0x00000000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32))
    let ea : DF := r2
    cond (fle 0x42100000#32 a)
        ((asif_mc_scale_df_pow2 ea k))
      <|
    let sc : W := ((k + 127#32) <<< 23)
    let e1 : DF := (DF.mk (fmul ea.hi sc) (fmul ea.lo sc))
    let den : DF := (asif_df_add_f e1 0x3f800000#32)
    let den2 : DF := (asif_df_mul den den)
    let q : DF := (asif_df_div ea den2)
    (asif_mc_scale_df_pow2 q k)
  cond (((((at1 ASIF_BLOOM1_SIGMOID_DERIV (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SIGMOID_DERIV (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_SIGMOID_DERIV _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SIGMOID_DERIV _hi) 1#32)) none) 36
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_TANH_DERIV : List (List W) := [[0x393504f4#32, 0x3f7fffff#32], [0x3c0de7a9#32,
  0x3f7ffb15#32], [0x3d21f8c0#32, 0x3f7f99a0#32], [0x3dfc17eb#32, 0x3f7c28f5#32], [0x3e74fb33#32,
  0x3f71e3a1#32], [0x3f954f1e#32, 0x3ea5170a#32], [0x3fdf584a#32, 0x3deb57e9#32], [0x3fe803a3#32,
  0x3dcf1457#32], [0x40eaee19#32, 0x35e1757d#32], [0x41388e3e#32, 0x2fd28519#32], [0x41b3e0f0#32,
  0x200b578e#32], [0x41b6e4b4#32, 0x1f832866#32], [0x41fd58d9#32, 0x12c550d9#32], [0x421749e5#32,
  0x09e9aaa0#32], [0x422bb454#32, 0x028d2f96#32], [0x422c0052#32, 0x02736c63#32], [0xb93504f4#32,
  0x3f7fffff#32], [0xbc0de7a9#32, 0x3f7ffb15#32], [0xbd21f8c0#32, 0x3f7f99a0#32], [0xbdfc17eb#32,
  0x3f7c28f5#32], [0xbe74fb33#32, 0x3f71e3a1#32], [0xbf954f1e#32, 0x3ea5170a#32], [0xbfdf584a#32,
  0x3deb57e9#32], [0xbfe803a3#32, 0x3dcf1457#32], [0xc0eaee19#32, 0x35e1757d#32], [0xc1388e3e#32,
  0x2fd28519#32], [0xc1b3e0f0#32, 0x200b578e#32], [0xc1b6e4b4#32, 0x1f832866#32], [0xc1fd58d9#32,
  0x12c550d9#32], [0xc21749e5#32, 0x09e9aaa0#32], [0xc22bb454#32, 0x028d2f96#32], [0xc22c0052#32,
  0x02736c63#32]]

def ASIF_BLOOM1_TANH_DERIV : List W := [0x10001004#32, 0x0c010840#32, 0x40000030#32, 0x40000c48#32,
  0x10001004#32, 0x0c010840#32, 0x40000030#32, 0x40000c48#32]

def ASIF_BLOOM2_TANH_DERIV : List W := [0x04038080#32, 0x20000800#32, 0x40024220#32, 0x80080800#32,
  0x04038080#32, 0x20000800#32, 0x40024220#32, 0x80080800#32]

def as_if_tanh_derivf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  cond (BitVec.ule 0x42540000#32 ax)
      (0x00000000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk (fmul (fneg 0x40000000#32) a) 0x00000000#32))
    let ea : DF := r2
    cond (fle 0x41900000#32 a)
        ((asif_mc_scale_df_pow2 ea (k + 2#32)))
      <|
    let sc : W := ((k + 127#32) <<< 23)
    let e2 : DF := (DF.mk (fmul ea.hi sc) (fmul ea.lo sc))
    let den : DF := (asif_df_add_f e2 0x3f800000#32)
    let den2 : DF := (asif_df_mul den den)
    let q : DF := (asif_df_div ea den2)
    (asif_mc_scale_df_pow2 q (k + 2#32))
  cond (((((at1 ASIF_BLOOM1_TANH_DERIV (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_TANH_DERIV (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_TANH_DERIV _hi) 0#32)) (some (at1 (at2 ASIF_HARD_TANH_DERIV _hi) 1#32)) none) 32
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_COSHM1 : List (List W) := [[0x3cd2052a#32, 0x39ac4ee3#32], [0x3e26c2d3#32,
  0x3c59bd83#32], [0x4142a7c2#32, 0x47bba165#32], [0x426c57df#32, 0x69977625#32], [0x4288942b#32,
  0x7037a4c5#32], [0x428a94c5#32, 0x70f9e419#32], [0x429675e7#32, 0x75396184#32], [0xbcd2052a#32,
  0x39ac4ee3#32], [0xbe26c2d3#32, 0x3c59bd83#32], [0xc142a7c2#32, 0x47bba165#32], [0xc26c57df#32,
  0x69977625#32], [0xc288942b#32, 0x7037a4c5#32], [0xc28a94c5#32, 0x70f9e419#32], [0xc29675e7#32,
  0x75396184#32]]

def ASIF_BLOOM1_COSHM1 : List W := [0x00004000#32, 0x00000020#32, 0x02000000#32, 0x00002081#32,
  0x00004000#32, 0x00000020#32, 0x02000000#32, 0x00002081#32]

def ASIF_BLOOM2_COSHM1 : List W := [0x00080040#32, 0x00080100#32, 0x00000820#32, 0x00004000#32,
  0x00080040#32, 0x00080100#32, 0x00000820#32, 0x00004000#32]

def as_if_coshm1f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x7f800000#32)
    <|
  cond (BitVec.ult ax 0x1a000000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ule 0x42b40000#32 ax)
      (0x7f800000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    cond (BitVec.ult ax 0x39000000#32)
        (let e : W := ((ax >>> 23) - 127#32)
        let m : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
        let m2 : DF := (asif_df_2prod m m)
        let corr : W := (cond (BitVec.ule 0x32800000#32 ax) (fmul (fmul 0x3daaaaab#32 (fmul a a)) m2.hi) 0x21800000#32)
        cond (BitVec.ult ax 0x20800000#32)
            ((asif_mc_scale_df_pow2 (DF.mk m2.hi (fadd m2.lo corr)) ((2#32 * e) - 1#32)))
          <|
        let y : W := (asif_mc_rto_add3 m2.hi m2.lo corr)
        (y + (((2#32 * e) - 1#32) <<< 23)))
      <|
    cond (fle a 0x3f000000#32)
        (let x2 : DF := (asif_df_2prod a a)
        let t : W := x2.hi
        let tf : W := (fmaf t (fdiv 0x3f800000#32 0x51a261d9#32) (fdiv 0x3f800000#32 0x4de467e0#32))
        let tf := (fmaf t tf (fdiv 0x3f800000#32 0x4a5d7c00#32))
        let tf := (fmaf t tf (fdiv 0x3f800000#32 0x471d8000#32))
        let p : DF := (asif_df_add_f (DF.mk 0x3ab60b61#32 0xae13e93f#32) (fmul t tf))
        let p := (asif_df_add (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (asif_df_mul p x2))
        let p := (asif_df_add_f (asif_df_mul p x2) 0x3f000000#32)
        let r : DF := (asif_df_mul x2 p)
        (fadd r.hi r.lo))
      <|
    let ha : W := (fmul 0x3f000000#32 a)
    let kp : W := 0#32
    let (r2, kp) := (asif_exp_df_scaled (DF.mk ha 0x00000000#32))
    let ep : DF := r2
    cond (fle 0x42100000#32 a)
        (let sq : DF := (asif_df_mul ep ep)
        (asif_mc_scale_df_pow2 sq ((2#32 * kp) - 1#32)))
      <|
    let km : W := 0#32
    let (r3, km) := (asif_exp_df_scaled (DF.mk (fneg ha) 0x00000000#32))
    let em : DF := r3
    let sc : W := (((km - kp) + 127#32) <<< 23)
    let diff : DF := (asif_df_add ep (DF.mk (fmul (fneg em.hi) sc) (fmul (fneg em.lo) sc)))
    let sq : DF := (asif_df_mul diff diff)
    (asif_mc_scale_df_pow2 sq ((2#32 * kp) - 1#32))
  cond (((((at1 ASIF_BLOOM1_COSHM1 (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_COSHM1 (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found4 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_COSHM1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_COSHM1 _hi) 1#32)) none) 14
      match found4 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LORENTZ_GAMMA : List (List W) := [[0x39b504f3#32, 0x3f800001#32], [0x3b6e64b9#32,
  0x3f800037#32], [0x3c49a95b#32, 0x3f80027b#32], [0x3c875df9#32, 0x3f800479#32], [0xb9b504f3#32,
  0x3f800001#32], [0xbb6e64b9#32, 0x3f800037#32], [0xbc49a95b#32, 0x3f80027b#32], [0xbc875df9#32,
  0x3f800479#32]]

def ASIF_BLOOM1_LORENTZ_GAMMA : List W := [0x00401000#32, 0x00080000#32, 0x00000000#32,
  0x80000000#32, 0x00401000#32, 0x00080000#32, 0x00000000#32, 0x80000000#32]

def ASIF_BLOOM2_LORENTZ_GAMMA : List W := [0x00008020#32, 0x60000000#32, 0x00000000#32,
  0x00000000#32, 0x00008020#32, 0x60000000#32, 0x00000000#32, 0x00000000#32]

def as_if_lorentz_gammaf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult 0x3f800000#32 ax)
      (0x7fc00000#32)
    <|
  cond (ax == 0x3f800000#32)
      (0x7f800000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    let om : DF := (asif_df_2sum 0x3f800000#32 (fneg a))
    let op : DF := (asif_df_2sum 0x3f800000#32 a)
    let d : DF := (asif_df_mul om op)
    let r : DF := (asif_rsqrt_df_pos d)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_LORENTZ_GAMMA (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_LORENTZ_GAMMA (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LORENTZ_GAMMA _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LORENTZ_GAMMA _hi) 1#32)) none) 8
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_NORM_PDF : List (List W) := [[0x390c335e#32, 0x3ecc4229#32], [0x40a95147#32,
  0x34b268d5#32], [0x40c8b7e3#32, 0x309cea81#32], [0x40e05d38#32, 0x2d1462da#32], [0x40fd212e#32,
  0x2839c8ae#32], [0x4104c668#32, 0x25ffe0b8#32], [0x4132d3b1#32, 0x11bd55b5#32], [0x41336631#32,
  0x117dbafe#32], [0x414bb2a3#32, 0x04585eef#32], [0x414c7091#32, 0x03ef8ad2#32], [0xb90c335e#32,
  0x3ecc4229#32], [0xc0a95147#32, 0x34b268d5#32], [0xc0c8b7e3#32, 0x309cea81#32], [0xc0e05d38#32,
  0x2d1462da#32], [0xc0fd212e#32, 0x2839c8ae#32], [0xc104c668#32, 0x25ffe0b8#32], [0xc132d3b1#32,
  0x11bd55b5#32], [0xc1336631#32, 0x117dbafe#32], [0xc14bb2a3#32, 0x04585eef#32], [0xc14c7091#32,
  0x03ef8ad2#32]]

def ASIF_BLOOM1_NORM_PDF : List W := [0x01040050#32, 0x00000000#32, 0x00080024#32, 0x40100080#32,
  0x01040050#32, 0x00000000#32, 0x00080024#32, 0x40100080#32]

def ASIF_BLOOM2_NORM_PDF : List W := [0x08080000#32, 0x00030009#32, 0x00020022#32, 0x00200000#32,
  0x08080000#32, 0x00030009#32, 0x00020022#32, 0x00200000#32]

def as_if_norm_pdf_f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x38800000#32)
      (0x3ecc422a#32)
    <|
  cond (BitVec.ule 0x41680000#32 ax)
      (0x00000000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    let x2 : DF := (asif_df_2prod a a)
    let arg : DF := (DF.mk (fmul (fneg 0x3f000000#32) x2.hi) (fmul (fneg 0x3f000000#32) x2.lo))
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled arg)
    let ea : DF := r2
    let inv_s2p : DF := (DF.mk 0x3ecc422a#32 0xb242bc9b#32)
    let r : DF := (asif_df_mul ea inv_s2p)
    (asif_mc_scale_df_pow2 r k)
  cond (((((at1 ASIF_BLOOM1_NORM_PDF (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_NORM_PDF (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_NORM_PDF _hi) 0#32)) (some (at1 (at2 ASIF_HARD_NORM_PDF _hi) 1#32)) none) 20
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_log_norm_pdf_f_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0xff800000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0xbf6b3f8e#32)
    <|
  cond (BitVec.ule 0x5fb60000#32 ax)
      (0xff800000#32)
    <|
  let a : W := ax
  cond (BitVec.ule 0x5e000000#32 ax)
      (let m : W := (fmul a 0x1f800000#32)
      let m2 : DF := (asif_df_2prod m m)
      let y : W := (asif_mc_rto_add3 m2.hi m2.lo 0x21800000#32)
      (fneg (asif_mc_scale_df_pow2 (DF.mk y 0x00000000#32) 127#32)))
    <|
  let x2 : DF := (asif_df_2prod a a)
  let h0 : W := (fmul 0x3f000000#32 x2.hi)
  let h1 : W := (fmul 0x3f000000#32 x2.lo)
  let c0 : W := 0x3f6b3f8e#32
  let c1 : W := 0x32864beb#32
  let c2 : W := 0x2614d253#32
  cond (BitVec.ule 0x43800000#32 ax)
      (let low : DF := (asif_df_2sum h1 c0)
      (fneg (asif_mc_rto_add3 h0 low.hi (fadd low.lo c1))))
    <|
  let s1 : DF := (asif_df_2sum h0 c0)
  let s2 : DF := (asif_df_2sum h1 c1)
  let t1 : DF := (asif_df_2sum s1.lo s2.hi)
  (fneg (asif_mc_rto_add3 s1.hi t1.hi (fadd (fadd t1.lo s2.lo) c2)))

def ASIF_HARD_CAUCHY_CDF : List (List W) := [[0x33c90fdb#32, 0x3f000001#32], [0x356231d6#32,
  0x3f000005#32], [0x37914c75#32, 0x3f00005d#32], [0x395dc6dd#32, 0x3f000469#32], [0x3b215508#32,
  0x3f00335b#32], [0x3b4d56df#32, 0x3f00415d#32], [0x3bf8a763#32, 0x3f009e4b#32], [0x3ed8ec51#32,
  0x3f20a7f5#32], [0x46f4b372#32, 0x3f7fff55#32], [0x47479fdd#32, 0x3f7fff97#32], [0x4948958e#32,
  0x3f7ffff9#32], [0x4b22f983#32, 0x3f7fffff#32], [0xb3490fdb#32, 0x3effffff#32], [0xb4e231d6#32,
  0x3efffffb#32], [0xb7114c75#32, 0x3effffa3#32], [0xb7c71933#32, 0x3effff03#32], [0xb9c7cf6a#32,
  0x3efff019#32], [0xba5a34ac#32, 0x3effdd45#32], [0xbbeb0935#32, 0x3efed4bf#32], [0xbc813e90#32,
  0x3efd6dd1#32], [0xbd397a32#32, 0x3ef8a009#32], [0xbf5beb2c#32, 0x3e8c550b#32], [0xc045d969#32,
  0x3dcbf32d#32], [0xc0773ed9#32, 0x3da51efb#32], [0xc0a31604#32, 0x3d7c9dad#32], [0xc71a4c19#32,
  0x370732d1#32], [0xcab9ebda#32, 0x33606777#32], [0xcbc0a608#32, 0x32589168#32], [0xfd40a608#32,
  0x00d89169#32], [0xfde0c1b4#32, 0x005cd09b#32], [0xfeb9a135#32, 0x001c1837#32]]

def ASIF_BLOOM1_CAUCHY_CDF : List W := [0x1801c000#32, 0x00080000#32, 0x0000000c#32, 0x02808108#32,
  0x00000400#32, 0x98200002#32, 0xe4800004#32, 0x00110002#32]

def ASIF_BLOOM2_CAUCHY_CDF : List W := [0x04000008#32, 0x04040004#32, 0x08400001#32, 0x20244200#32,
  0x08800400#32, 0x21020001#32, 0x81008580#32, 0x20c00800#32]

def as_if_cauchy_cdff_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  let neg : W := (ux >>> 31)
  cond (ax == 0x7f800000#32)
      ((cond (neg != 0) 0x00000000#32 0x3f800000#32))
    <|
  cond (BitVec.ult ax 0x32000000#32)
      (0x3f000000#32)
    <|
  cond ((!(neg != 0)) && (BitVec.ule 0x4c000000#32 ax))
      (0x3f800000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    let p0 : W := 0x3ea2f983#32
    let p1 : W := 0x325c9c88#32
    let p2 : W := 0x25294fe1#32
    let inv_pi : DF := (DF.mk p0 p1)
    cond ((!(neg != 0)) || (flt a 0x41000000#32))
        (let «at» : DF := (asif_atan_pos_df a)
        let q : DF := (asif_df_mul «at» inv_pi)
        let r : DF := (cond (neg != 0) (asif_df_add_f (DF.mk (fneg q.hi) (fneg q.lo)) 0x3f000000#32) (asif_df_add_f q 0x3f000000#32))
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule 0x4d800000#32 ax)
        (let d : W := (cond (BitVec.ule 0x5f000000#32 ax) (fmul a 0x1f800000#32) a)
        let q1 : W := (fdiv p0 d)
        let t0 : DF := (asif_df_2sum (fmaf (fneg q1) d p0) p1)
        let q2 : W := (fdiv t0.hi d)
        let q3 : W := (fdiv (fadd (fadd (fmaf (fneg q2) d t0.hi) t0.lo) p2) d)
        cond (BitVec.ule 0x7d000000#32 ax)
            (let qq : DF := (asif_df_2sum q1 q2)
            (asif_mc_scale_df_pow2 (DF.mk qq.hi (fadd qq.lo q3)) (-64#32)))
          <|
        let y : W := (asif_mc_rto_add3 q1 q2 q3)
        (cond (BitVec.ule 0x5f000000#32 ax) (fmul y 0x1f800000#32) y))
      <|
    let u : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk a 0x00000000#32))
    let u2 : DF := (asif_df_mul u u)
    let t : W := u2.hi
    let pt : W := (fmaf t 0x3d9d89d9#32 0xbdba2e8c#32)
    let pt := (fmaf t pt 0x3de38e39#32)
    let p : DF := (asif_df_add_f (DF.mk 0xbe124925#32 0x31db6db7#32) (fmul t pt))
    let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul p u2))
    let p := (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p u2))
    let «at» : DF := (asif_df_mul u (asif_df_add_f (asif_df_mul p u2) 0x3f800000#32))
    let r : DF := (asif_df_mul «at» inv_pi)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_CAUCHY_CDF (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_CAUCHY_CDF (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_CAUCHY_CDF _hi) 0#32)) (some (at1 (at2 ASIF_HARD_CAUCHY_CDF _hi) 1#32)) none) 31
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def as_if_cauchy_pdff_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3ea2f983#32)
    <|
  cond (BitVec.ule 0x65000000#32 ax)
      (0x00000000#32)
    <|
  let a : W := ax
  let p0 : W := 0x3ea2f983#32
  let p1 : W := 0x325c9c88#32
  let p2 : W := 0x25294fe1#32
  let d0 : W := default
  let d1 : W := default
  let d2 : W := default
  let sc : W := 0#32
  let (d0, d1, d2, sc) :=
    cond (BitVec.ule 0x50000000#32 ax)
      (let m : W := (fmul a 0x27800000#32)
      let m2 : DF := (asif_df_2prod m m)
      let d0 := m2.hi
      let d1 := m2.lo
      let d2 := 0x00000000#32
      let sc := (-96#32)
      (d0, d1, d2, sc))
      (let x2 : DF := (asif_df_2prod a a)
      let s0 : DF := (asif_df_2sum x2.hi 0x3f800000#32)
      let s1 : DF := (asif_df_2sum s0.lo x2.lo)
      let d0 := s0.hi
      let d1 := s1.hi
      let d2 := s1.lo
      (d0, d1, d2, sc))
  let q1 : W := (fdiv p0 d0)
  let e0 : W := (fmaf (fneg q1) d0 p0)
  let m1 : DF := (asif_df_2prod (fneg q1) d1)
  let s1 : DF := (asif_df_2sum e0 p1)
  let s2 : DF := (asif_df_2sum s1.hi m1.hi)
  let r1_lo : W := (fsub (fadd (fadd (fadd s1.lo s2.lo) m1.lo) p2) (fmul q1 d2))
  let q2 : W := (fdiv s2.hi d0)
  let r2 : W := (fsub (fadd (fmaf (fneg q2) d0 s2.hi) r1_lo) (fmul q2 d1))
  let q3 : W := (fdiv r2 d0)
  cond (BitVec.ule 0x5e000000#32 ax)
      (let qq : DF := (asif_df_2sum q1 q2)
      (asif_mc_scale_df_pow2 (DF.mk qq.hi (fadd qq.lo q3)) sc))
    <|
  let y : W := (asif_mc_rto_add3 q1 q2 q3)
  (cond (sc != 0#32) (fmul y 0x0f800000#32) y)

def ASIF_HARD_LOG_CAUCHY_PDF : List (List W) := [[0x392a79ba#32, 0xbf928683#32], [0x3cf423c8#32,
  0xbf92a399#32], [0x3d2a1a9f#32, 0xbf92bef9#32], [0x3ea3a906#32, 0xbf9efa5f#32], [0x3f290d52#32,
  0xbfc0d9b1#32], [0x3fd84b8b#32, 0xc01fa13b#32], [0x40d0a043#32, 0xc09d5cf9#32], [0x4268034c#32,
  0xc11441a3#32], [0x437125c4#32, 0xc141d95b#32], [0x45219ea8#32, 0xc186e219#32], [0x48181e79#32,
  0xc1c874bd#32], [0x4889acad#32, 0xc1d1f335#32], [0x49a4088b#32, 0xc1eaeeff#32], [0x4b2e1cde#32,
  0xc2069453#32], [0x4cc07a42#32, 0xc2180463#32], [0x4ea84272#32, 0xc22d1f3f#32], [0x50ad57b5#32,
  0xc2438a77#32], [0x537aa41f#32, 0xc262377f#32], [0x5406a1e2#32, 0xc26855d9#32], [0x5449de45#32,
  0xc26b936d#32], [0x54b43fe0#32, 0xc2703701#32], [0x54eaf977#32, 0xc2725601#32], [0x56474a51#32,
  0xc280d3af#32], [0x578fa552#32, 0xc287d5c3#32], [0x5a9f5f25#32, 0xc298e2d7#32], [0x5e873803#32,
  0xc2ae68cf#32], [0x62776249#32, 0xc2c43bd5#32], [0x633b5ed4#32, 0xc2c8aae1#32], [0x63d87f5f#32,
  0xc2cc049f#32], [0x63e6959d#32, 0xc2cc452b#32], [0x67f79fe4#32, 0xc2e2bc71#32], [0x69371780#32,
  0xc2e9d89d#32], [0x69e6ce80#32, 0xc2ed8b8d#32], [0x6b9ba4f4#32, 0xc2f70f37#32], [0x6f4e8598#32,
  0xc305cca9#32], [0x7143b26e#32, 0xc30b3ca9#32], [0x72369eec#32, 0xc30ddf09#32], [0x75f6ca7c#32,
  0xc3182d73#32], [0x77939e7c#32, 0xc31cb1e6#32], [0x789bd548#32, 0xc31f9367#32], [0x78c57c93#32,
  0xc3200cb1#32], [0x78de5a92#32, 0xc3204969#32], [0x79146865#32, 0xc320dd4d#32], [0x7c03f405#32,
  0xc328f27b#32], [0x7cf0c2ac#32, 0xc32b8943#32], [0x7d34c84e#32, 0xc32c5977#32], [0x7ebdf5b5#32,
  0xc3309b7d#32], [0x7f773b97#32, 0xc332854d#32], [0xb92a79ba#32, 0xbf928683#32], [0xbcf423c8#32,
  0xbf92a399#32], [0xbd2a1a9f#32, 0xbf92bef9#32], [0xbea3a906#32, 0xbf9efa5f#32], [0xbf290d52#32,
  0xbfc0d9b1#32], [0xbfd84b8b#32, 0xc01fa13b#32], [0xc0d0a043#32, 0xc09d5cf9#32], [0xc268034c#32,
  0xc11441a3#32], [0xc37125c4#32, 0xc141d95b#32], [0xc5219ea8#32, 0xc186e219#32], [0xc8181e79#32,
  0xc1c874bd#32], [0xc889acad#32, 0xc1d1f335#32], [0xc9a4088b#32, 0xc1eaeeff#32], [0xcb2e1cde#32,
  0xc2069453#32], [0xccc07a42#32, 0xc2180463#32], [0xcea84272#32, 0xc22d1f3f#32], [0xd0ad57b5#32,
  0xc2438a77#32], [0xd37aa41f#32, 0xc262377f#32], [0xd406a1e2#32, 0xc26855d9#32], [0xd449de45#32,
  0xc26b936d#32], [0xd4b43fe0#32, 0xc2703701#32], [0xd4eaf977#32, 0xc2725601#32], [0xd6474a51#32,
  0xc280d3af#32], [0xd78fa552#32, 0xc287d5c3#32], [0xda9f5f25#32, 0xc298e2d7#32], [0xde873803#32,
  0xc2ae68cf#32], [0xe2776249#32, 0xc2c43bd5#32], [0xe33b5ed4#32, 0xc2c8aae1#32], [0xe3d87f5f#32,
  0xc2cc049f#32], [0xe3e6959d#32, 0xc2cc452b#32], [0xe7f79fe4#32, 0xc2e2bc71#32], [0xe9371780#32,
  0xc2e9d89d#32], [0xe9e6ce80#32, 0xc2ed8b8d#32], [0xeb9ba4f4#32, 0xc2f70f37#32], [0xef4e8598#32,
  0xc305cca9#32], [0xf143b26e#32, 0xc30b3ca9#32], [0xf2369eec#32, 0xc30ddf09#32], [0xf5f6ca7c#32,
  0xc3182d73#32], [0xf7939e7c#32, 0xc31cb1e6#32], [0xf89bd548#32, 0xc31f9367#32], [0xf8c57c93#32,
  0xc3200cb1#32], [0xf8de5a92#32, 0xc3204969#32], [0xf9146865#32, 0xc320dd4d#32], [0xfc03f405#32,
  0xc328f27b#32], [0xfcf0c2ac#32, 0xc32b8943#32], [0xfd34c84e#32, 0xc32c5977#32], [0xfebdf5b5#32,
  0xc3309b7d#32], [0xff773b97#32, 0xc332854d#32]]

def ASIF_BLOOM1_LOG_CAUCHY_PDF : List W := [0x03751d81#32, 0x28136281#32, 0x10614018#32,
  0x52400428#32, 0x03751d81#32, 0x28136281#32, 0x10614018#32, 0x52400428#32]

def ASIF_BLOOM2_LOG_CAUCHY_PDF : List W := [0x6925292f#32, 0x040a4014#32, 0x61f02114#32,
  0x06ca2441#32, 0x6925292f#32, 0x040a4014#32, 0x61f02114#32, 0x06ca2441#32]

def as_if_log_cauchy_pdff_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0xff800000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0xbf928682#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    let ln_pi : DF := (DF.mk 0x3f928682#32 0x330e7a1c#32)
    cond (BitVec.ule 0x5c000000#32 ax)
        (let la : DF := (asif_log_df (DF.mk a 0x00000000#32) 0#32)
        let s : DF := (asif_df_add ln_pi (DF.mk (fmul 0x40000000#32 la.hi) (fmul 0x40000000#32 la.lo)))
        (fneg (fadd s.hi s.lo)))
      <|
    let x2 : DF := (asif_df_2prod a a)
    let den : DF := (asif_df_add_f x2 0x3f800000#32)
    let l : DF := (asif_log_df den 0#32)
    let s : DF := (asif_df_add ln_pi l)
    (fneg (fadd s.hi s.lo))
  cond (((((at1 ASIF_BLOOM1_LOG_CAUCHY_PDF (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_LOG_CAUCHY_PDF (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LOG_CAUCHY_PDF _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LOG_CAUCHY_PDF _hi) 1#32)) none) 96
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_LAPLACE_CDF : List (List W) := [[0x34400001#32, 0x3f000001#32], [0x34e00003#32,
  0x3f000003#32], [0x35700007#32, 0x3f000007#32], [0x35f8000f#32, 0x3f00000f#32], [0x367c001f#32,
  0x3f00001f#32], [0x36fe003f#32, 0x3f00003f#32], [0x377f007f#32, 0x3f00007f#32], [0x39f8470c#32,
  0x3f000f83#32], [0x3ab1e4e4#32, 0x3f002c71#32], [0x3b32cf64#32, 0x3f005949#32], [0x3e7a6ac5#32,
  0x3f1bc4bd#32], [0x3f4677b7#32, 0x3f450ba5#32], [0x3fbd612e#32, 0x3f62d93f#32], [0x40d10e3f#32,
  0x3f7fd055#32], [0x40e16ec4#32, 0x3f7fe36d#32], [0xbae0e25c#32, 0x3eff8fa7#32], [0xbbf0edf1#32,
  0x3efe1fe9#32], [0xbce017bb#32, 0x3ef9178f#32], [0xbf81eadf#32, 0x3e398dc1#32], [0xc13d6631#32,
  0x36728e33#32], [0xc16912cd#32, 0x347d331b#32], [0xc176581c#32, 0x33dcf162#32], [0xc1c2873d#32,
  0x2d72161b#32], [0xc1f64b8c#32, 0x28bfdc20#32], [0xc233e0f0#32, 0x1e8b578e#32], [0xc236e4b4#32,
  0x1e032866#32], [0xc27d58d9#32, 0x114550d9#32], [0xc29749e5#32, 0x0869aaa0#32], [0xc2abb454#32,
  0x010d2f96#32], [0xc2ac0052#32, 0x00f36c63#32]]

def ASIF_BLOOM1_LAPLACE_CDF : List W := [0x02000028#32, 0x41202100#32, 0x00400204#32, 0x00110000#32,
  0x20268000#32, 0x11004000#32, 0x02082000#32, 0x40080508#32]

def ASIF_BLOOM2_LAPLACE_CDF : List W := [0x00820090#32, 0x00004420#32, 0xa0020480#32, 0xc9000800#32,
  0x0040000e#32, 0x00100800#32, 0x19200000#32, 0x08040000#32]

def as_if_laplace_cdff_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  let neg : W := (ux >>> 31)
  cond (ax == 0x7f800000#32)
      ((cond (neg != 0) 0x00000000#32 0x3f800000#32))
    <|
  cond (BitVec.ult ax 0x33000000#32)
      (0x3f000000#32)
    <|
  cond ((!(neg != 0)) && (BitVec.ule 0x41a00000#32 ax))
      (0x3f800000#32)
    <|
  cond ((neg != 0) && (BitVec.ule 0x42d40000#32 ax))
      (0x00000000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32))
    let ea : DF := r2
    cond (neg != 0)
        ((asif_mc_scale_df_pow2 ea (k - 1#32)))
      <|
    let sc : W := (((k - 1#32) + 127#32) <<< 23)
    let r : DF := (asif_df_add_f (DF.mk (fmul (fneg ea.hi) sc) (fmul (fneg ea.lo) sc)) 0x3f800000#32)
    (fadd r.hi r.lo)
  cond (((((at1 ASIF_BLOOM1_LAPLACE_CDF (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_LAPLACE_CDF (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LAPLACE_CDF _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LAPLACE_CDF _hi) 1#32)) none) 30
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_GUMBEL_CDF : List (List W) := [[0x34d111b3#32, 0x3ebc5ab7#32], [0x34fc8fc8#32,
  0x3ebc5ab7#32], [0x3652fa10#32, 0x3ebc5ad9#32], [0x3af79041#32, 0x3ebcb5c5#32], [0x3ff25413#32,
  0x3f5c360f#32], [0xb2864b68#32, 0x3ebc5ab1#32], [0xb2864b69#32, 0x3ebc5ab1#32], [0xb51c6ba5#32,
  0x3ebc5aab#32], [0xb8cab6f5#32, 0x3ebc5609#32], [0xbaf3dc9f#32, 0x3ebc00fb#32], [0xbef893f2#32,
  0x3e49a38f#32], [0xbf4bc221#32, 0x3ddf35e7#32], [0xbff76a1e#32, 0x3a82d14f#32], [0xc0067f62#32,
  0x39931b93#32], [0xc04d07d1#32, 0x2db27180#32], [0xc0536dc4#32, 0x2bd67964#32], [0xc064c387#32,
  0x25b92ac9#32], [0xc06602b9#32, 0x2537910d#32], [0xc06f4c07#32, 0x21205d55#32], [0xc076ec48#32,
  0x1d48724b#32], [0xc086484d#32, 0x0f8d839c#32], [0xc08f3a09#32, 0x004b3d98#32]]

def ASIF_BLOOM1_GUMBEL_CDF : List W := [0x02004202#32, 0x00000020#32, 0x00408800#32, 0x08000002#32,
  0x20000400#32, 0x00011008#32, 0x08000000#32, 0x0c200410#32]

def ASIF_BLOOM2_GUMBEL_CDF : List W := [0x00200400#32, 0x10002000#32, 0x10080200#32, 0x80241000#32,
  0x00401020#32, 0x00012200#32, 0x00405000#32, 0x20000400#32]

def as_if_gumbel_cdff_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  let neg : W := (ux >>> 31)
  cond (ax == 0x7f800000#32)
      ((cond (neg != 0) 0x00000000#32 0x3f800000#32))
    <|
  cond ((neg != 0) && (BitVec.ule 0x40a00000#32 ax))
      (0x00000000#32)
    <|
  cond ((!(neg != 0)) && (BitVec.ule 0x41a00000#32 ax))
      (0x3f800000#32)
    <|
  cond (BitVec.ult ax 0x31800000#32)
      (0x3ebc5ab2#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let k1 : W := 0#32
    let k2 : W := 0#32
    let (r2, k1) := (asif_exp_df_scaled (DF.mk (fneg x) 0x00000000#32))
    let emx : DF := r2
    let sc1 : W := ((k1 + 127#32) <<< 23)
    let arg : DF := (DF.mk (fmul (fneg emx.hi) sc1) (fmul (fneg emx.lo) sc1))
    let (r3, k2) := (asif_exp_df_scaled arg)
    let r : DF := r3
    (asif_mc_scale_df_pow2 r k2)
  cond (((((at1 ASIF_BLOOM1_GUMBEL_CDF (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_GUMBEL_CDF (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found4 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_GUMBEL_CDF _hi) 0#32)) (some (at1 (at2 ASIF_HARD_GUMBEL_CDF _hi) 1#32)) none) 22
      match found4 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

def ASIF_HARD_SECH : List (List W) := [[0x41c2873d#32, 0x2e72161b#32], [0x41f64b8c#32,
  0x29bfdc20#32], [0x4233e0f0#32, 0x1f8b578e#32], [0x4236e4b4#32, 0x1f032866#32], [0x427d58d9#32,
  0x124550d9#32], [0x429749e5#32, 0x0969aaa0#32], [0x42abb454#32, 0x020d2f96#32], [0x42ac0052#32,
  0x01f36c63#32], [0x42b0fe8e#32, 0x005033a5#32], [0xc1c2873d#32, 0x2e72161b#32], [0xc1f64b8c#32,
  0x29bfdc20#32], [0xc233e0f0#32, 0x1f8b578e#32], [0xc236e4b4#32, 0x1f032866#32], [0xc27d58d9#32,
  0x124550d9#32], [0xc29749e5#32, 0x0969aaa0#32], [0xc2abb454#32, 0x020d2f96#32], [0xc2ac0052#32,
  0x01f36c63#32], [0xc2b0fe8e#32, 0x005033a5#32]]

def ASIF_BLOOM1_SECH : List W := [0x22040000#32, 0x50000100#32, 0x00400004#32, 0x00100000#32,
  0x22040000#32, 0x50000100#32, 0x00400004#32, 0x00100000#32]

def ASIF_BLOOM2_SECH : List W := [0x00000088#32, 0x00000000#32, 0x00020080#32, 0xc8040000#32,
  0x00000088#32, 0x00000000#32, 0x00020080#32, 0xc8040000#32]

def as_if_sechf_cr (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0x7f800000#32)
      (0x00000000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  cond (BitVec.ule 0x42d40000#32 ax)
      (0x00000000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun _ =>
    let a : W := ax
    let k : W := 0#32
    let (r2, k) := (asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32))
    let ea : DF := r2
    cond (fle 0x41a00000#32 a)
        ((asif_mc_scale_df_pow2 ea (k + 1#32)))
      <|
    let sc : W := ((k + 127#32) <<< 23)
    let e1 : DF := (DF.mk (fmul ea.hi sc) (fmul ea.lo sc))
    let e2 : DF := (asif_df_mul e1 e1)
    let den : DF := (asif_df_add_f e2 0x3f800000#32)
    let q : DF := (asif_df_div ea den)
    (asif_mc_scale_df_pow2 q (k + 1#32))
  cond (((((at1 ASIF_BLOOM1_SECH (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SECH (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_SECH _hi) 0#32)) (some (at1 (at2 ASIF_HARD_SECH _hi) 1#32)) none) 18
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

/-- The functions from `float` to `float`. -/
def unary : List (String × (W → W)) := [("exp2f", as_if_exp2f_cr), ("log2f", as_if_log2f_cr),
  ("sinf", as_if_sinf_cr), ("cosf", as_if_cosf_cr), ("tanhf", as_if_tanhf_cr), ("erff",
  as_if_erff_cr), ("sigmoidf", as_if_sigmoidf_cr), ("siluf", as_if_siluf_cr), ("geluf",
  as_if_geluf_cr), ("expf", as_if_expf_cr), ("logf", as_if_logf_cr), ("atanf", as_if_atanf_cr),
  ("asinf", as_if_asinf_cr), ("acosf", as_if_acosf_cr), ("sinhf", as_if_sinhf_cr), ("coshf",
  as_if_coshf_cr), ("asinhf", as_if_asinhf_cr), ("atanhf", as_if_atanhf_cr), ("expm1f",
  as_if_expm1f_cr), ("log1pf", as_if_log1pf_cr), ("exp10f", as_if_exp10f_cr), ("log10f",
  as_if_log10f_cr), ("acoshf", as_if_acoshf_cr), ("tanf", as_if_tanf_cr), ("erfcf", as_if_erfcf_cr),
  ("sinpif", as_if_sinpif_cr), ("cospif", as_if_cospif_cr), ("tanpif", as_if_tanpif_cr), ("cbrtf",
  as_if_cbrtf_cr), ("rsqrtf", as_if_rsqrtf_cr), ("exp2m1f", as_if_exp2m1f_cr), ("log2p1f",
  as_if_log2p1f_cr), ("exp10m1f", as_if_exp10m1f_cr), ("log10p1f", as_if_log10p1f_cr), ("asinpif",
  as_if_asinpif_cr), ("acospif", as_if_acospif_cr), ("atanpif", as_if_atanpif_cr), ("softplusf",
  as_if_softplusf_cr), ("logsigmoidf", as_if_logsigmoidf_cr), ("mishf", as_if_mishf_cr),
  ("normcdff", as_if_normcdff_cr), ("erfcxf", as_if_erfcxf_cr), ("erfinvf", as_if_erfinvf_cr),
  ("normcdfinvf", as_if_normcdfinvf_cr), ("rcbrtf", as_if_rcbrtf_cr), ("erfcinvf",
  as_if_erfcinvf_cr), ("tgammaf", as_if_tgammaf_cr), ("lgammaf", as_if_lgammaf_cr), ("j0f",
  as_if_j0f_cr), ("j1f", as_if_j1f_cr), ("y0f", as_if_y0f_cr), ("y1f", as_if_y1f_cr), ("i0f",
  as_if_i0f_cr), ("i1f", as_if_i1f_cr), ("i0ef", as_if_i0ef_cr), ("i1ef", as_if_i1ef_cr), ("k0f",
  as_if_k0f_cr), ("k1f", as_if_k1f_cr), ("k0ef", as_if_k0ef_cr), ("k1ef", as_if_k1ef_cr), ("sincf",
  as_if_sincf_cr), ("logitf", as_if_logitf_cr), ("log1mexpf", as_if_log1mexpf_cr), ("digammaf",
  as_if_digammaf_cr), ("trigammaf", as_if_trigammaf_cr), ("logndtrf", as_if_logndtrf_cr),
  ("exprelf", as_if_exprelf_cr), ("logerfcf", as_if_logerfcf_cr), ("lambert_w0f",
  as_if_lambert_w0f_cr), ("cloglogf", as_if_cloglogf_cr), ("invcloglogf", as_if_invcloglogf_cr),
  ("softsignf", as_if_softsignf_cr), ("e1f", as_if_e1f_cr), ("e1ef", as_if_e1ef_cr), ("eluf",
  as_if_eluf_cr), ("seluf", as_if_seluf_cr), ("invsoftplusf", as_if_invsoftplusf_cr),
  ("exp_neg_sqf", as_if_exp_neg_sqf_cr), ("gelu_tanhf", as_if_gelu_tanhf_cr), ("logcoshf",
  as_if_logcoshf_cr), ("dawsnf", as_if_dawsnf_cr), ("rsqrt1pf", as_if_rsqrt1pf_cr), ("sqrt1pm1f",
  as_if_sqrt1pm1f_cr), ("hypot1f", as_if_hypot1f_cr), ("log1p_div_xf", as_if_log1p_div_xf_cr),
  ("tanh_over_xf", as_if_tanh_over_xf_cr), ("atan_over_xf", as_if_atan_over_xf_cr), ("sinh_over_xf",
  as_if_sinh_over_xf_cr), ("sigmoid_derivf", as_if_sigmoid_derivf_cr), ("tanh_derivf",
  as_if_tanh_derivf_cr), ("coshm1f", as_if_coshm1f_cr), ("lorentz_gammaf", as_if_lorentz_gammaf_cr),
  ("norm_pdf_f", as_if_norm_pdf_f_cr), ("log_norm_pdf_f", as_if_log_norm_pdf_f_cr), ("cauchy_cdff",
  as_if_cauchy_cdff_cr), ("cauchy_pdff", as_if_cauchy_pdff_cr), ("log_cauchy_pdff",
  as_if_log_cauchy_pdff_cr), ("laplace_cdff", as_if_laplace_cdff_cr), ("gumbel_cdff",
  as_if_gumbel_cdff_cr), ("sechf", as_if_sechf_cr)]

end AsIf.MathCore
