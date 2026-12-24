import AsIf.Math64.C
import AsIf.Math64.Source.TrigCore

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/trig_reduce.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def ASIF_M64_TWO_OVER_PI : List W64 := [0x0000000000000000#64, 0x0000000000000000#64,
  0xa2f9836e4e441529#64, 0xfc2757d1f534ddc0#64, 0xdb6295993c439041#64, 0xfe5163abdebbc561#64,
  0xb7246e3a424dd2e0#64, 0x06492eea09d1921c#64, 0xfe1deb1cb129a73e#64, 0xe88235f52ebb4484#64,
  0xe99c7026b45f7e41#64, 0x3991d639835339f4#64, 0x9c845f8bbdf9283b#64, 0x1ff897ffde05980f#64,
  0xef2f118b5a0a6d1f#64, 0x6d367ecf27cb09b7#64, 0x4f463f669e5fea2d#64, 0x7527bac7ebe5f17b#64,
  0x3d0739f78a5292ea#64, 0x6bfb5fb11f8d5d08#64, 0x56033046fc7b6bab#64]

def asif_m64_turn_bits (i : W) (s : W) : W64 :=
  (((get ASIF_M64_TWO_OVER_PI i) <<< s.toNat) ||| (((get ASIF_M64_TWO_OVER_PI (i + 1#32)) >>> 1) >>> (63#32 - s).toNat))

structure Sangle where
  r : Sdd
  j : W
  q : W
  deriving DecidableEq, Repr, Inhabited

def asif_m64_quarter_turns (cosine : W) (u : W64) : Sangle :=
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let p : W := ((BitVec.setWidth 32 (u >>> 52)) - 949#32)
  let i : W := (udiv p 64#32)
  let s : W := (urem p 64#32)
  let b : W128 := ((BitVec.setWidth 128 m) * (BitVec.setWidth 128 (asif_m64_turn_bits (i + 2#32) s)))
  let c : W128 := (((BitVec.setWidth 128 m) * (BitVec.setWidth 128 (asif_m64_turn_bits (i + 1#32) s))) + (BitVec.setWidth 128 (BitVec.setWidth 64 (b >>> 64))))
  let t : W64 := ((m * (asif_m64_turn_bits i s)) + (BitVec.setWidth 64 (c >>> 64)))
  let q : W := ((BitVec.setWidth 32 (t >>> 62)) + cosine)
  let flip : W64 := (cond ((q &&& 1#32) != 0#32) 0xffffffffffffffff#64 0#64)
  let t2 : W64 := ((t ^^^ flip) &&& 0x3fffffffffffffff#64)
  let t1 : W64 := ((BitVec.setWidth 64 c) ^^^ flip)
  let t0 : W64 := ((BitVec.setWidth 64 b) ^^^ flip)
  let j : W64 := ((t2 + 0x20000000000000#64) >>> 54)
  let x : W64 := (dmul (i64d (t2 - (j <<< 54))) 0x3c10000000000000#64)
  let y : W64 := (dmul (u64d (t1 >>> 32)) 0x3a10000000000000#64)
  let z : W64 := (dmul (u64d ((t1 <<< 32) ||| (t0 >>> 32))) 0x3610000000000000#64)
  let v : Sdd := (asif_m64_fast_two_sum x y)
  let d : Sdd := (asif_m64_fast_two_sum v.hi (dadd v.lo z))
  let h : Sdd := (asif_m64_two_prod d.hi 0x3ff921fb54442d18#64)
  let l : W64 := (dfma d.hi 0x3c91a62633145c07#64 (dfma d.lo 0x3ff921fb54442d18#64 h.lo))
  (Sangle.mk (Sdd.mk h.hi l) (BitVec.setWidth 32 j) (q &&& 3#32))

def asif_m64_trig_near (fuel : Nat) (cosine : W) (u : W64) (c : W64) : Option (W64) :=
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let z : Spoint := (asif_m64_mid c)
  match (asif_m64_trig_above fuel cosine m (cond (BitVec.ult 1022#32 e) (e - 1022#32) 0#32) (cond (BitVec.ult 1022#32 e) 0#32 (1022#32 - e)) (z.m >>> 10) (((-10#32) - z.e) &&& 0x7ff#32)) with
  | none => none
  | some side =>
    some (c + (BitVec.setWidth 64 side))

end AsIf.Math64
