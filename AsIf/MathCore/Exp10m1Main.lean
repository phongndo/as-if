import AsIf.MathCore.Exp2m1Main

/-!
The branches of the C function `as_if_exp10m1f_cr`. Near 0 they are those of `exp2m1f` with
`c = ln 10`; above `1/8` the pair is the one of `exp10f`, and the last step that of `exp2m1f`.
-/

namespace AsIf.Exp10m1
open MathCore EFT EFT.Lane Grid Alg Hyp Power

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_EXP10M1.map fun l => at1 l 0#32

/-- `ln 10`. -/
def ln10 : DF := ⟨0x40135d8e#32, 0xb309555d#32⟩

/-- `log2 10 * x`, a pair. -/
def prod (x : W) : DF := asif_df_mul_f ⟨0x40549a78#32, 0x33979a37#32⟩ x

/-- The multiple of `1/64` next to `log2 10 * x`, times 64. -/
def whole (x : W) : W := rintf (fmul (prod x).hi 0x42800000#32)

/-- `10^x / 2^k`, as the C code computes it. -/
def core (x : W) : DF :=
  let r : DF := (asif_df_add_f (prod x) (fmul (fneg (whole x)) 0x3c800000#32))
  let rh : W := r.hi
  let T : DF := (DF.mk (at1 ASIF_EXP2_HI (toInt (whole x) &&& 63#32)) (at1 ASIF_EXP2_LO (toInt (whole x) &&& 63#32)))
  let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
  let pt := (fmaf rh pt 0x3c1d955b#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
  let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
  let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
  let p := (asif_df_mul p r)
  (asif_df_add T (asif_df_mul T p))

/-- The result for `|x| > 1/8`. -/
def far (x : W) : W := ending (core x) ((toInt (whole x)).sshiftRight 6)

def outcome (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x25000000#32) (tiny ln10 x) <|
  cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32) (near ln10 x) (far x)

/-- The function with `o` for the result of an ordinary input. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (x &&& 0x7fffffff#32 == 0#32) x <|
  cond ((x &&& 0x80000000#32 != 0) && BitVec.ule 0x41000000#32 (x &&& 0x7fffffff#32)) (fneg 0x3f800000#32) <|
  cond ((!(x &&& 0x80000000#32 != 0)) && BitVec.ule 0x421a209b#32 (x &&& 0x7fffffff#32)) 0x7f800000#32 <|
  cond ((((ASIF_BLOOM1_EXP10M1 >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_EXP10M1 >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_EXP10M1 (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_EXP10M1 (BitVec.ofNat 32 k)) 1#32)) none) 32 with
      | some r => r
      | none => o) o

end AsIf.Exp10m1
