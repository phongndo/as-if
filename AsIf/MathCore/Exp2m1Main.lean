import AsIf.MathCore.Exp2m1Grid
import AsIf.MathCore.Expm1Eval

/-!
The branches of the C functions `as_if_exp2m1f_cr` and `as_if_exp10m1f_cr`. The two branches near 0
are the same up to the constant `c = ln b`, a pair.
-/

namespace AsIf.Power
open MathCore EFT EFT.Lane Grid Alg Hyp

/-- The argument `±m*2^k` with `1 ≤ m < 2`: the word `m` and the exponent `k`. -/
def split (x : W) : W × W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x800000#32)
    (((127#32 <<< 23) ||| (((x &&& 0x7fffffff#32) <<< (clz (x &&& 0x7fffffff#32) - 8#32).toNat) &&& 0x7fffff#32)),
      (-126#32) - (clz (x &&& 0x7fffffff#32) - 8#32))
    (((127#32 <<< 23) ||| ((x &&& 0x7fffffff#32) &&& 0x7fffff#32)), ((x &&& 0x7fffffff#32) >>> 23) - 127#32)

/-- The result for the smallest arguments: `x*ln b`. -/
def tiny (c : DF) (x : W) : W :=
  (x &&& 0x80000000#32) ||| asif_mc_scale_df_pow2 (asif_df_mul_f c (split x).1) (split x).2

/-- The sum of the series after `1/2`, from `1/2` on, at a pair. -/
def tail (t : DF) : DF :=
  let th : W := t.hi
  let pt : W := (fmaf th 0x3493f27e#32 0x3638ef1d#32)
  let pt := (fmaf th pt 0x37d00d01#32)
  let pt := (fmaf th pt 0x39500d01#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3ab60b61#32 0xae13e93f#32) (fmul th pt))
  let p := (asif_df_add (DF.mk 0x3c088889#32 0xafeeeeef#32) (asif_df_mul p t))
  let p := (asif_df_add (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (asif_df_mul p t))
  let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul p t))
  (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul p t))

/-- `e^t - 1` for a small pair `t`. -/
def small (t : DF) : DF := asif_df_add t (asif_df_mul (asif_df_mul t t) (tail t))

/-- The result near 0. -/
def near (c : DF) (x : W) : W := fadd (small (asif_df_mul_f c x)).hi (small (asif_df_mul_f c x)).lo

/-- `v*2^k - 1` for `k < 50`. -/
def less (v : DF) (k : W) : DF :=
  asif_df_add_f ⟨fmul v.hi ((k + 127#32) <<< 23), fmul v.lo ((k + 127#32) <<< 23)⟩ (fneg 0x3f800000#32)

/-- The last step of the branch with the table. -/
def ending (v : DF) (k : W) : W :=
  cond (BitVec.sle 50#32 k) (asif_mc_scale_df_pow2 v k) (fadd (less v k).hi (less v k).lo)

/-! The same, for the kernel. -/

noncomputable def tailF (t : DF) (f : DF → Bool) : Bool :=
  fmaF t.hi 0x3493f27e#32 0x3638ef1d#32 fun pt => fmaF t.hi pt 0x37d00d01#32 fun pt =>
  fmaF t.hi pt 0x39500d01#32 fun pt => mulF t.hi pt fun q =>
  dfAddWordF ⟨0x3ab60b61#32, 0xae13e93f#32⟩ q fun p => dfMulF p t fun q =>
  dfAddF ⟨0x3c088889#32, 0xafeeeeef#32⟩ q fun p => dfMulF p t fun q =>
  dfAddF ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ q fun p => dfMulF p t fun q =>
  dfAddF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q fun p => dfMulF p t fun q =>
  dfAddF ⟨0x3f000000#32, 0x00000000#32⟩ q f

theorem tailF_eq (t : DF) (f : DF → Bool) : tailF t f = f (tail t) := by
  simp only [tailF, tail, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]

noncomputable def nearF (c : DF) (x : W) (f : W → Bool) : Bool :=
  dfMulWordF c x fun t => dfMulF t t fun t2 => tailF t fun p => dfMulF t2 p fun d => dfAddF t d fun r =>
  addF r.hi r.lo f

theorem nearF_eq (c : DF) (x : W) (f : W → Bool) : nearF c x f = f (near c x) := by
  simp only [nearF, near, small, dfMulWordF_eq, tailF_eq, dfMulF_eq, dfAddF_eq, addF_eq]

noncomputable def tinyF (c : DF) (x : W) (f : W → Bool) : Bool :=
  forceWord (split x).1 fun m => dfMulWordF c m fun p => forceInt (split x).2.toInt fun k =>
  scaleF p.hi p.lo k fun y => f ((x &&& 0x80000000#32) ||| y)

theorem scale_pair {v : DF} {k : W} {f : W → Bool} (h : scaleF v.hi v.lo k.toInt f = true) :
    f (asif_mc_scale_df_pow2 v k) = true := by
  obtain ⟨a, b⟩ := v
  exact scaleF_sound h

theorem tinyF_sound {c : DF} {x : W} {f : W → Bool} (h : tinyF c x f = true) : f (tiny c x) = true := by
  unfold tinyF at h
  rw [forceWord_eq, dfMulWordF_eq, forceInt_eq] at h
  exact scale_pair (f := fun y => f ((x &&& 0x80000000#32) ||| y)) h

noncomputable def endingF (v : DF) (k : Int) (f : W → Bool) : Bool :=
  cond (decide (50 ≤ k)) (scaleF v.hi v.lo k f)
    (forceWord ((BitVec.ofInt 32 k + 127#32) <<< 23) fun s => mulF v.hi s fun h => mulF v.lo s fun l =>
      dfAddWordF ⟨h, l⟩ (fneg 0x3f800000#32) fun r => addF r.hi r.lo f)

theorem endingF_sound {v : DF} {k : W} {f : W → Bool} (h : endingF v k.toInt f = true) :
    f (ending v k) = true := by
  unfold endingF at h
  rw [forceWord_eq, mulF_eq, mulF_eq, dfAddWordF_eq, addF_eq, BitVec.ofInt_toInt] at h
  unfold ending
  rw [BitVec.sle, show (50#32 : W).toInt = 50 by decide]
  cases e : decide (50 ≤ k.toInt) with
  | true => rw [e, cond_t] at h; rw [cond_t]; exact scale_pair h
  | false => rw [e, cond_f] at h; rw [cond_f]; exact h

end AsIf.Power

namespace AsIf.Exp2m1
open MathCore EFT EFT.Lane Grid Alg Hyp Power Program
open AsIf.Exp2 (registers)

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_EXP2M1.map fun l => at1 l 0#32

/-- `ln 2`. -/
def ln2 : DF := ⟨0x3f317218#32, 0xb102e308#32⟩

/-- The multiple of `1/64` next to `x`, times 64. -/
def whole (x : W) : W := rintf (fmul x 0x42800000#32)

/-- `x` minus that multiple. -/
def rest (x : W) : W := fsub x (fmul (whole x) 0x3c800000#32)

/-- `2^x / 2^k`, as the C code computes it. -/
def core (x : W) : DF :=
  let r : W := rest x
  let T : DF := (DF.mk (at1 ASIF_EXP2_HI (toInt (whole x) &&& 63#32)) (at1 ASIF_EXP2_LO (toInt (whole x) &&& 63#32)))
  let pt : W := (fmaf r 0x39218489#32 0x3aaec3ff#32)
  let pt := (fmaf r pt 0x3c1d955b#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul r pt))
  let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul_f p r))
  let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul_f p r))
  let p := (asif_df_mul_f p r)
  (asif_df_add T (asif_df_mul T p))

/-- The result for `|x| > 1/4`. -/
def far (x : W) : W := ending (core x) ((toInt (whole x)).sshiftRight 6)

def outcome (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x26000000#32) (tiny ln2 x) <|
  cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e800000#32) (near ln2 x) (far x)

/-- The function with `o` for the result of an ordinary input. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (x &&& 0x7fffffff#32 == 0#32) x <|
  cond ((x &&& 0x80000000#32 != 0) && BitVec.ule 0x41c80000#32 (x &&& 0x7fffffff#32)) (fneg 0x3f800000#32) <|
  cond ((!(x &&& 0x80000000#32 != 0)) && BitVec.ule 0x43000000#32 (x &&& 0x7fffffff#32)) 0x7f800000#32 <|
  cond ((((ASIF_BLOOM1_EXP2M1 >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_EXP2M1 >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_EXP2M1 (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_EXP2M1 (BitVec.ofNat 32 k)) 1#32)) none) 27 with
      | some r => r
      | none => o) o

end AsIf.Exp2m1
