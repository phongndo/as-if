import AsIf.MathCore.Expm1Eval

/-! The branches of the C function `as_if_expm1f_cr`. -/

namespace AsIf.Expm1
open MathCore EFT EFT.Lane Grid Alg Hyp
open AsIf.Exp (fields flt_iff)

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_EXPM1.map fun l => at1 l 0#32

/-- The sum of the series after `1/2`, from `1/2` on. -/
def tail (x : W) : DF :=
  let pt : W := (fmaf x 0x3493f27e#32 0x3638ef1d#32)
  let pt := (fmaf x pt 0x37d00d01#32)
  let p : DF := (asif_df_add_f (DF.mk 0x39500d01#32 0xac3fcbfd#32) (fmul x pt))
  let p := (asif_df_add (DF.mk 0x3ab60b61#32 0xae13e93f#32) (asif_df_mul_f p x))
  let p := (asif_df_add (DF.mk 0x3c088889#32 0xafeeeeef#32) (asif_df_mul_f p x))
  let p := (asif_df_add (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (asif_df_mul_f p x))
  let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul_f p x))
  (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul_f p x))

/-- `e^x - 1 - x`. -/
def delta (x : W) : DF := asif_df_mul (asif_df_2prod x x) (tail x)

/-- The result for `|x| ≤ 1/4`. -/
def near (x : W) : W :=
  asif_mc_rto_add3 (asif_df_2sum x (delta x).hi).hi (asif_df_2sum x (delta x).hi).lo (delta x).lo

/-- The core, with `2^-k` subtracted for `k < 55`. -/
def shifted (v : DF) (k : W) : DF :=
  cond (BitVec.slt k 55#32) (asif_df_add_f v (fneg ((127#32 - k) <<< 23))) v

/-- The result elsewhere. -/
def far (x : W) : W := asif_mc_scale_df_pow2
  (shifted (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2) (asif_exp_df_scaled ⟨x, 0#32⟩).2

def outcome (x : W) : W := cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e800000#32) (near x) (far x)

/-- The mix for the sign of the input: `e^x - 1` or `1 - e^x`. -/
def mixOf (neg : Bool) : Mix := cond neg ⟨-1, 0, 1⟩ ⟨1, 0, -1⟩

/-! The same, for the kernel. -/

noncomputable def tailF (x : W) (f : DF → Bool) : Bool :=
  fmaF x 0x3493f27e#32 0x3638ef1d#32 fun pt => fmaF x pt 0x37d00d01#32 fun pt => mulF x pt fun q =>
  dfAddWordF ⟨0x39500d01#32, 0xac3fcbfd#32⟩ q fun p => dfMulWordF p x fun q =>
  dfAddF ⟨0x3ab60b61#32, 0xae13e93f#32⟩ q fun p => dfMulWordF p x fun q =>
  dfAddF ⟨0x3c088889#32, 0xafeeeeef#32⟩ q fun p => dfMulWordF p x fun q =>
  dfAddF ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ q fun p => dfMulWordF p x fun q =>
  dfAddF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q fun p => dfMulWordF p x fun q =>
  dfAddF ⟨0x3f000000#32, 0x00000000#32⟩ q f

theorem tailF_eq (x : W) (f : DF → Bool) : tailF x f = f (tail x) := by
  simp only [tailF, tail, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulWordF_eq, dfAddF_eq]

noncomputable def nearF (x : W) (f : W → Bool) : Bool :=
  twoProdF x x fun x2 => tailF x fun p => dfMulF x2 p fun d => twoSumF x d.hi fun s => rtoF s.hi s.lo d.lo f

theorem nearF_eq (x : W) (f : W → Bool) : nearF x f = f (near x) := by
  simp only [nearF, near, delta, twoProdF_eq, tailF_eq, dfMulF_eq, twoSumF_eq, rtoF_eq]

noncomputable def farF (x : W) (f : W → Bool) : Bool := coreF x fun k h l =>
  cond (decide (k < 55))
    (forceWord (fneg ((127#32 - BitVec.ofInt 32 k) <<< 23)) fun p =>
      dfAddWordF ⟨h, l⟩ p fun v => scaleF v.hi v.lo k f)
    (scaleF h l k f)

/-- Pairs are taken apart first: the kernel would unfold the scaling step to compare them. -/
theorem scale_pair {v : DF} {k : W} {f : W → Bool} (h : scaleF v.hi v.lo k.toInt f = true) :
    f (asif_mc_scale_df_pow2 v k) = true := by
  obtain ⟨a, b⟩ := v
  exact scaleF_sound h

theorem shifted_sound {v : DF} {k : W} {f : W → Bool} (h : cond (decide (k.toInt < 55))
    (forceWord (fneg ((127#32 - BitVec.ofInt 32 k.toInt) <<< 23)) fun p =>
      dfAddWordF ⟨v.hi, v.lo⟩ p fun w => scaleF w.hi w.lo k.toInt f)
    (scaleF v.hi v.lo k.toInt f) = true) : f (asif_mc_scale_df_pow2 (shifted v k) k) = true := by
  rw [forceWord_eq, dfAddWordF_eq, BitVec.ofInt_toInt] at h
  unfold shifted
  rw [BitVec.slt, show (55#32 : W).toInt = 55 by decide]
  obtain ⟨a, b⟩ := v
  dsimp only at h ⊢
  generalize asif_df_add_f ⟨a, b⟩ (fneg ((127#32 - k) <<< 23)) = w at *
  cases e : decide (k.toInt < 55) with
  | true => rw [e, cond_t] at h; rw [cond_t]; exact scale_pair h
  | false => rw [e, cond_f] at h; rw [cond_f]; exact scale_pair (v := ⟨a, b⟩) h

theorem farF_sound {x : W} {f : W → Bool} (h : farF x f = true) : f (far x) = true := by
  unfold farF at h
  have h := coreF_sound h
  have r := shifted_sound (v := (asif_exp_df_scaled ⟨x, 0#32⟩).1)
    (k := (asif_exp_df_scaled ⟨x, 0#32⟩).2) (f := f) h
  unfold far
  exact r

noncomputable def fast (x : W) (f : W → Bool) : Bool :=
  cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e800000#32) (nearF x f) (farF x f)

theorem fast_sound {x : W} {f : W → Bool} (h : fast x f = true) : f (outcome x) = true := by
  unfold fast at h
  unfold outcome
  cases c : BitVec.ule (x &&& 0x7fffffff#32) 0x3e800000#32 with
  | true => rw [c, cond_t, nearF_eq] at h; rw [cond_t]; exact h
  | false => rw [c, cond_f] at h; rw [cond_f]; exact farF_sound h

end AsIf.Expm1
