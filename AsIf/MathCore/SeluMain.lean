import AsIf.MathCore.Expm1Eval
import AsIf.MathCore.SeluSum

/-! The branches of the C function `as_if_seluf_cr`. -/

namespace AsIf.Selu
open MathCore EFT EFT.Lane Grid Alg Hyp

set_option maxRecDepth 100000

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_SELU.map fun l => at1 l 0#32

/-- `lambda*alpha` in two words. -/
def la : DF := ⟨0x3fe10966#32, 0x32c81e06#32⟩

/-- The product for a subnormal input. `one` is `1` with the sign of the input. -/
def low (c0 c1 c2 one ax : W) : W :=
  let lz : W := ((clz ax) - 8#32)
  let m : W := (one ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
  (asif_mc_scale_df_pow2 (DF.mk (top c0 c1 m).hi (fadd (top c0 c1 m).lo (tail c0 c1 c2 m))) ((-126#32) - lz))

/-- The product for a small normal input: the significand, then the exponent. -/
def scaled (c0 c1 c2 one ax : W) : W :=
  asif_selu_mul3_rto c0 c1 c2 (one ||| (ax &&& 0x7fffff#32)) + (((ax >>> 23) - 127#32) <<< 23)

/-- `(e^x - 1)/x` by the series. -/
def ratio (x : W) : DF :=
  let tail : W := (fmaf x 0x39500d01#32 0x3ab60b61#32)
  let tail := (fmaf x tail 0x3c088889#32)
  let tail := (fmaf x tail 0x3d2aaaab#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (fmul x tail))
  let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul_f p x))
  (asif_df_add_f (asif_df_mul_f p x) 0x3f800000#32)

/-- The value for `2^-51 ≤ |x| < 1/32`, before the last addition. -/
def near (x : W) : DF := asif_df_mul la (asif_df_mul_f (ratio x) x)

/-- `e^x - 1` from the core of the exponential function. -/
def less (v : DF) (k : W) : DF :=
  asif_df_add_f (DF.mk (fmul v.hi ((k + 127#32) <<< 23)) (fmul v.lo ((k + 127#32) <<< 23))) (fneg 0x3f800000#32)

/-- The value from `1/32` on, before the last addition. -/
def far (x : W) : DF := asif_df_mul la (less (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2)

/-- The branch for `2^-51 ≤ |x| < 20`. -/
def outcome (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3d000000#32) (fadd (near x).hi (near x).lo) (fadd (far x).hi (far x).lo)

/-- The negative inputs that are not in the table. -/
def negative (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x800000#32)
    (low 0x3fe10966#32 0x32c81e06#32 0x258828b1#32 (0x80000000#32 ||| (127#32 <<< 23)) (x &&& 0x7fffffff#32)) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x1c000000#32)
    (scaled 0x3fe10966#32 0x32c81e06#32 0x258828b1#32 (0x80000000#32 ||| (127#32 <<< 23)) (x &&& 0x7fffffff#32)) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x26000000#32)
    (asif_selu_mul3_rto 0x3fe10966#32 0x32c81e06#32 0x258828b1#32 x) (outcome x)

/-- The positive inputs. -/
def positive (x : W) : W :=
  cond (x &&& 0x7fffffff#32 == 0x7f800000#32) x <|
  cond (BitVec.ule 0x7f700000#32 (x &&& 0x7fffffff#32))
    (fmul (asif_selu_mul3_rto 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 (fmul x 0x3d800000#32)) 0x41800000#32) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x800000#32)
    (low 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 (127#32 <<< 23) (x &&& 0x7fffffff#32)) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x1c000000#32)
    (scaled 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 (127#32 <<< 23) (x &&& 0x7fffffff#32))
    (asif_selu_mul3_rto 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 x)

/-- The function with `o` for the result of a negative input that is not in the table. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (x &&& 0x7fffffff#32 == 0#32) x <|
  cond (!(x &&& 0x80000000#32 != 0)) (positive x) <|
  cond ((x &&& 0x7fffffff#32 == 0x7f800000#32) || fle x (fneg 0x41a00000#32)) 0xbfe10966#32 <|
  cond (((((at1 ASIF_BLOOM1_SELU (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SELU (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_SELU (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_SELU (BitVec.ofNat 32 k)) 1#32)) none) 9 with
      | some r => r
      | none => o) o

attribute [local irreducible] fadd fmul fneg fmaf fle asif_df_2sum asif_df_2prod asif_mc_rto_add3 asif_mc_scale_df_pow2
  asif_df_mul asif_df_mul_f asif_df_add asif_df_add_f asif_exp_df_scaled asif_selu_mul3_rto in
theorem unfolded (x : W) : as_if_seluf_cr x = body x (negative x) := rfl

variable {x : W}

theorem of_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_seluf_cr x = fadd x x := by
  rw [unfolded, body, ult_mag_t (by exact h), cond_t]

theorem of_zero (h : x.toNat % 2^31 = 0) : as_if_seluf_cr x = x := by
  rw [unfolded, body, ult_mag_f (by rw [h]; decide), cond_f, mag_beq_t (by exact h), cond_t]

theorem of_positive (h : 0 < x.toNat) (hi : x.toNat ≤ 0x7f800000) : as_if_seluf_cr x = positive x := by
  rw [unfolded, body, ult_mag_f (by change _ ≤ 0x7f800000; omega), cond_f, mag_beq_f (by change _ ≠ 0; omega), cond_f,
    sign_test, decide_eq_false (by omega), Bool.not_false, cond_t]

/-- The test `x ≤ -20` for a negative finite input. -/
theorem twenty (h1 : 2^31 ≤ x.toNat) (h2 : x.toNat % 2^31 < 0x7f800000) :
    fle x (fneg 0x41a00000#32) = decide (0x41a00000 ≤ x.toNat % 2^31) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; exact h2
  rw [show fneg 0x41a00000#32 = 0xc1a00000#32 by decide +kernel, Bool.eq_iff_iff,
    fle_iff fx (by unfold finite; decide +kernel), val_signed x, ite_eq_left h1,
    show val 0xc1a00000#32 = -((value F.n 0x41a00000 : Nat) : Int) by decide +kernel, decide_eq_true_eq,
    Int.neg_le_neg_iff, Int.ofNat_le, value_le]

theorem of_bottom (h1 : 2^31 ≤ x.toNat) (h2 : x.toNat % 2^31 ≤ 0x7f800000) (h3 : 0x41a00000 ≤ x.toNat % 2^31) :
    as_if_seluf_cr x = 0xbfe10966#32 := by
  rw [unfolded, body, ult_mag_f (by exact h2), cond_f, mag_beq_f (by change _ ≠ 0; omega), cond_f,
    sign_test, decide_eq_true h1, Bool.not_true, cond_f]
  rcases Nat.lt_or_eq_of_le h2 with lt | eq
  · rw [twenty h1 lt, decide_eq_true h3, Bool.or_true, cond_t]
  · rw [mag_beq_t (by exact eq), Bool.true_or, cond_t]

/-- The branch for ordinary negative inputs, table included. -/
theorem of_negative (h0 : x.toNat % 2^31 ≠ 0) (h1 : 2^31 ≤ x.toNat) (h2 : x.toNat % 2^31 < 0x41a00000) (soft : x ∉ hardWords) :
    as_if_seluf_cr x = negative x := by
  have none := table_none (t := ASIF_HARD_SELU) (x := x) 9 soft (by decide +kernel)
  rw [unfolded, body, ult_mag_f (by change _ ≤ 0x7f800000; omega), cond_f, mag_beq_f (by exact h0), cond_f,
    sign_test, decide_eq_true h1, Bool.not_true, cond_f, twenty h1 (by omega), decide_eq_false (by omega),
    mag_beq_f (by change _ ≠ 0x7f800000; omega), Bool.false_or, cond_f, none]
  exact Bool.cond_self _ _

/-! The same, for the kernel. -/

noncomputable def ratioF (x : W) (f : DF → Bool) : Bool :=
  fmaF x 0x39500d01#32 0x3ab60b61#32 fun t => fmaF x t 0x3c088889#32 fun t => fmaF x t 0x3d2aaaab#32 fun t =>
  mulF x t fun q => dfAddWordF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q fun p => dfMulWordF p x fun q =>
  dfAddF ⟨0x3f000000#32, 0x00000000#32⟩ q fun p => dfMulWordF p x fun q => dfAddWordF q 0x3f800000#32 f

theorem ratioF_eq (x : W) (f : DF → Bool) : ratioF x f = f (ratio x) := by
  simp only [ratioF, ratio, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulWordF_eq, dfAddF_eq]

noncomputable def nearF (x : W) (f : W → Bool) : Bool :=
  ratioF x fun p => dfMulWordF p x fun e => dfMulF la e fun r => addF r.hi r.lo f

theorem nearF_eq (x : W) (f : W → Bool) : nearF x f = f (fadd (near x).hi (near x).lo) := by
  simp only [nearF, near, ratioF_eq, dfMulWordF_eq, dfMulF_eq, addF_eq]

noncomputable def lessF (h l k : W) (f : W → Bool) : Bool :=
  forceWord ((k + 127#32) <<< 23) fun s => mulF h s fun h => mulF l s fun l =>
  dfAddWordF ⟨h, l⟩ 0xbf800000#32 fun e => dfMulF la e fun r => addF r.hi r.lo f

theorem lessF_eq (v : DF) (k : W) (f : W → Bool) : lessF v.hi v.lo k f =
    f (fadd (asif_df_mul la (less v k)).hi (asif_df_mul la (less v k)).lo) := by
  simp only [lessF, less, forceWord_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, addF_eq,
    show fneg 0x3f800000#32 = 0xbf800000#32 by decide +kernel]

noncomputable def farF (x : W) (f : W → Bool) : Bool := coreF x fun k h l => lessF h l (BitVec.ofInt 32 k) f

theorem farF_sound {x : W} {f : W → Bool} (h : farF x f = true) : f (fadd (far x).hi (far x).lo) = true := by
  unfold farF at h
  have h := coreF_sound h
  rw [BitVec.ofInt_toInt, lessF_eq] at h
  unfold far
  exact h

noncomputable def fast (x : W) (f : W → Bool) : Bool :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3d000000#32) (nearF x f) (farF x f)

theorem fast_sound {x : W} {f : W → Bool} (h : fast x f = true) : f (outcome x) = true := by
  unfold fast at h
  unfold outcome
  cases c : BitVec.ult (x &&& 0x7fffffff#32) 0x3d000000#32 with
  | true => rw [c, cond_t, nearF_eq] at h; rw [cond_t]; exact h
  | false => rw [c, cond_f] at h; rw [cond_f]; exact farF_sound h

end AsIf.Selu
