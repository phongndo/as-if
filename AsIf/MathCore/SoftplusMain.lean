import AsIf.MathCore.SoftplusModel
import AsIf.MathCore.SoftplusLog

/-! The branches of the C function `as_if_softplusf_cr`, and of `as_if_logsigmoidf_cr`, which calls it. -/

namespace AsIf.Softplus
open AsIf.Sweep (forceNat forceNat_eq)
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1

/-- `-|x|`. -/
def negAbs (x : W) : W := (x &&& 0x7fffffff#32) ||| 0x80000000#32

/-- `v*2^k`. -/
def scaled (v : DF) (k : W) : DF := ⟨fmul v.hi (scaleWord k), fmul v.lo (scaleWord k)⟩

/-- `1/9 - e/10 + e^2/11 - ... - e^5/14` in single precision. -/
def tail (eh : W) : W :=
  fmaf eh (fmaf eh (fmaf eh (fmaf eh (fmaf eh 0xbd924925#32 0x3d9d89d9#32) 0xbdaaaaab#32) 0x3dba2e8c#32) 0xbdcccccd#32)
    0x3de38e39#32

/-- One step of Horner's scheme with pairs. -/
def step (c p e : DF) : DF := asif_df_add c (asif_df_mul p e)

/-- `-1/2 + e/3 - e^2/4 + ...`. -/
def factor (e : DF) : DF :=
  step (DF.mk (fneg 0x3f000000#32) 0x00000000#32) (step (DF.mk 0x3eaaaaab#32 0xb22aaaab#32)
    (step (DF.mk 0xbe800000#32 0x00000000#32) (step (DF.mk 0x3e4ccccd#32 0xb14ccccd#32)
      (step (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (step (DF.mk 0x3e124925#32 0xb1db6db7#32)
        (asif_df_add_f (DF.mk 0xbe000000#32 0x00000000#32) (fmul e.hi (tail e.hi))) e) e) e) e) e) e

/-- `log(1 + e)` for a small `e`, by its series. -/
def bySeries (e : DF) : DF := asif_df_add e (asif_df_mul (asif_df_mul e e) (factor e))

/-- `log(1 + e)` for the other `e`, as `ln 2 * log2(1 + e)`. -/
def byLog (e : DF) : DF := asif_df_mul (asif_mc_log2_df (asif_df_add_f e 0x3f800000#32)) (DF.mk 0x3f317218#32 0xb102e308#32)

def logPart (x : W) (e : DF) : DF := cond (BitVec.ule 0x40000000#32 (x &&& 0x7fffffff#32)) (bySeries e) (byLog e)

/-- `x + l` for `x > 0` and `l` otherwise, rounded once. -/
def finish (x : W) (l : DF) : W :=
  cond (flt 0x00000000#32 x)
    (asif_mc_rto_add3 (asif_df_2sum x l.hi).hi (asif_df_2sum x l.hi).lo l.lo) (fadd l.hi l.lo)

/-- The exponential of `-|x|`. -/
def expPart (x : W) : DF :=
  scaled (asif_exp_df_scaled ⟨negAbs x, 0#32⟩).1 (asif_exp_df_scaled ⟨negAbs x, 0#32⟩).2

def ordinary (x : W) : W := finish x (logPart x (expPart x))

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_SOFTPLUS.map fun l => at1 l 0#32

/-- The function of `x`. `o` is the result of the ordinary branch. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (fle 0x418c0000#32 x) x <|
  cond (fle x (fneg 0x42d00000#32)) 0x00000000#32 <|
  cond (fle x (fneg 0x42180000#32)) (as_if_expf_cr x) <|
  cond ((((ASIF_BLOOM1_SOFTPLUS >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_SOFTPLUS >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_SOFTPLUS (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_SOFTPLUS (BitVec.ofNat 32 k)) 1#32)) none) 10 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_softplusf_cr x = body x (ordinary x) := by
  unfold as_if_softplusf_cr body ordinary finish logPart byLog bySeries factor step tail expPart scaled scaleWord negAbs
  rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (o : W) : body x o = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_high {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) (hi : fle 0x418c0000#32 x = true) (o : W) : body x o = x := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, hi, cond_t]

theorem of_low {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) (hi : fle 0x418c0000#32 x = false)
    (lo : fle x (fneg 0x42d00000#32) = true) (o : W) : body x o = 0#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, hi, cond_f, lo, cond_t]

theorem of_exp {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) (hi : fle 0x418c0000#32 x = false)
    (lo : fle x (fneg 0x42d00000#32) = false) (mid : fle x (fneg 0x42180000#32) = true) (o : W) :
    body x o = as_if_expf_cr x := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, hi, cond_f, lo, cond_f, mid, cond_t]

/-- The other inputs. -/
theorem of_middle {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) (hi : fle 0x418c0000#32 x = false)
    (lo : fle x (fneg 0x42d00000#32) = false) (mid : fle x (fneg 0x42180000#32) = false) (o : W) :
    body x o = cond ((((ASIF_BLOOM1_SOFTPLUS >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
        (ASIF_BLOOM2_SOFTPLUS >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (match search (fun k => cond (x == at1 (at2 ASIF_HARD_SOFTPLUS (BitVec.ofNat 32 k)) 0#32)
          (some (at1 (at2 ASIF_HARD_SOFTPLUS (BitVec.ofNat 32 k)) 1#32)) none) 10 with
        | some r => r
        | none => o) o := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, hi, cond_f, lo, cond_f, mid, cond_f]

theorem of_ordinary {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) (hi : fle 0x418c0000#32 x = false)
    (lo : fle x (fneg 0x42d00000#32) = false) (mid : fle x (fneg 0x42180000#32) = false) (soft : x ∉ hardWords) (o : W) :
    body x o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_SOFTPLUS (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_SOFTPLUS (BitVec.ofNat 32 k)) 1#32)) none) 10 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_SOFTPLUS (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 10).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_SOFTPLUS (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [of_middle h hi lo mid, none]
  exact Bool.cond_self _ _

/-! Fast versions for the kernel. -/

noncomputable def stepF (c p e : DF) (f : DF → Bool) : Bool := dfMulF p e fun m => dfAddF c m f

theorem stepF_eq (c p e : DF) (f : DF → Bool) : stepF c p e f = f (step c p e) := by
  rw [stepF, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def tailF (h : W) (f : W → Bool) : Bool :=
  fmaF h 0xbd924925#32 0x3d9d89d9#32 fun p => fmaF h p 0xbdaaaaab#32 fun p => fmaF h p 0x3dba2e8c#32 fun p =>
  fmaF h p 0xbdcccccd#32 fun p => fmaF h p 0x3de38e39#32 f

theorem tailF_eq (h : W) (f : W → Bool) : tailF h f = f (tail h) := by
  simp only [tailF, fmaF_eq]; rfl

noncomputable def bySeriesF (e : DF) (f : DF → Bool) : Bool :=
  tailF e.hi fun p => mulF e.hi p fun p => dfAddWordF ⟨0xbe000000#32, 0x00000000#32⟩ p fun p =>
  stepF ⟨0x3e124925#32, 0xb1db6db7#32⟩ p e fun p => stepF ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩ p e fun p =>
  stepF ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ p e fun p => stepF ⟨0xbe800000#32, 0x00000000#32⟩ p e fun p =>
  stepF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p e fun p => stepF ⟨0xbf000000#32, 0x00000000#32⟩ p e fun p =>
  dfMulF e e fun s => dfMulF s p fun p => dfAddF e p f

theorem bySeriesF_eq (e : DF) (f : DF → Bool) : bySeriesF e f = f (bySeries e) := by
  simp only [bySeriesF, tailF_eq, mulF_eq, dfAddWordF_eq, stepF_eq, dfMulF_eq, dfAddF_eq]
  unfold bySeries factor
  rw [show fneg 0x3f000000#32 = 0xbf000000#32 by decide]

/-- The logarithm for a reduced pair `m`, the cell `j` and the exponent `e`. -/
noncomputable def restF (m : DF) (j : Nat) (e : W) (f : DF → Bool) : Bool :=
  forceWord (ASIF_LOG2_INVC.getD j 0) fun c => dfMulWordF m c fun z => dfAddWordF z 0xbf800000#32 fun z =>
  fmaF z.hi 0x3e530bb1#32 0xbe76384f#32 fun p => mulF z.hi p fun p => dfAddWordF ⟨0x3e93bb63#32, 0xb2710640#32⟩ p fun p =>
  stepF ⟨0xbeb8aa3b#32, 0xb1a57060#32⟩ p z fun p => stepF ⟨0x3ef6384f#32, 0xb1717f01#32⟩ p z fun p =>
  stepF ⟨0xbf38aa3b#32, 0xb2257060#32⟩ p z fun p => stepF ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ p z fun p => dfMulF p z fun p =>
  forceWord (ASIF_LOG2_HI.getD j 0) fun a => forceWord (ASIF_LOG2_LO.getD j 0) fun b =>
  dfAddF ⟨a, b⟩ p fun p => dfAddWordF p e f

theorem restF_eq (m : DF) (j : Nat) (e : W) (f : DF → Bool) :
    restF m j e f = f (rest (reduced m (ASIF_LOG2_INVC.getD j 0)) j e) := by
  simp only [restF, forceWord_eq, dfMulWordF_eq, dfAddWordF_eq, fmaF_eq, mulF_eq, stepF_eq, dfMulF_eq, dfAddF_eq]
  unfold rest reduced
  rw [show fneg 0x3f800000#32 = 0xbf800000#32 by decide]
  rfl

/-- `asif_mc_log2_df` for `1 ≤ y.hi ≤ 2`. -/
noncomputable def log2F (y : DF) (f : DF → Bool) : Bool :=
  cond (Nat.beq y.hi.toNat 0x40000000)
    (mulF y.lo 0x3f000000#32 fun l => restF ⟨0x3f800000#32, l⟩ 0 0x3f800000#32 f)
    (Nat.beq (y.hi.toNat/2^23) 127 && forceNat (y.hi.toNat%2^23) fun m => forceNat ((m+2^16)/2^17) fun j =>
      mulF y.lo 0x3f800000#32 fun l => forceWord (Log2.significand m) fun h => restF ⟨h, l⟩ j 0#32 f)

theorem log2F_sound {y : DF} {f : DF → Bool} (h : log2F y f = true) : f (asif_mc_log2_df y) = true := by
  unfold log2F at h
  cases c : Nat.beq y.hi.toNat 0x40000000
  · rw [c, cond_f, Bool.and_eq_true, Nat.beq_eq, forceNat_eq, forceNat_eq, mulF_eq, forceWord_eq, restF_eq] at h
    rw [log2_low (m := y.hi.toNat%2^23) (by have := h.1; omega) (Nat.mod_lt _ (by decide))]
    exact h.2
  · rw [c, cond_t, mulF_eq, restF_eq] at h
    rw [log2_two (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true c))]
    exact h

noncomputable def byLogF (e : DF) (f : DF → Bool) : Bool :=
  dfAddWordF e 0x3f800000#32 fun y => log2F y fun l => dfMulF l ⟨0x3f317218#32, 0xb102e308#32⟩ f

theorem byLogF_sound {e : DF} {f : DF → Bool} (h : byLogF e f = true) : f (byLog e) = true := by
  rw [byLogF, dfAddWordF_eq] at h
  have h := log2F_sound h
  rwa [dfMulF_eq] at h

noncomputable def expPartF (x : W) (f : DF → Bool) : Bool :=
  forceWord (negAbs x) fun n => AsIf.Exp.argFast n fun a b => AsIf.Exp.powerFast a b fun m h l =>
  forceInt (m/64) fun k => forceWord (scaleWord (BitVec.ofInt 32 k)) fun w => mulF h w fun a => mulF l w fun b => f ⟨a, b⟩

theorem expPartF_sound {x : W} {f : DF → Bool} (h : expPartF x f = true) : f (expPart x) = true := by
  rw [expPartF, forceWord_eq, AsIf.Exp.argFast_eq] at h
  obtain ⟨m, -, e, ok⟩ := AsIf.Exp.powerFast_sound h
  rw [forceInt_eq, forceWord_eq, mulF_eq, mulF_eq, ← e, BitVec.ofInt_toInt] at ok
  unfold expPart scaled
  rw [AsIf.Exp.core_eq]
  exact ok

noncomputable def finishF (x : W) (l : DF) (f : Nat → Bool) : Bool :=
  cond (flt 0x00000000#32 x) (twoSumF x l.hi fun s => rtoF s.hi s.lo l.lo fun y => f y.toNat)
    (addF l.hi l.lo fun y => f y.toNat)

theorem finishF_eq (x : W) (l : DF) (f : Nat → Bool) : finishF x l f = f (finish x l).toNat := by
  unfold finishF finish
  cases flt 0x00000000#32 x
  · rw [cond_f, cond_f, addF_eq]
  · rw [cond_t, cond_t, twoSumF_eq, rtoF_eq]

noncomputable def ordinaryF (x : W) (f : Nat → Bool) : Bool :=
  expPartF x fun e => cond (BitVec.ule 0x40000000#32 (x &&& 0x7fffffff#32)) (bySeriesF e fun l => finishF x l f)
    (byLogF e fun l => finishF x l f)

theorem ordinaryF_sound {x : W} {f : Nat → Bool} (h : ordinaryF x f = true) : f (ordinary x).toNat = true := by
  have h := expPartF_sound h
  unfold ordinary logPart
  cases c : BitVec.ule 0x40000000#32 (x &&& 0x7fffffff#32)
  · rw [c, cond_f] at h
    rw [cond_f]
    have h := byLogF_sound h
    rwa [finishF_eq] at h
  · rw [c, cond_t, bySeriesF_eq, finishF_eq] at h
    rwa [cond_t]

/-! The function for `x ≤ -38`, where the C code calls `as_if_expf_cr`. -/

/-- `e^x`. -/
noncomputable def expAt (n d : Nat) : Make := fun R z f => Near.exp R n d (argumentAt z) f

end AsIf.Softplus
