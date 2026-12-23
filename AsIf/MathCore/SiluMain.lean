import AsIf.MathCore.Sigmoid1Main

/-! The branches of the C function `as_if_siluf_cr`. The ordinary branch is that of `sigmoidf` with the numerator `x`. -/

namespace AsIf.Silu
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1

/-- The result for `|x| < 2^-125`: half of the significand, where a tie goes up for `x > 0` and down for `x < 0`. -/
def halved (x : W) : W :=
  let ax : W := (x &&& 0x7fffffff#32)
  let sign : W := (x &&& 0x80000000#32)
  (let half : W := (ax >>> 1)
  let half :=
    cond (((ax &&& 1#32) != 0#32) && (sign == 0#32))
      (let half := (half + 1#32)
      half)
      (half)
  (sign ||| half))

/-- The result for `2^-24 ≤ |x| < 1/16`: `x/2 + x^2/4 + x^4*p(x^2)`, rounded once. -/
def small (x : W) : W :=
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

/-- Passes on the magnitude of a result that must have the sign `neg`. -/
def signed (neg : Bool) (f : Nat → Bool) (y : W) : Bool :=
  cond neg (Nat.ble (2^31) y.toNat && f (y.toNat - 2^31)) (f y.toNat)

noncomputable def smallF (neg : Bool) (x : W) (f : Nat → Bool) : Bool :=
  twoProdF x x fun x2 => mulF x2.hi 0x3e800000#32 fun qh => mulF x2.lo 0x3e800000#32 fun ql =>
  mulF x 0x3f000000#32 fun h => twoSumF h qh fun s => dfMulF x2 x2 fun x4 =>
  fmaF x2.hi 0x37b327a4#32 0xb95d0dd1#32 fun poly => mulF x2.hi poly fun m =>
  dfAddWordF ⟨0x3b088889#32, 0xaeeeeeef#32⟩ m fun p => dfMulF p x2 fun p =>
  dfAddF ⟨0xbcaaaaab#32, 0x302aaaab#32⟩ p fun p => dfMulF p x4 fun corr => twoSumF s.lo ql fun t1 =>
  twoSumF t1.hi corr.hi fun t2 => addF t1.lo t2.lo fun a => addF a corr.lo fun tail =>
  rtoF s.hi t2.hi tail (signed neg f)

theorem smallF_eq (neg : Bool) (x : W) (f : Nat → Bool) : smallF neg x f = signed neg f (small x) := by
  simp only [smallF, mulF_eq, twoSumF_eq, twoProdF_eq, fmaF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq, addF_eq, rtoF_eq]
  rfl

noncomputable def ordinaryF (neg : Bool) (x : W) (f : Nat → Bool) : Bool := outcomeF x x (signed neg f)

/-! The branches. -/

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_SILU.map fun l => at1 l 0#32

/-- The function of `x`. `s` is the result for a small `|x|`, and `o` the ordinary one. -/
def body (x s o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) x <|
  cond ((x &&& 0x7fffffff#32) == 0x7f800000#32) (cond ((x &&& 0x80000000#32) != 0) 0x80000000#32 x) <|
  cond (fle 0x418c0000#32 x) x <|
  cond (fle x (fneg 0x42de0000#32)) 0x80000000#32 <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x1000000#32) (halved x) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33800000#32) (fmul x 0x3f000000#32) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3d800000#32) s <|
  cond ((((ASIF_BLOOM1_SILU >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_SILU >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_SILU (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_SILU (BitVec.ofNat 32 k)) 1#32)) none) 9 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_siluf_cr x = body x (small x) (outcome x x) := by
  rw [← inline_core]
  unfold as_if_siluf_cr body small halved quotient lowDen highDen scaleWord
  rfl

theorem mag_inf (x : W) : ((x &&& 0x7fffffff#32) == 0x7f800000#32) = decide (x.toNat % 2^31 = 0x7f800000) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← mag_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (s o : W) : body x s o = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) (s o : W) : body x s o = x := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_true h, cond_t]

/-- The first three tests fail. -/
theorem of_number {x : W} (h : x.toNat % 2^31 < 0x7f800000) (h0 : x.toNat % 2^31 ≠ 0) (s o : W) : body x s o =
    cond (fle 0x418c0000#32 x) x (cond (fle x (fneg 0x42de0000#32)) 0x80000000#32 <|
      cond (BitVec.ult (x &&& 0x7fffffff#32) 0x1000000#32) (halved x) <|
      cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33800000#32) (fmul x 0x3f000000#32) <|
      cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3d800000#32) s <|
      cond ((((ASIF_BLOOM1_SILU >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
          (ASIF_BLOOM2_SILU >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
        (match search (fun k => cond (x == at1 (at2 ASIF_HARD_SILU (BitVec.ofNat 32 k)) 0#32)
            (some (at1 (at2 ASIF_HARD_SILU (BitVec.ofNat 32 k)) 1#32)) none) 9 with
          | some r => r
          | none => o) o) := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, mag_inf,
    decide_eq_false (by omega), cond_f]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x : W} (hi : fle 0x418c0000#32 x = false) (lo : fle x (fneg 0x42de0000#32) = false)
    (h1 : 0x3d800000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x7f800000) (soft : x ∉ hardWords) (s o : W) :
    body x s o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_SILU (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_SILU (BitVec.ofNat 32 k)) 1#32)) none) 9 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_SILU (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 9).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_SILU (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [of_number h2 (by omega), hi, cond_f, lo, cond_f, mag_below, decide_eq_false (by change ¬ _ < 0x1000000; omega),
    cond_f, mag_below, decide_eq_false (by change ¬ _ < 0x33800000; omega), cond_f, mag_below,
    decide_eq_false (by change ¬ _ < 0x3d800000; omega), cond_f, none]
  exact Bool.cond_self _ _

/-! The magnitude of the real function, as a maker. -/

/-- `|x|/(1 + e^-x)`, for the sign `neg` of `x`. -/
noncomputable def siluAt (neg : Bool) (n d : Nat) : Make := fun R z f =>
  sigmoidAt n d R z fun S k =>
  Near.mul R n (cond neg ⟨[-(z*((2^20 : Nat) : Int)), -((2^100 : Nat) : Int)], 0⟩ (argumentAt z)) S fun F => f F k

end AsIf.Silu
