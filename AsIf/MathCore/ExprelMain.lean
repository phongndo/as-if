import AsIf.MathCore.SoftplusMain
import AsIf.MathCore.SiluMain

/-! The branches of the C function `as_if_exprelf_cr`, and `(e^x - 1)/x` as a maker. -/

namespace AsIf.Exprel
open AsIf.Sweep (forceNat forceNat_eq)
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1
open Softplus (scaled)

/-- `1/120 + x/720 + x^2/5040 + x^3/40320` in single precision. -/
def tail (x : W) : W :=
  fmaf x (fmaf x (fmaf x 0x37d00d01#32 0x39500d01#32) 0x3ab60b61#32) 0x3c088889#32

/-- `1/24 + x*tail`. -/
def fourth (x : W) : DF := asif_df_add_f ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ (fmul x (tail x))

/-- `1/6 + x/24 + ...`. -/
def third (x : W) : DF := asif_df_add ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ (asif_df_mul_f (fourth x) x)

/-- `1/2 + x/6 + ...`. -/
def second (x : W) : DF := asif_df_add ⟨0x3f000000#32, 0x00000000#32⟩ (asif_df_mul_f (third x) x)

/-- `1 + x/2 + x^2/6 + ...`. -/
def first (x : W) : DF := asif_df_add_f (asif_df_mul_f (second x) x) 0x3f800000#32

/-- The result for `|x| < 1/32`. -/
def near (x : W) : W := fadd (first x).hi (first x).lo

/-- The quotient `-1/x` for `x ≤ -30`, or the word below it if a midpoint lies between it and `(e^x - 1)/x`. -/
def adjust (x q : W) : W :=
  cond ((flt (fneg 0x42000000#32) x) && ((asif_mc_recip_gap (asif_mc_sig (x &&& 0x7fffffff#32)) q 0#32) == 1#32))
    (q - 1#32) q

def below (x : W) : W := adjust x (fdiv (fneg 0x3f800000#32) x)

/-- The quotient `(v*2^k - 1)/x`. -/
def middle (x : W) (v : DF) (k : W) : DF :=
  asif_df_div (asif_df_add_f (scaled v k) (fneg 0x3f800000#32)) ⟨x, 0x00000000#32⟩

/-- The result from the exponential `v*2^k`. From 30 on the 1 is left out. -/
def far (x : W) (v : DF) (k : W) : W :=
  cond ((!((x &&& 0x80000000#32) != 0)) && (fle 0x41f00000#32 x))
    (asif_mc_scale_df_pow2 (asif_df_div v ⟨x, 0x00000000#32⟩) k) (fadd (middle x v k).hi (middle x v k).lo)

def outcome (x : W) : W :=
  cond (((x &&& 0x80000000#32) != 0) && (fle x (fneg 0x41f00000#32))) (below x)
    (far x (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2)

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_EXPREL.map fun l => at1 l 0#32

/-- The function of `x`. `s` is the result for `|x| < 1/32`, and `o` the other one. -/
def body (x s o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) 0x3f800000#32 <|
  cond ((x &&& 0x7fffffff#32) == 0x7f800000#32) (cond ((x &&& 0x80000000#32) != 0) 0x00000000#32 x) <|
  cond ((!((x &&& 0x80000000#32) != 0)) && (fle 0x42ba999a#32 x)) 0x7f800000#32 <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32) (fadd 0x3f800000#32 (fmul 0x3f000000#32 x)) <|
  cond (((((at1 ASIF_BLOOM1_EXPREL (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_EXPREL (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
      1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_EXPREL (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_EXPREL (BitVec.ofNat 32 k)) 1#32)) none) 38 with
      | some r => r
      | none => cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3d000000#32) s o)
    (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3d000000#32) s o)

theorem unfolded (x : W) : as_if_exprelf_cr x = body x (near x) (outcome x) := by
  unfold as_if_exprelf_cr body near first second third fourth tail outcome below adjust far middle scaled scaleWord
  rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (s o : W) : body x s o = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) (s o : W) : body x s o = 0x3f800000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_true h, cond_t]

/-- The tests on the class pass. -/
theorem of_finite {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x7f800000) (s o : W) : body x s o =
    cond ((!decide (2^31 ≤ x.toNat)) && (fle 0x42ba999a#32 x)) 0x7f800000#32 (cond (decide (x.toNat % 2^31 < 0x33000000))
      (fadd 0x3f800000#32 (fmul 0x3f000000#32 x)) <|
      cond (((((at1 ASIF_BLOOM1_EXPREL (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
          ((at1 ASIF_BLOOM2_EXPREL (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
          1#32) != 0#32)
        (match search (fun k => cond (x == at1 (at2 ASIF_HARD_EXPREL (BitVec.ofNat 32 k)) 0#32)
            (some (at1 (at2 ASIF_HARD_EXPREL (BitVec.ofNat 32 k)) 1#32)) none) 38 with
          | some r => r
          | none => cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3d000000#32) s o)
        (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3d000000#32) s o)) := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, Silu.mag_inf,
    decide_eq_false (by omega), cond_f, mag_below, sign_test]
  rfl

theorem of_high {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x7f800000) (pos : x.toNat < 2^31)
    (hi : fle 0x42ba999a#32 x = true) (s o : W) : body x s o = 0x7f800000#32 := by
  rw [of_finite h0 h, decide_eq_false (by omega), hi]; rfl

theorem high_test {x : W} (hi : x.toNat < 2^31 → fle 0x42ba999a#32 x = false) :
    ((!decide (2^31 ≤ x.toNat)) && (fle 0x42ba999a#32 x)) = false := by
  by_cases c : 2^31 ≤ x.toNat
  · rw [decide_eq_true c]; rfl
  · rw [hi (by omega), Bool.and_false]

theorem of_tiny {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x33000000)
    (hi : x.toNat < 2^31 → fle 0x42ba999a#32 x = false) (s o : W) :
    body x s o = fadd 0x3f800000#32 (fmul 0x3f000000#32 x) := by
  rw [of_finite h0 (by omega), high_test hi, cond_f, decide_eq_true h, cond_t]

/-- The inputs outside the table. -/
theorem of_ordinary {x : W} (h0 : 0x33000000 ≤ x.toNat % 2^31) (h : x.toNat % 2^31 < 0x7f800000)
    (hi : x.toNat < 2^31 → fle 0x42ba999a#32 x = false) (soft : x ∉ hardWords) (s o : W) :
    body x s o = cond (decide (x.toNat % 2^31 < 0x3d000000)) s o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_EXPREL (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_EXPREL (BitVec.ofNat 32 k)) 1#32)) none) 38 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_EXPREL (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 38).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_EXPREL (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [of_finite (by omega) h, high_test hi, cond_f, decide_eq_false (by omega), cond_f, none, mag_below]
  exact Bool.cond_self _ _

/-! Fast versions for the kernel. -/

noncomputable def nearF (x : W) (f : Nat → Bool) : Bool :=
  fmaF x 0x37d00d01#32 0x39500d01#32 fun t => fmaF x t 0x3ab60b61#32 fun t => fmaF x t 0x3c088889#32 fun t =>
  mulF x t fun t => dfAddWordF ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ t fun p => dfMulWordF p x fun p =>
  dfAddF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ p fun p => dfMulWordF p x fun p =>
  dfAddF ⟨0x3f000000#32, 0x00000000#32⟩ p fun p => dfMulWordF p x fun p => dfAddWordF p 0x3f800000#32 fun r =>
  addF r.hi r.lo fun y => f y.toNat

theorem nearF_eq (x : W) (f : Nat → Bool) : nearF x f = f (near x).toNat := by
  simp only [nearF, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulWordF_eq, dfAddF_eq, addF_eq]
  rfl

noncomputable def farF (x : W) (k : Int) (h l : W) (f : W → Bool) : Bool :=
  cond ((!((x &&& 0x80000000#32) != 0)) && (fle 0x41f00000#32 x))
    (dfDivF ⟨h, l⟩ ⟨x, 0x00000000#32⟩ fun q => scaleF q.hi q.lo k f)
    (forceWord (scaleWord (BitVec.ofInt 32 k)) fun w => mulF h w fun a => mulF l w fun b =>
      dfAddWordF ⟨a, b⟩ (fneg 0x3f800000#32) fun e => dfDivF e ⟨x, 0x00000000#32⟩ fun q => addF q.hi q.lo f)

theorem farF_sound {x : W} {v : DF} {k : W} {f : W → Bool} (h : farF x k.toInt v.hi v.lo f = true) :
    f (far x v k) = true := by
  unfold farF at h
  unfold far
  cases c : ((!((x &&& 0x80000000#32) != 0)) && (fle 0x41f00000#32 x))
  · rw [c, cond_f, forceWord_eq, mulF_eq, mulF_eq, dfAddWordF_eq, dfDivF_eq, addF_eq, BitVec.ofInt_toInt] at h
    rw [cond_f]
    exact h
  · rw [c, cond_t, dfDivF_eq] at h
    rw [cond_t]
    exact scaleF_sound h

noncomputable def outcomeF (x : W) (f : W → Bool) : Bool :=
  cond (((x &&& 0x80000000#32) != 0) && (fle x (fneg 0x41f00000#32)))
    (divF (fneg 0x3f800000#32) x fun q => forceWord (adjust x q) f)
    (AsIf.Exp.argFast x fun a b => AsIf.Exp.powerFast a b fun m h l => forceInt (m/64) fun k => farF x k h l f)

theorem outcomeF_sound {x : W} {f : W → Bool} (h : outcomeF x f = true) : f (outcome x) = true := by
  unfold outcomeF at h
  unfold outcome
  cases c : (((x &&& 0x80000000#32) != 0) && (fle x (fneg 0x41f00000#32)))
  · rw [c, cond_f, AsIf.Exp.argFast_eq] at h
    obtain ⟨m, -, e, ok⟩ := AsIf.Exp.powerFast_sound h
    rw [forceInt_eq, ← e] at ok
    rw [cond_f, AsIf.Exp.core_eq]
    exact farF_sound ok
  · rw [c, cond_t, divF_eq, forceWord_eq] at h
    rw [cond_t]
    exact h

/-- The check of either branch: `|x| < 1/32` when `low` is set. -/
noncomputable def branchF (low : Bool) (x : W) (f : Nat → Bool) : Bool :=
  cond low (nearF x f) (outcomeF x fun y => f y.toNat)

theorem branchF_sound {low : Bool} {x : W} {f : Nat → Bool} (h : branchF low x f = true) :
    f (cond low (near x) (outcome x)).toNat = true := by
  cases low
  · exact outcomeF_sound h
  · rw [branchF, cond_t, nearF_eq] at h; exact h

/-! The real function, as a maker. -/

/-- `-x`. -/
def opposite (z : Int) : Near := ⟨[-(z*((2^20 : Nat) : Int)), -((2^100 : Nat) : Int)], 0⟩

/-- `(e^x - 1)/x`: the series for `|x| < 1/32`, otherwise `(1 - e^x)/(-x)` for `x < 0`, and `2^k*(e^x/2^k - 2^-k)/x` for `x > 0`,
where `2^(100-k)` stands for the power of 2 with an error of at most 1. -/
noncomputable def exprelAt (n d : Nat) : Make := fun R z f =>
  cond (Nat.blt z.natAbs (2^75))
    (forceNat (norm R (argumentAt z).p) fun s => Nat.ble s (2^100) &&
      horner R n (argumentAt z) (d+2) 2 fun w =>
      Near.hold ⟨w.p, w.e + s^(d+3)*2/(2^(100*(d+2))*fact (d+4)) + 1⟩ fun w => f w 0) <|
  cond (decide (z < 0))
    (Near.exp R n d (argumentAt z) fun U k => decide (k ≤ 0) &&
      Near.hold (Softplus.shift k U) fun u => Near.sub (const ((2^100 : Nat) : Int)) u fun N =>
      Near.div R n N (opposite z) fun q => f q 0)
    (Near.exp R n d (argumentAt z) fun U k => decide (0 ≤ k) &&
      Near.sub U ⟨[((2^(100-k.toNat) : Nat) : Int)], 1⟩ fun N => Near.div R n N (argumentAt z) fun q => f q k)

end AsIf.Exprel
