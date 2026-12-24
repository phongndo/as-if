import AsIf.Machine.Math32.Word

/-!
Rules for the code of the binary32 logarithms: the exponent of a word stays in its place, a mask has
only the bits that can be set, a number below the normal ones is shifted to the left, and the index
of a table comes from the first bits of the fraction.
-/

namespace AsIf.Machine.Math32.Logs

open AsIf.MathCore

/-- Two masks do the same to `a < 2^k` if they have the same last `k` bits. -/
theorem mask_same {a m n : W} (k : Nat) (h : a.toNat < 2^k)
    (e : ∀ i < 32, i < k → m.getLsbD i = n.getLsbD i) : a &&& m = a &&& n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases g : i < k
  · rw [e i hi g]
  · have : a.getLsbD i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [this, Bool.false_and, Bool.false_and]

theorem field_up (a : W) : a >>> 23 <<< 23 = a &&& 0xff800000#32 := by
  have m : ∀ i < 32, (0xff800000#32).getLsbD i = decide (23 ≤ i) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, m i hi, BitVec.getLsbD_ushiftRight,
    decide_eq_true hi, Bool.true_and]
  by_cases g : 23 ≤ i
  · rw [decide_eq_true g, decide_eq_false (by omega : ¬ i < 23), show 23 + (i - 23) = i by omega,
      Bool.and_true]; rfl
  · rw [decide_eq_false g, decide_eq_true (by omega : i < 23), Bool.and_false]; rfl

theorem field_31 {a : W} (h : BitVec.ult a 0x80000000#32 = true) :
    a &&& 0x7f800000#32 = a &&& 0xff800000#32 :=
  mask_same 31 (of_decide_eq_true h) (by decide)

theorem field_28 {a : W} (h : BitVec.ult a 0x10000000#32 = true) :
    a &&& 0xf800000#32 = a &&& 0xff800000#32 :=
  mask_same 28 (of_decide_eq_true h) (by decide)

/-- A count of zeros is a byte. -/
theorem clz_byte (a : W) : clz a &&& 0xffffff00#32 = 0#32 := by
  have h := (Word32.within_iff.mp (Word32.clz_31 a)).2
  rw [mask_same (n := 0#32) 8 (Nat.lt_of_le_of_lt h (by decide)) (by decide), BitVec.and_zero]

/-- Below the normal numbers, or not. -/
theorem by_normal {a : W} {G : Prop}
    (yes : Span.Is a [(0, 0x7fffff)] → BitVec.ult a 0x800000#32 = true → G)
    (no : Span.Is a [(0x800000, 0xffffffff)] → BitVec.ult a 0x800000#32 = false → G) : G := by
  have := a.isLt
  cases h : BitVec.ult a 0x800000#32 with
  | true =>
    exact yes (Word32.within_iff.mpr ⟨Nat.zero_le _, Nat.le_pred_of_lt (of_decide_eq_true h)⟩) h
  | false => exact no (Word32.within_iff.mpr ⟨Nat.not_lt.mp (of_decide_eq_false h), by omega⟩) h

/-! ### The index of a table -/

/-- The first 7 bits of the fraction. -/
def top (v : W) : W := v >>> 16 &&& 127#32

theorem top_nat (v : W) : (top v).toNat = v.toNat / 2^16 % 2^7 := by
  unfold top
  rw [BitVec.toNat_and, show (127#32).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem fraction_nat (v : W) : (v &&& 0x7fffff#32).toNat = v.toNat % 2^23 := by
  rw [BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem top_x (v : W) : v >>> 15 &&& 254#32 = top v <<< 1 := by
  have m : ∀ i < 32, (254#32).getLsbD i = (decide (1 ≤ i) && decide (i < 8)) := by decide
  have n : ∀ i < 32, (127#32).getLsbD i = decide (i < 7) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold top
  rw [BitVec.getLsbD_and, m i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, n (i-1) (by omega),
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and]
  by_cases g : 1 ≤ i
  · rw [decide_eq_true g, decide_eq_false (by omega : ¬ i < 1), show 16 + (i-1) = 15 + i by omega,
      show decide (i - 1 < 7) = decide (i < 8) from decide_eq_decide.mpr (by omega)]; rfl
  · rw [decide_eq_false g, decide_eq_true (by omega : i < 1)]; exact Bool.and_false _

theorem top_a (v : W) : v &&& 0x7f0000#32 = top v <<< 16 := by
  have m : ∀ i < 32, (0x7f0000#32).getLsbD i = (decide (16 ≤ i) && decide (i < 23)) := by decide
  have n : ∀ i < 32, (127#32).getLsbD i = decide (i < 7) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold top
  rw [BitVec.getLsbD_and, m i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, n (i-16) (by omega),
    BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and]
  by_cases g : 16 ≤ i
  · rw [decide_eq_true g, decide_eq_false (by omega : ¬ i < 16), show 16 + (i-16) = i by omega,
      show decide (i - 16 < 7) = decide (i < 23) from decide_eq_decide.mpr (by omega)]; rfl
  · rw [decide_eq_false g, decide_eq_true (by omega : i < 16)]; exact Bool.and_false _

/-- Bits below the 24th do not depend on the upper half of a register. -/
theorem low_x (u : W64) : lo (u >>> 15) &&& 254#32 = lo u >>> 15 &&& 254#32 := by
  have m : ∀ i < 32, (254#32).getLsbD i = (decide (1 ≤ i) && decide (i < 8)) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold lo
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, m i hi, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hi,
    Bool.true_and]
  by_cases g : i < 8
  · rw [decide_eq_true (by omega : 15 + i < 32), Bool.true_and]
  · rw [decide_eq_false g, Bool.and_false, Bool.and_false, Bool.and_false]

/-- The index as x86-64 computes it. -/
theorem index_x (v : W) :
    ((v >>> 15 &&& 254#32) + 2#32) >>> 2 = ((v &&& 0x7fffff#32) + 0x10000#32) >>> 17 := by
  have t := top_nat v
  have f := fraction_nat v
  have := v.isLt
  rw [top_x]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    t, f, show (2#32).toNat = 2 from rfl, show (0x10000#32).toNat = 0x10000 from rfl]
  omega

/-- The index as AArch64 computes it. -/
theorem index_a (v : W) :
    ((v &&& 0x7f0000#32) + 0x10000#32) >>> 17 = ((v &&& 0x7fffff#32) + 0x10000#32) >>> 17 := by
  have t := top_nat v
  have f := fraction_nat v
  have := v.isLt
  rw [top_a]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    t, f, show (0x10000#32).toNat = 0x10000 from rfl]
  omega

theorem or_mask (a b m : W) : (a ||| b) &&& m = a &&& m ||| b &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_and, Bool.and_or_distrib_right]

/-- The same with an exponent in front of the fraction. -/
theorem index_x' (v : W) :
    ((v >>> 15 &&& 255#32) + 0x7f00#32) &&& 254#32 = v >>> 15 &&& 254#32 := by
  have g : (v >>> 15 &&& 255#32) + 0x7f00#32 = (v >>> 15 &&& 255#32) ||| 0x7f00#32 := by
    refine BitVec.add_eq_or_of_and_eq_zero _ _ ?_
    rw [BitVec.and_assoc, show 255#32 &&& 0x7f00#32 = 0#32 from rfl, BitVec.and_zero]
  rw [g, or_mask, BitVec.and_assoc, show 255#32 &&& 254#32 = 254#32 from rfl,
    show 0x7f00#32 &&& 254#32 = 0#32 from rfl, BitVec.or_zero]

theorem index_a' (v : W) :
    ((v &&& 0x7fffff#32) + 0x3f800000#32) &&& 0x7f0000#32 = v &&& 0x7f0000#32 := by
  have g : (v &&& 0x7fffff#32) + 0x3f800000#32 = (v &&& 0x7fffff#32) ||| 0x3f800000#32 := by
    refine BitVec.add_eq_or_of_and_eq_zero _ _ ?_
    rw [BitVec.and_assoc, show 0x7fffff#32 &&& 0x3f800000#32 = 0#32 from rfl, BitVec.and_zero]
  rw [g, or_mask, BitVec.and_assoc,
    show 0x7fffff#32 &&& 0x7f0000#32 = 0x7f0000#32 from rfl,
    show 0x3f800000#32 &&& 0x7f0000#32 = 0#32 from rfl, BitVec.or_zero]

/-- The amount of the shift of a number below the normal ones. -/
theorem clz_24 (a : W) (h : BitVec.ule 8#32 (clz a) = true) :
    clz a + 24#32 &&& 31#32 = clz a - 8#32 := by
  have l : 8 ≤ (clz a).toNat := of_decide_eq_true h
  have u := (Word32.within_iff.mp (Word32.clz_31 a)).2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (31#32).toNat = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_add, BitVec.toNat_sub, show (24#32).toNat = 24 from rfl,
    show (8#32).toNat = 8 from rfl]
  omega

/-! ### Numbers -/

/-- A word below `2^31` is the same number with and without a sign. -/
theorem ofUInt_small (a : W) (h : BitVec.ult a 0x80000000#32 = true) : ofUInt a = ofInt a := by
  have l : a.toNat < 2^31 := of_decide_eq_true h
  unfold ofUInt ofInt
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]

/-- `-e*ln2 - l` in both ways to write it. -/
theorem minus_both (a b : W) :
    fsub (fmul a 0xbf317218#32) b = fsub (fneg b) (fmul a 0x3f317218#32) := by
  rw [show fmul a 0xbf317218#32 = fnmul a 0x3f317218#32 by
    rw [← fmul_fneg_right]; rfl]
  change fadd _ _ = fadd _ _
  rw [fadd_comm, fadd_product_2]
  rfl

end AsIf.Machine.Math32.Logs

namespace AsIf.Machine

open AsIf.MathCore

/-- `a - (b - t)` for an `a` that is not `-0`. -/
theorem fsub_fsub_lit (a b t : W) (n : a ≠ 0x80000000#32) :
    fsub a (fsub b t) = fadd a (fsub t b) := (fadd_fsub a t b n).symm

namespace Simproc
open Lean Meta Simp

/-- `a - (-c - t)` for a constant `c` is `a + (t + c)`. -/
simproc_decl flipMinus (fsub _ (fsub (BitVec.ofNat _ _) _)) := fun e => do
  let #[a, y] := e.getAppArgs | return .continue
  let #[b, t] := y.getAppArgs | return .continue
  let some k := lit? b | return .continue
  unless k > 0x80000000 do return .continue
  let some n ← notMinus? a | return .continue
  let h := mkAppN (mkConst ``fsub_fsub_lit) #[a, b, t, n]
  let some (_, _, r) := (← inferType h).eq? | return .continue
  return .visit { expr := r, proof? := h }

attribute [machine_float] flipMinus

end Simproc

end AsIf.Machine
