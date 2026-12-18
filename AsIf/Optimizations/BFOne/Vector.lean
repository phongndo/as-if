import AsIf.Optimizations.BFOne.LLVM

/-!
Expressions after `default<O3>` on the early lowering. In particular,
LLVM tightens the addend mask, folds a sign test to `icmp sgt -1`,
and inserts unsigned no-wrap flags on the shifts, add and truncation.
-/

namespace AsIf.BFOne
open Fused X86

def optimizedBit (add x : DWord) : DWord :=
  let z := add &&& 0x7fff0000
  let far := z != 0 && decide (z + 0x08000000 ≤ (x &&& 0x7fffffff))
  let same := (0xffffffff : DWord).slt (add ^^^ x)
  if far then (BitVec.ofBool same).setWidth 32 else (x >>> 16) &&& 1

def high (add x : DWord) : DWord := (x + 32767 + optimizedBit add x) >>> 16

theorem signed_test (x : DWord) :
    (0xffffffff : DWord).slt x = decide (x < 0x80000000) := by
  have h : x.toNat < 2^32 := x.isLt
  rw [BitVec.slt_eq_decide, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
    BitVec.lt_def, BitVec.toInt_eq_toNat_cond x]
  change -1 < (if 2 * x.toNat < 4294967296 then (x.toNat : Int) else ↑x.toNat - 4294967296) ↔
    x.toNat < 2147483648
  split <;> omega

theorem tighter (c : Word) :
    Odd.shiftIn c &&& 0x7fff0000 = Odd.shiftIn c &&& 0x7fffffff := by
  have h : (Odd.shiftIn c &&& 0x7fffffff).toNat = (Odd.shiftIn c).toNat % 0x80000000 :=
    Nat.and_two_pow_sub_one_eq_mod _ 31
  rw [BitVec.toNat_eq, h, BitVec.toNat_and, Odd.shiftIn_nat]
  change 65536 * c.toNat &&& 0x7fff0000 = _
  rw [Nat.mul_comm, show c.toNat * 65536 = c.toNat <<< 16 from (Nat.shiftLeft_eq _ 16).symm,
    show (0x7fff0000 : Nat) = 32767 <<< 16 by decide, ← Nat.shiftLeft_and_distrib,
    Nat.shiftLeft_eq, show c.toNat &&& 32767 = c.toNat % 32768 from
      Nat.and_two_pow_sub_one_eq_mod _ 15]
  omega

theorem optimized_eq (c : Word) (x : DWord) :
    optimizedBit (Odd.shiftIn c) x = bit (Odd.shiftIn c) x := by
  simp only [optimizedBit, tighter, signed_test, BitVec.xor_comm (Odd.shiftIn c), bit, small]
  rfl

def shiftOK (x : DWord) (k : Nat) := x.toNat * 2^k < 2^32
def addOK (x y : DWord) := x.toNat + y.toNat < 2^32
def truncOK (x : DWord) := x.toNat < 2^16

theorem optimized_correct {a b c : Word} {n : DWord} (hn : permitted a b c n) :
    allowed .bfloat16 a.toNat b.toNat c.toNat (n.toNat/65536) ∧
    (let x := rn n a b c
     let u := Odd.shiftIn c
     let y := high u x
     shiftOK (a.setWidth 32) 16 ∧ shiftOK (b.setWidth 32) 16 ∧ shiftOK (c.setWidth 32) 16 ∧
     addOK (u &&& 0x7fff0000) 0x08000000 ∧ truncOK y ∧
     (y.setWidth 16).toNat =
       fma .bfloat16 .nearest (n.toNat/65536) (read .bfloat16 a.toNat)
         (read .bfloat16 b.toNat) (read .bfloat16 c.toNat)) := by
  have shift (w : Word) : shiftOK (w.setWidth 32) 16 := by
    have h := w.isLt
    rw [shiftOK, BitVec.toNat_setWidth_of_le (by decide)]
    omega
  obtain ⟨h,eq⟩ := ir_correct hn
  refine ⟨h, shift _, shift _, shift _, ?_, ?_, ?_⟩
  · rw [addOK, BitVec.toNat_and]
    have bound : (Odd.shiftIn c).toNat &&& (0x7fff0000 : DWord).toNat ≤ 0x7fff0000 :=
      Nat.and_le_right
    change _ + 134217728 < _
    omega
  · rw [truncOK, high, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^16)).mpr
      (BitVec.isLt (w := 32) _)
  · rw [high, optimized_eq]
    exact eq

end AsIf.BFOne
