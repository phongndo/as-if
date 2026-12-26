import AsIf.Semantics.Observation
import AsIf.Optimizations.BFOne.Bits

/-!
Which information survives an ordinary binary32 FMA on BF16 operands?
The caller wants the single-rounded BF16 word. The sign and exponent of
the addend together with the wide result can be ambiguous. One extra bit
computed from the addend and that result suffices. This bound is on the
amount of information retained, not the cost of computing it.
-/

namespace AsIf.BFOne

open Observation X86 Fused

def reference (n : DWord) (a b c : Word) :=
  fma .bfloat16 .nearest (BF16.spec n) (read .bfloat16 a.toNat)
    (read .bfloat16 b.toNat) (read .bfloat16 c.toNat)

/-- Fix both factors. The addend can still be either +0 or the least
positive subnormal. They give the very same wide midpoint. -/
theorem missing_bit :
    ¬ ∃ r, Forces
      (fun c : Word => rn 0x7fc00000 0x3fc0 0x3f83 c = 0x3fc48000 ∧ c.toNat / 128 = 0)
      (reference 0x7fc00000 0x3fc0 0x3f83) r := by
  apply collision (x := 0) (y := 1)
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Keep the existing tie increment as a single bit. -/
def hint (x : DWord) (c : Word) : Bool := decide ((bit (Odd.shiftIn c) x).toNat = 1)

def recover (x : DWord) (up : Bool) : Word :=
  let y := if 0x7f800000 < (x &&& 0x7fffffff) then (x >>> 16) ||| 64
           else (x + 32767 + (if up then 1 else 0)) >>> 16
  y.setWidth 16

private theorem recover_eq (x : DWord) (c : Word) :
    recover x (hint x c) = bits (Odd.shiftIn c) x := by
  have le : (bit (Odd.shiftIn c) x).toNat ≤ 1 := by rw [bit_eq]; exact bump_bound ..
  have eq : (if hint x c then (1 : DWord) else 0) = bit (Odd.shiftIn c) x := by
    unfold hint
    split
    · rename_i h
      exact BitVec.eq_of_toNat_eq (of_decide_eq_true h).symm
    · rename_i h
      have ne := of_decide_eq_false (Bool.eq_false_iff.mpr h)
      apply BitVec.eq_of_toNat_eq
      change 0 = _
      omega
  unfold recover bits
  rw [eq]

/-- Every triple consistent with the retained word and bit gives this
answer. `n` supplies the wide NaN when the FMA has a NaN result. -/
theorem one_bit {n : DWord} (hn : Odd.wideNaN n) (x : DWord) (up : Bool) :
    Forces (fun t : Word × Word × Word =>
      rn n t.1 t.2.1 t.2.2 = x ∧ hint x t.2.2 = up)
      (fun t => reference n t.1 t.2.1 t.2.2) (recover x up).toNat := by
  rintro ⟨a, b, c⟩ ⟨rfl, rfl⟩
  rw [recover_eq]
  exact (lane_correct hn a b c).2.symm

/-- The input itself realizes the information retained by the decoder. -/
theorem recover_actual {n : DWord} (hn : Odd.wideNaN n) (a b c : Word) :
    let x := rn n a b c
    (recover x (hint x c)).toNat = reference n a b c :=
  (one_bit hn (rn n a b c) (hint (rn n a b c) c) (a, b, c) ⟨rfl, rfl⟩).symm

end AsIf.BFOne
