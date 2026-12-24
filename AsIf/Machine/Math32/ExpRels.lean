import AsIf.Machine.Math32.Range
import AsIf.Machine.Math32.E1Tail

/-!
Rules for `as_if_exprelf_cr` between -32 and -30, where the code corrects the quotient `-1/x` with
the exact error of the reciprocal. The code has the function `asif_mc_recip_gap` inlined.
-/

namespace AsIf.Machine.ExpRels

open AsIf.MathCore Format Range32

variable {x : W} (h : Span.Is x [(0xc1f00000, 0xc1ffffff)])

section
include h

theorem nat : 0xc1f00000 ≤ x.toNat ∧ x.toNat ≤ 0xc1ffffff := by
  unfold Span.Is Span.mem Span.mem at h
  rw [Bool.or_false, Span.within_iff] at h
  exact h

/-- No argument there is a power of 2. -/
theorem mantissa : (x &&& 0x7fffff#32 == 0#32) = false := by
  have n := nat h
  rw [beq_eq_false_iff_ne]
  intro t
  have t := congrArg BitVec.toNat t
  rw [BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0#32).toNat = 0 from rfl] at t
  omega

theorem quotient : isNaN32 (fdiv 0xbf800000#32 x) = false := by
  have n := nat h
  have s : EFT.Lane.F.sign = 2147483648 := rfl
  have i : EFT.Lane.F.inf = 2139095040 := rfl
  have fx : EFT.Lane.finite x := show x.toNat % EFT.Lane.F.sign < EFT.Lane.F.inf by
    rw [s, i]; omega
  have nz : EFT.Lane.val x ≠ 0 := fun z => by
    have z := (val_zero_iff x).mp z
    rw [s] at z
    omega
  have one : EFT.Lane.finite 0xbf800000#32 :=
    show (0xbf800000#32 : W).toNat % 2147483648 < 2139095040 by decide
  obtain ⟨c, p⟩ := div_code one fx nz
  have bound := (Grid.round_correct EFT.Lane.F p
    (Grid.value EFT.Lane.F.n ((0xbf800000#32).toNat % EFT.Lane.F.sign) * 2^EFT.Lane.F.q)).1
  apply decide_eq_false
  change ¬ 2139095040 < (Real32.div 0xbf800000#32 x).toNat % 2147483648
  rw [c]
  rw [i] at bound
  unfold Format.pack
  rw [s] at bound ⊢
  split <;> omega
end

/-! ### The gap, with the operands of the product in both orders -/

theorem gap (q m : W) : (0xff000001#32 - (q &&& 0x7fffff#32) <<< 1) * m =
    0#32 - (((q &&& 0x7fffff#32) + 0x800000#32) * 2#32 - 1#32) * m := by
  rw [E1Tail.odd_factor, BitVec.mul_comm 2#32, BitVec.zero_sub, BitVec.zero_sub, BitVec.neg_mul]

theorem gap' (q m : W) : m * (0xff000001#32 - (q &&& 0x7fffff#32) <<< 1) =
    0#32 - m * (((q &&& 0x7fffff#32) + 0x800000#32) * 2#32 - 1#32) :=
  (BitVec.mul_comm ..).trans ((gap q m).trans (congrArg (0#32 - ·) (BitVec.mul_comm ..)))

theorem gap_a (q m : W) :
    (0xff000001#32 - lo (BitVec.setWidth 64 (BitVec.setWidth 23 (up q))) <<< 1) * m =
      0#32 - (((q &&& 0x7fffff#32) + 0x800000#32) * 2#32 - 1#32) * m := by
  rw [E1Tail.twice_a, gap]

theorem gap_a' (q m : W) :
    m * (0xff000001#32 - lo (BitVec.setWidth 64 (BitVec.setWidth 23 (up q))) <<< 1) =
      0#32 - m * (((q &&& 0x7fffff#32) + 0x800000#32) * 2#32 - 1#32) := by
  rw [E1Tail.twice_a, gap']

theorem gap_x (q m : W) : (0xff000001#32 - (q + q &&& 0xfffffe#32)) * m =
    0#32 - (((q &&& 0x7fffff#32) + 0x800000#32) * 2#32 - 1#32) * m := by
  rw [E1Tail.twice_x, gap]

theorem gap_x' (q m : W) : m * (0xff000001#32 - (q + q &&& 0xfffffe#32)) =
    0#32 - m * (((q &&& 0x7fffff#32) + 0x800000#32) * 2#32 - 1#32) := by
  rw [E1Tail.twice_x, gap']

end AsIf.Machine.ExpRels
