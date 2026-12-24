import AsIf.MathCore.AlgTools
import AsIf.Machine.Math32.Word

/-!
# Rules for the binary32 Bessel functions

`as_if_i0f_cr` and its relatives split `|x| = 2^(2k) * m` with `1 ≤ m < 4`. The C source computes
`m` and `k` from the exponent; the compilers clear and set the bits of the exponent in place.
-/

namespace AsIf.Machine.Math32.Bessel

open AsIf.MathCore

/-- The exponent field, in place. -/
theorem field (x : W) : x >>> 23 <<< 23 &&& 0x7f800000#32 = (x >>> 23 &&& 255#32) <<< 23 := by
  rw [BitVec.shiftLeft_and_distrib]
  rfl

/-- For each exponent, with the sign. -/
theorem even_all : ∀ e : Fin 512,
    (BitVec.ofNat 32 e.val - (BitVec.ofNat 32 e.val - 127#32).sshiftRight 1 * 2#32) <<< 23 =
      (BitVec.ofNat 32 e.val <<< 23 - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  decide +kernel

/-- The exponent of `m`, which is 0 or 1. -/
theorem even_small {e : W} (small : e.toNat < 512) :
    (e - (e - 127#32).sshiftRight 1 * 2#32) <<< 23 =
      (e <<< 23 - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  have h := even_all ⟨_, small⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h

theorem even_exponent (x : W) :
    ((x >>> 23 &&& 255#32) - ((x >>> 23 &&& 255#32) - 127#32).sshiftRight 1 * 2#32) <<< 23 =
      ((x >>> 23 <<< 23 &&& 0x7f800000#32) - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  rw [field]
  refine even_small ?_
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem even_positive (x : W) : (x >>> 23 - (x >>> 23 - 127#32).sshiftRight 1 * 2#32) <<< 23 =
    (x >>> 23 <<< 23 - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  refine even_small ?_
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- The same with the fraction. The bits of `m` are joined first, so this is about a sum. -/
theorem even_left (x f : W) :
    ((x >>> 23 &&& 255#32) - ((x >>> 23 &&& 255#32) - 127#32).sshiftRight 1 * 2#32) <<< 23 + f =
      ((x >>> 23 <<< 23 &&& 0x7f800000#32) - 0x3f800000#32 &&& 0x800000#32) + f + 0x3f800000#32 :=
  by rw [even_exponent, BitVec.add_assoc, BitVec.add_comm _ f, BitVec.add_assoc]

theorem even_right (x f : W) :
    f + ((x >>> 23 &&& 255#32) - ((x >>> 23 &&& 255#32) - 127#32).sshiftRight 1 * 2#32) <<< 23 =
      f + ((x >>> 23 <<< 23 &&& 0x7f800000#32) - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 :=
  by rw [even_exponent, BitVec.add_assoc]

/-- The same where the sign is known to be 0. -/
theorem even_left' (x f : W) : (x >>> 23 - (x >>> 23 - 127#32).sshiftRight 1 * 2#32) <<< 23 + f =
    (x >>> 23 <<< 23 - 0x3f800000#32 &&& 0x800000#32) + f + 0x3f800000#32 := by
  rw [even_positive, BitVec.add_assoc, BitVec.add_comm _ f, BitVec.add_assoc]

theorem even_right' (x f : W) : f + (x >>> 23 - (x >>> 23 - 127#32).sshiftRight 1 * 2#32) <<< 23 =
    f + (x >>> 23 <<< 23 - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  rw [even_positive, BitVec.add_assoc]

/-- The compilers subtract `b` and 1 in one step. -/
theorem add_not (a b : W) : a + ~~~b = a - b - 1#32 := by
  rw [BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]

theorem not_add (a b : W) : ~~~b + a = a - b - 1#32 := by
  rw [BitVec.add_comm, add_not]

/-! ## `as_if_k1f_cr` and `as_if_k1ef_cr`

Here `x` is below 2, so its exponent has no bit above the seven of 127. -/

/-- Without `omega`: the kernel would count up to the constant. -/
theorem neg_sub_clz (a : W) : 0#32 - (0xffffff8a#32 - a) = a + 118#32 := by
  rw [BitVec.zero_sub, BitVec.neg_sub, show -0xffffff8a#32 = 118#32 by decide, BitVec.add_comm]

theorem zero_sub (a : W) : 0#32 - a = -a := BitVec.zero_sub a

theorem or_one {x : W} (h : BitVec.ult x 0x40000000#32 = true) :
    x ||| 0x3f800000#32 = (x &&& 0x7fffff#32) + 0x3f800000#32 := by
  have h : x.toNat < 2^30 := of_decide_eq_true h
  have none : (x &&& 0x7fffff#32) &&& 0x3f800000#32 = 0#32 := by
    rw [BitVec.and_assoc]; exact BitVec.and_zero
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ none]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and]
  have m : ∀ i < 32, (0x3f800000#32).getLsbD i = (decide (23 ≤ i) && decide (i < 30)) := by decide
  have l : ∀ i < 32, (0x7fffff#32).getLsbD i = decide (i < 23) := by decide
  rw [m i hi, l i hi]
  by_cases a : i < 23
  · rw [decide_eq_true a, Bool.and_true]
  by_cases b : i < 30
  · rw [decide_eq_true b, decide_eq_true (by omega : 23 ≤ i)]
    simp only [Bool.and_true, Bool.or_true]
  · have z : x.getLsbD i = false := by
      rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [z, Bool.false_and]

theorem xor_all : ∀ e : Fin 128,
    BitVec.ofNat 32 e.val ^^^ 127#32 = 127#32 - BitVec.ofNat 32 e.val := by
  decide +kernel

theorem xor_exponent {x : W} (h : BitVec.ult x 0x40000000#32 = true) :
    x >>> 23 ^^^ 127#32 = 127#32 - x >>> 23 := by
  have h : x.toNat < 2^30 := of_decide_eq_true h
  have small : (x >>> 23).toNat < 128 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have g := xor_all ⟨_, small⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using g

/-! ## `asif_digamma_ge1_df`

The compilers divide the constants of the asymptotic series. `divFast` is `fdiv` in a form that
the kernel can compute. -/

theorem quotient {a b c : W} (h : Nat.beq (Alg.divFast a b).toNat c.toNat = true) : fdiv a b = c :=
  (Alg.divFast_eq a b).symm.trans (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))

theorem quotient1 : fdiv 0xbf800000#32 0x41400000#32 = 0xbdaaaaab#32 :=
  quotient (by decide +kernel)
theorem quotient2 : fdiv 0x442cc000#32 0x46fff000#32 = 0x3caccacd#32 :=
  quotient (by decide +kernel)
theorem quotient3 : fdiv 0xbf800000#32 0x43040000#32 = 0xbbf83e10#32 :=
  quotient (by decide +kernel)
theorem quotient4 : fdiv 0x3f800000#32 0x43700000#32 = 0x3b888889#32 :=
  quotient (by decide +kernel)
theorem quotient5 : fdiv 0xbf800000#32 0x437c0000#32 = 0xbb820821#32 :=
  quotient (by decide +kernel)
theorem quotient6 : fdiv 0x3f800000#32 0x42f00000#32 = 0x3c088889#32 :=
  quotient (by decide +kernel)
end AsIf.Machine.Math32.Bessel
