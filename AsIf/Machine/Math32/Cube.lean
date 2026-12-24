import AsIf.Machine.Math32.Cases
import AsIf.MathCore.Source

/-!
Rules for `as_if_rcbrtf_cr`. The exponent plus 150 is divided by 3 with a multiplication. The result
is a word to which the code adds an exponent, so the float before it must be a number.
-/

namespace AsIf.Machine.Cube

open AsIf.MathCore Range32

/-! ### A rounded sum with an odd last bit is a number -/

theorem rto_sum (a b c : W) : ∃ t, asif_mc_rto_add3 a b c = fadd a t ∧ (t = fadd b c ∨
    (fadd b c &&& 1#32 = 0#32 ∧ fadd b c &&& 0x7fffffff#32 ≠ 0#32 ∧
      (t = fadd b c + 1#32 ∨ t = fadd b c - 1#32))) := by
  unfold asif_mc_rto_add3 asif_df_2sum
  dsimp only
  generalize fadd b c = s
  generalize fadd (fsub b _) _ = r
  cases feq r 0#32 with
  | true => exact ⟨s, rfl, .inl rfl⟩
  | false =>
    cases h : (s &&& 1#32 == 0#32) && s &&& 0x7fffffff#32 != 0#32 with
    | false => exact ⟨s, rfl, .inl rfl⟩
    | true =>
      rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      cases flt 0#32 s == flt 0#32 r with
      | true => exact ⟨_, rfl, .inr ⟨h.1, h.2, .inl rfl⟩⟩
      | false => exact ⟨_, rfl, .inr ⟨h.1, h.2, .inr rfl⟩⟩

theorem next_key {s t : W} (h0 : s &&& 1#32 = 0#32) (h1 : s &&& 0x7fffffff#32 ≠ 0#32)
    (h : (Abs.num (-0x7c000000) 0x7c000000).Has s) (e : t = s + 1#32 ∨ t = s - 1#32) :
    (Abs.num (-0x7c000001) 0x7c000001).Has t := by
  have lt := s.isLt
  have h0 : s.toNat % 2 = 0 := by
    have := congrArg BitVec.toNat h0
    rwa [BitVec.toNat_and, show (1#32).toNat = 2^1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
  have h1 : s.toNat % 2^31 ≠ 0 := fun g => h1 (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2^31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact g))
  obtain ⟨-, k0, k1⟩ := h
  have ks := key_eq s
  have kt := key_eq t
  have b : -0x7c000001 ≤ key t ∧ key t ≤ 0x7c000001 := by
    rcases e with e | e
    · have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl] at e
      split at ks <;> split at kt <;> omega
    · have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl] at e
      split at ks <;> split at kt <;> omega
  refine ⟨nan_iff.mpr ?_, b⟩
  change (-0x7f800000 : Int) ≤ _ ∧ _ ≤ (0x7f800000 : Int)
  omega

/-- No operand is above `2^120`. -/
theorem rto_number {a b c : W} (ha : Span.Is a [(0, 0x7b800000), (0x80000000, 0xfb800000)])
    (hb : Span.Is b [(0, 0x7b800000), (0x80000000, 0xfb800000)])
    (hc : Span.Is c [(0, 0x7b800000), (0x80000000, 0xfb800000)]) :
    isNaN32 (asif_mc_rto_add3 a b c) = false := by
  have s : (Abs.num (-0x7c000000) 0x7c000000).Has (fadd b c) :=
    addRange_has (hull_has hb) (hull_has hc)
  obtain ⟨t, e, o⟩ := rto_sum a b c
  have ht : (Abs.num (-0x7c000001) 0x7c000001).Has t := by
    rcases o with rfl | ⟨h0, h1, o⟩
    · exact ⟨s.1, by have := s.2.1; omega, by have := s.2.2; omega⟩
    · exact next_key h0 h1 s o
  rw [e]
  exact (show (Abs.num (-0x7c400001) 0x7c400001).Has (fadd a t) from
    addRange_has (hull_has ha) ht).1

/-! ### The division by 3 -/

theorem third {e : W} (h : Span.Is e [(0, 0x7fff)]) :
    BitVec.sshiftRight (e * 0xaaab#32) 17 = (e * 0xaaab#32) >>> 17 := by
  have h : e.toNat ≤ 0x7fff := by
    unfold Span.Is Span.mem Span.mem at h
    rw [Bool.or_false, Span.within_iff] at h
    exact h.2
  have m : (e * 0xaaab#32).msb = false := by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not, BitVec.toNat_mul,
      show (0xaaab#32).toNat = 0xaaab from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  exact BitVec.sshiftRight_eq_of_msb_false m

/-! ### The rest of the division, in the form that the definition has -/

section
variable (q y : W)
theorem rest_add : q - q <<< 2 + y = y - q * 3#32 := by bv_omega
theorem rest_test : (y + 23#32 == q * 3#32) = (y - q * 3#32 == 0xffffffe9#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; bv_omega
theorem rest_zero : (q - q <<< 2 - y == 0xffffffe0#32) =
    (0xffffff8a#32 - y - q * 3#32 == 0xffffff6a#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; bv_omega
theorem rest_one : (q - q <<< 2 - y == 0xffffffe1#32) =
    (0xffffff8a#32 - y - q * 3#32 == 0xffffff6b#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; bv_omega
end

/-- AArch64 has no branch between subnormal and normal numbers, so the proof has it at the start. -/
theorem by_kind (x : W) {P : Prop}
    (h : Span.Is x [(0, 0), (0x7f800000, 0x80000000), (0xff800000, 0xffffffff)] → P)
    (a : Span.Is x [(1, 0x7fffff), (0x80000001, 0x807fffff)] → P)
    (b : Span.Is x [(0x800000, 0x7f7fffff), (0x80800000, 0xff7fffff)] → P) : P := by
  have := x.isLt
  by_cases h1 : 1 ≤ x.toNat ∧ x.toNat ≤ 0x7fffff ∨ 0x80000001 ≤ x.toNat ∧ x.toNat ≤ 0x807fffff
  · refine a ?_
    unfold Span.Is Span.mem Span.mem Span.mem
    rw [Bool.or_false, Bool.or_eq_true, Span.within_iff, Span.within_iff]
    exact h1
  by_cases h2 : 0x800000 ≤ x.toNat ∧ x.toNat ≤ 0x7f7fffff ∨
      0x80800000 ≤ x.toNat ∧ x.toNat ≤ 0xff7fffff
  · refine b ?_
    unfold Span.Is Span.mem Span.mem Span.mem
    rw [Bool.or_false, Bool.or_eq_true, Span.within_iff, Span.within_iff]
    exact h2
  refine h ?_
  unfold Span.Is Span.mem Span.mem Span.mem Span.mem
  rw [Bool.or_false, Bool.or_eq_true, Bool.or_eq_true, Span.within_iff, Span.within_iff,
    Span.within_iff]
  omega

end AsIf.Machine.Cube
