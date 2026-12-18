import AsIf.X86.Convert
import AsIf.Kernels.BF16Correct

/-!
Recover gradual underflow on hardware with hard-wired denormals-are-zero.
Move exponent-zero words up one binade by integer addition. The first
normal binade has the same spacing as the subnormals, and the translation
by 128 retained codes preserves parity. Subtract *after* rounding, even
when rounding carried into the next exponent.
-/

namespace AsIf.BF16

open X86

theorem hardware (x : DWord) :
    (neBF16 x).toNat =
      if x.toNat % 0x80000000 < 0x800000 then x.toNat / 0x80000000 * 0x8000
      else spec x := by
  have bound : x.toNat < 0x100000000 := x.isLt
  have payload : x.toNat / 65536 ||| 64 < 65536 :=
    Nat.or_lt_two_pow (n := 16) (by omega) (by decide)
  rw [← biasShift_eq_spec]
  simp only [neBF16, BitVec.toNat_ofNat, show 2^16 = 65536 from rfl, biasShift,
    ← Nat.add_assoc]
  split
  · split <;> omega
  · split
    · split <;> split <;> try omega
      all_goals split <;> omega
    · split <;> try omega
      split <;> omega

/-- Exact applicability condition for an unchecked hardware conversion.
It is safe on signed zeros and even some *nonzero* subnormals. -/
theorem mismatch (x : DWord) :
    (neBF16 x).toNat ≠ spec x ↔
      0x8000 < x.toNat % 0x80000000 ∧ x.toNat % 0x80000000 < 0x800000 := by
  have bound : x.toNat < 0x100000000 := x.isLt
  have sign : x.toNat / 0x80000000 ≤ 1 := by omega
  rw [hardware]
  split
  · simp only [spec]
    split <;> try omega
    split <;> omega
  · omega

def tiny (x : DWord) := (x &&& 0x7f800000) == 0

theorem tiny_iff (x : DWord) : tiny x = true ↔ x.toNat % 0x80000000 < 0x800000 := by
  have high : (x.toNat &&& 0x7f800000) / 0x800000 = x.toNat / 0x800000 % 256 := by
    change (x.toNat &&& 0x7f800000) / 2^23 = _
    rw [Nat.and_div_two_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have low : (x.toNat &&& 0x7f800000) % 0x800000 = 0 := by
    change (x.toNat &&& 0x7f800000) % 2^23 = 0
    rw [Nat.and_mod_two_pow, show 0x7f800000 % 2^23 = 0 from rfl, Nat.and_zero]
  have div : x.toNat / 0x800000 / 256 = x.toNat / 0x80000000 := Nat.div_div_eq_div_mul ..
  simp only [tiny, beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_and]
  change x.toNat &&& 0x7f800000 = 0 ↔ _
  omega

def raiseTiny (x : DWord) : DWord := if tiny x then x + 0x800000 else x
def restore (mask : Bool) (y : Word) : Word := if mask then y - 128 else y

theorem lift_correct (x : DWord) :
    (restore (tiny x) (neBF16 (raiseTiny x))).toNat = spec x := by
  have bound : x.toNat < 0x100000000 := x.isLt
  have sign : x.toNat / 0x80000000 ≤ 1 := by omega
  simp only [restore, raiseTiny, tiny_iff]
  split
  · have lift : (x + 0x800000).toNat = x.toNat + 0x800000 :=
      BitVec.toNat_add_of_lt (by change x.toNat + 0x800000 < 0x100000000; omega)
    have normal : 0x800000 ≤ (x + 0x800000).toNat % 0x80000000 := by omega
    have shift : spec (x + 0x800000) = spec x + 128 := by
      simp only [spec, lift]
      split <;> try omega
      split <;> split <;> try omega
      all_goals split <;> omega
    rw [BitVec.toNat_sub, hardware, ite_eq_right (Nat.not_lt.mpr normal), shift]
    have := fits x
    change (65536 - 128 + (spec x + 128)) % 65536 = _
    omega
  · rw [hardware]; split <;> first | rfl | omega

end AsIf.BF16
