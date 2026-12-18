import AsIf.Float.Grid
import AsIf.Kernels.BF16

/-!
Interpret the integer specification independently of the implementation.
Both formats have bias 127 and eight exponent bits. In units of 2⁻¹⁴⁹,
the decoded magnitudes of binary32 and BF16 are `single` and `bfloat`.
`bfloat 0x7f80` denotes the virtual successor 2¹²⁸ for deciding overflow;
the corresponding output bits encode infinity.
-/

namespace AsIf.BF16

def single (magnitude : Nat) := Grid.value 0x800000 magnitude
def bfloat (magnitude : Nat) := 65536 * Grid.value 128 magnitude

theorem bfloat_increasing {i j : Nat} (h : i < j) : bfloat i < bfloat j :=
  (Nat.mul_lt_mul_left (by decide : 0 < 65536)).mpr (Grid.increasing (by decide) h)

theorem finite (x : BitVec 32) (h : x.toNat % 0x80000000 < 0x7f800000) :
    spec x / 0x8000 = x.toNat / 0x80000000 ∧
    spec x % 0x8000 ≤ 0x7f80 ∧
    Grid.NearestEven bfloat (single (x.toNat % 0x80000000)) (spec x % 0x8000) := by
  have bound : x.toNat < 0x100000000 := x.isLt
  have sign : x.toNat / 0x80000000 ≤ 1 := by omega
  have bits :
      spec x / 0x8000 = x.toNat / 0x80000000 ∧ spec x % 0x8000 ≤ 0x7f80 ∧
      spec x % 0x8000 = Grid.narrow 65536 (x.toNat % 0x80000000) := by
    simp only [spec, Grid.narrow]
    split <;> try omega
    split <;> split <;> omega
  refine ⟨bits.1, bits.2.1, ?_⟩
  rw [bits.2.2]
  exact Grid.narrow_correct (n := 128) (d := 65536) (by decide) (by decide) _

theorem infinity (x : BitVec 32) (h : x.toNat % 0x80000000 = 0x7f800000) :
    spec x = x.toNat / 0x80000000 * 0x8000 + 0x7f80 := by
  simp only [spec]
  split <;> try omega
  split <;> omega

theorem quiet_fields (u : Nat) :
    u ||| 0x40 = u / 128 * 128 + 64 + u % 64 := by
  have top : (u ||| 64) / 128 = u / 128 := by
    rw [show 128 = 2^7 from rfl, Nat.or_div_two_pow, show 64 / 2^7 = 0 from rfl,
      Nat.or_zero]
  have low : (u ||| 64) % 64 = u % 64 := by
    change (u ||| 64) % 2^6 = u % 2^6
    rw [Nat.or_mod_two_pow, show 64 % 2^6 = 0 from rfl, Nat.or_zero]
  have q : (u ||| 64) / 64 % 2 = 1 := by
    change (u ||| 64) / 2^6 % 2 = 1
    rw [Nat.or_div_two_pow, Nat.or_mod_two_eq_one]
    exact Or.inr rfl
  omega

/-- Preserve sign, all-ones exponent and six payload bits. Force quiet. -/
theorem nan (x : BitVec 32) (h : x.toNat % 0x80000000 > 0x7f800000) :
    spec x = x.toNat / 0x80000000 * 0x8000 + 0x7fc0 + x.toNat / 65536 % 64 := by
  simp only [spec, h, ite_true, quiet_fields]
  omega

theorem fits (x : BitVec 32) : spec x < 65536 := by
  have : x.toNat < 0x100000000 := x.isLt
  have sign : x.toNat / 0x80000000 ≤ 1 := by omega
  rcases Nat.lt_trichotomy (x.toNat % 0x80000000) 0x7f800000 with h | h | h
  · have := (finite x h).1
    omega
  · rw [infinity x h]; omega
  · rw [nan x h]; omega

end AsIf.BF16
