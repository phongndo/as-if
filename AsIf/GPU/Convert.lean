import AsIf.GPU.Dispatch

namespace AsIf.GPU

/-- The arithmetic shared by the SPIR-V and RDNA 2 programs.
Both additions wrap. NaNs select a quieted copy of the upper half of
the *original* operand, including when the unused sum wraps. -/
def convert (x : Word) : Word :=
  let hi := x >>> 16
  let rounded := (x + 0x7fff + (hi &&& 1)) >>> 16
  if (x &&& 0x7fffffff).toNat > 0x7f800000 then hi ||| 64 else rounded

theorem convert_eq (x : Word) : convert x = encode x := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_eq, ← BF16.biasShift_eq_spec]
  have mag : (x &&& 0x7fffffff).toNat = x.toNat % 0x80000000 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 31
  have parity : ((x >>> 16) &&& (1 : Word)).toNat = x.toNat / 65536 % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod (x.toNat / 65536) 1
  simp only [convert, mag, BF16.biasShift]
  split
  · rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
      BitVec.toNat_add, Nat.mod_add_mod, parity]
    rfl

theorem rounded (x : Word) (h : x.toNat % 0x80000000 < 0x7f800000) :
    (convert x).toNat / 0x8000 = x.toNat / 0x80000000 ∧
    (convert x).toNat % 0x8000 ≤ 0x7f80 ∧
    Grid.NearestEven BF16.bfloat (BF16.single (x.toNat % 0x80000000))
      ((convert x).toNat % 0x8000) := by
  rw [convert_eq, encode_eq]
  exact BF16.finite x h

end AsIf.GPU
