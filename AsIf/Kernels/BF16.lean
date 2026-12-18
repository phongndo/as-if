/-!
Contract on raw encodings. Round to nearest, ties to even, including
subnormals. Quiet NaNs and keep their sign and upper payload. No ambient
floating-point state enters the contract. The proof below covers the
integer identity; connecting object code to it is a separate obligation.
-/

namespace AsIf.BF16

def spec (x : BitVec 32) : Nat :=
  let hi := x.toNat / 65536
  let lo := x.toNat % 65536
  let magnitude := x.toNat % 0x80000000
  if magnitude > 0x7f800000 then hi ||| 0x40
  else if lo > 0x8000 ∨ (lo = 0x8000 ∧ hi % 2 = 1) then hi + 1
  else hi

def biasShift (x : BitVec 32) : Nat :=
  let hi := x.toNat / 65536
  let sum := (x.toNat + 0x7fff + hi % 2) % 0x100000000
  if x.toNat % 0x80000000 > 0x7f800000 then hi ||| 0x40 else sum / 65536

theorem biasShift_eq_spec (x : BitVec 32) : biasShift x = spec x := by
  have h : x.toNat < 0x100000000 := x.isLt
  simp only [spec, biasShift]
  split
  · rfl
  · have sign : x.toNat / 0x80000000 ≤ 1 := by omega
    have noWrap : x.toNat + 0x7fff + x.toNat / 65536 % 2 < 0x100000000 := by
      omega
    rw [Nat.mod_eq_of_lt noWrap]
    split <;> omega

-- The least BF16 subnormal is exactly representable in binary32.
example : spec 0x00010000 = 0x0001 := by decide +kernel
example : spec 0x3f808000 = 0x3f80 := by decide +kernel
example : spec 0x3f818000 = 0x3f82 := by decide +kernel
example : spec 0xff800001 = 0xffc0 := by decide +kernel

end AsIf.BF16
