import AsIf.Machine.Math64.SeriesBlocks

/-!
The arithmetic of the functions of `kernels/math64/trig_side.h` that work on numbers of `n` limbs, for
both machines: the numbers of terms and the sizes that the code computes.
-/

namespace AsIf.Machine

open AsIf.Math64 AsIf.Machine.Sym

namespace Pi

/-! ### The numbers of terms of the two series -/

theorem terms14 {n : W64} (lt : n.toNat < 2^57) : (n * 14#64).toNat = 14*n.toNat := by
  rw [BitVec.toNat_mul]
  show n.toNat * 14 % 2^64 = _
  omega

theorem terms5 {n : W64} (lt : n.toNat < 2^57) : (n * 5#64).toNat = 5*n.toNat := by
  rw [BitVec.toNat_mul]
  show n.toNat * 5 % 2^64 = _
  omega

theorem x86_terms (n : W64) : Bi.sub.eval (Bi.sub.eval (Bi.shl.eval n 4#64) n) n = n * 14#64 := by
  show n <<< 4 - n - n = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

theorem lea5 (n : W64) : Bi.add.eval n (Bi.shl.eval n 2#64) = n * 5#64 := by
  show n + n <<< 2 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

end Pi

/-! ### The sizes -/

theorem twice {n : W64} (lt : n.toNat < 2^57) : (n + n).toNat = 2*n.toNat := by
  rw [BitVec.toNat_add]; omega

theorem shl_one (n : W64) : Bi.shl.eval n 1#64 = n + n := by
  show n <<< 1 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The place of the integer part, as x86-64 computes it. -/
theorem below {n : W64} (n0 : 0 < n.toNat) : (n + 0xffffffffffffffff#64).toNat = n.toNat - 1 := by
  rw [BitVec.toNat_add]
  show (n.toNat + 0xffffffffffffffff) % 2^64 = _
  omega

/-! ### 32-bit words -/

namespace Half

/-- A 32-bit argument that the code copies. -/
theorem lo_clear (x : W64) : lo ((Un.zext 32).eval x) = lo x :=
  BitVec.setWidth_setWidth_of_le _ (by decide)

/-- A 32-bit result that the code copies. -/
theorem clear_up (x : W) : (Un.zext 32).eval (up x) = up x :=
  congrArg up (BitVec.setWidth_setWidth_of_le _ (by decide) : lo (up x) = x)

theorem small (x : W) : (up x).toNat < 2^32 := by
  show (BitVec.setWidth 64 x).toNat < _
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) x.isLt

/-- `test` of a 32-bit argument. -/
theorem ne (c : W64) :
    (Bi.eq.eval ((Un.zext 32).eval c) 0#64 == 0#64) = (lo c != 0#32) := by
  have e : ((Un.zext 32).eval c == 0#64) = (lo c == 0#32) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    show up (lo c) = 0#64 ↔ _
    refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    have := congrArg BitVec.toNat h
    apply BitVec.eq_of_toNat_eq
    rw [show (up (lo c)).toNat = (lo c).toNat % 2^64 from BitVec.toNat_setWidth ..] at this
    have := (lo c).isLt
    simp only [BitVec.toNat_ofNat] at *
    omega
  show ((cond ((Un.zext 32).eval c == 0#64) 1#64 0#64 : W64) == 0#64) = !(lo c == 0#32)
  rw [e]
  cases lo c == 0#32 <;> rfl

end Half

end AsIf.Machine
