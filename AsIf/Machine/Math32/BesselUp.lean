import AsIf.Machine.Math32.Bessel

/-!
More rules for the binary32 Bessel functions, for inputs from 1 on. There the exponent is not
negative, and the rules for words write the shift with a sign as one without.
-/

namespace AsIf.Machine.Math32.BesselUp

open AsIf.MathCore

/-- For each exponent from 127 on, with the sign. -/
theorem even_all : ∀ e : Fin 512, BitVec.ult (BitVec.ofNat 32 e.val) 127#32 = false →
    (BitVec.ofNat 32 e.val - (BitVec.ofNat 32 e.val - 127#32) >>> 1 * 2#32) <<< 23 =
      (BitVec.ofNat 32 e.val <<< 23 - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  decide +kernel

theorem even_small {e : W} (small : e.toNat < 512) (h : BitVec.ult e 127#32 = false) :
    (e - (e - 127#32) >>> 1 * 2#32) <<< 23 =
      (e <<< 23 - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  have g := even_all ⟨_, small⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at g
  exact g h

theorem even_exponent {x : W} (h : BitVec.ult (x >>> 23 &&& 255#32) 127#32 = false) :
    ((x >>> 23 &&& 255#32) - ((x >>> 23 &&& 255#32) - 127#32) >>> 1 * 2#32) <<< 23 =
      ((x >>> 23 <<< 23 &&& 0x7f800000#32) - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  rw [Bessel.field]
  refine even_small ?_ h
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem even_positive {x : W} (h : BitVec.ult (x >>> 23) 127#32 = false) :
    (x >>> 23 - (x >>> 23 - 127#32) >>> 1 * 2#32) <<< 23 =
      (x >>> 23 <<< 23 - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  refine even_small ?_ h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- The same with the fraction. The bits of `m` are joined first, so this is about a sum. -/
theorem left {x : W} (f : W) (h : BitVec.ult (x >>> 23 &&& 255#32) 127#32 = false) :
    ((x >>> 23 &&& 255#32) - ((x >>> 23 &&& 255#32) - 127#32) >>> 1 * 2#32) <<< 23 + f =
      ((x >>> 23 <<< 23 &&& 0x7f800000#32) - 0x3f800000#32 &&& 0x800000#32) + f + 0x3f800000#32 :=
  by
  rw [even_exponent h, BitVec.add_assoc, BitVec.add_comm _ f, BitVec.add_assoc]

theorem right {x : W} (f : W) (h : BitVec.ult (x >>> 23 &&& 255#32) 127#32 = false) :
    f + ((x >>> 23 &&& 255#32) - ((x >>> 23 &&& 255#32) - 127#32) >>> 1 * 2#32) <<< 23 =
      f + ((x >>> 23 <<< 23 &&& 0x7f800000#32) - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 :=
  by
  rw [even_exponent h, BitVec.add_assoc]

/-- The same where the sign is known to be 0. -/
theorem left' {x : W} (f : W) (h : BitVec.ult (x >>> 23) 127#32 = false) :
    (x >>> 23 - (x >>> 23 - 127#32) >>> 1 * 2#32) <<< 23 + f =
      (x >>> 23 <<< 23 - 0x3f800000#32 &&& 0x800000#32) + f + 0x3f800000#32 := by
  rw [even_positive h, BitVec.add_assoc, BitVec.add_comm _ f, BitVec.add_assoc]

theorem right' {x : W} (f : W) (h : BitVec.ult (x >>> 23) 127#32 = false) :
    f + (x >>> 23 - (x >>> 23 - 127#32) >>> 1 * 2#32) <<< 23 =
      f + (x >>> 23 <<< 23 - 0x3f800000#32 &&& 0x800000#32) + 0x3f800000#32 := by
  rw [even_positive h, BitVec.add_assoc]

/-- `-k - 1` in one instruction. -/
theorem not_shift (a : W) (n : Nat) : ~~~(a >>> n) = -(a >>> n) - 1#32 := by
  rw [BitVec.not_eq_neg_add]
theorem not_sshift (a : W) (n : Nat) : ~~~(a.sshiftRight n) = -(a.sshiftRight n) - 1#32 := by
  rw [BitVec.not_eq_neg_add]

/-! ### `y1` of a small number, where the result is `-2 / (π x)` -/

/-- An exponent below -129, as the code tests it with a carry. -/
theorem below_range (a : W) :
    BitVec.ult (up a + 129#64) 0x100000000#64 = BitVec.ult a 0xffffff7f#32 := by
  have l := a.isLt
  have u : (up a).toNat = a.toNat := by
    unfold up; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans l (by decide))
  rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.ult_iff_lt, BitVec.lt_def, BitVec.lt_def,
    BitVec.toNat_add, u, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The same for the exponent of a subnormal number. -/
theorem subnormal_below (x : W) :
    BitVec.ult (0xffffff8a#32 - clz x) 0xffffff7f#32 = BitVec.ult 11#32 (clz x) := by
  have h : (clz x).toNat ≤ 31 := by rw [clz_eq]; exact Nat.sub_le ..
  rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.ult_iff_lt, BitVec.lt_def, BitVec.lt_def,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The result for the one fraction with a tie. -/
theorem tie_sub (y : W) : 0xbed89169#32 - (0xc5000000#32 - y) = y - 0x6276e97#32 := by
  have l := y.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

end AsIf.Machine.Math32.BesselUp
