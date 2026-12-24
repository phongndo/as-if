import AsIf.Machine.Math32.Exps
import AsIf.Machine.Math32.Word

/-!
Rules for the functions that take the logarithm of an exponential, or take it from the bits of a
float.
-/

namespace AsIf.Machine.ExpFacts

open AsIf.MathCore

theorem sub_sign (a : W) : a - 0x80000000#32 = fneg a := by
  apply BitVec.eq_of_toNat_eq
  have z : 2^31 ≤ (fneg a).toNat ↔ ¬ 2^31 ≤ a.toNat := EFT.Lane.neg_zero_iff a
  have m : (fneg a).toNat % 2^31 = a.toNat % 2^31 := by
    rw [show (fneg a).toNat = a.toNat ^^^ 2^31 from BitVec.toNat_xor .., Nat.xor_mod_two_pow,
      Nat.mod_self, Nat.xor_zero]
  have := (fneg a).isLt
  have := a.isLt
  rw [BitVec.toNat_sub, show (0x80000000#32 : W).toNat = 2147483648 from rfl]
  omega

/-- `-2^k` as x86-64 computes it. -/
theorem neg_scale (k : W) : k <<< 23 - 0x40800000#32 = fneg (k <<< 23 + 0x3f800000#32) := by
  rw [← sub_sign]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add,
    show (0x3f800000#32 : W).toNat = 1065353216 from rfl,
    show (0x80000000#32 : W).toNat = 2147483648 from rfl,
    show (0x40800000#32 : W).toNat = 1082130432 from rfl]
  omega

theorem sign_xor (a s : W) : (a &&& 0x80000000#32 ^^^ s) - 0x80000000#32 =
    s ^^^ fneg (a &&& 0x80000000#32) := by
  rw [sub_sign]
  show (a &&& 0x80000000#32 ^^^ s) ^^^ 0x80000000#32 =
    s ^^^ (a &&& 0x80000000#32 ^^^ 0x80000000#32)
  rw [BitVec.xor_comm (a &&& 0x80000000#32) s, BitVec.xor_assoc]

theorem exponent_table : ∀ n < 1024, n % 512 < 256 → BitVec.ofNat 32 n ||| 0xffffff01#32 =
    (BitVec.ofNat 32 (n / 2 % 256) - 127#32) * 2#32 - 1#32 := by decide +kernel

/-- `2 (e - 127) - 1` for the exponent `e` of a float below 2, as `logcoshf` computes it. -/
theorem exponent_or {x : W} (h : BitVec.ult (x &&& 0x7fffffff#32) 0x40000000#32 = true) :
    x >>> 22 ||| 0xffffff01#32 = ((x >>> 23 &&& 255#32) - 127#32) * 2#32 - 1#32 := by
  have h : (x &&& 0x7fffffff#32).toNat < 0x40000000 := of_decide_eq_true h
  rw [BitVec.toNat_and, show (0x7fffffff#32 : W).toNat = 2^31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h
  have lt := x.isLt
  have a : x >>> 22 = BitVec.ofNat 32 (x.toNat / 2^22) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have b : x >>> 23 &&& 255#32 = BitVec.ofNat 32 (x.toNat / 2^22 / 2 % 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (255#32 : W).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat]
    omega
  rw [a, b]
  exact exponent_table _ (by omega) (by omega)

/-- The exponent field in the bits 24 to 30, for a float below 2. -/
theorem exponent_bits (x : W) :
    x <<< 1 &&& 0x7f000000#32 = ((x >>> 23 &&& 255#32) &&& 127#32) <<< 24 := by
  have a : ∀ i < 32, (0x7f000000#32).getLsbD i = decide (24 ≤ i ∧ i < 31) := by decide
  have b : ∀ i < 32, (255#32).getLsbD i = decide (i < 8) := by decide
  have c : ∀ i < 32, (127#32).getLsbD i = decide (i < 7) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, a i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases low : i < 24
  · simp [show ¬ 24 ≤ i by omega, low]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, b _ (by omega), c _ (by omega),
    BitVec.getLsbD_ushiftRight, show 23 + (i - 24) = i - 1 by omega]
  by_cases top : i < 31
  · simp [hi, low, top, show 24 ≤ i by omega, show ¬ i < 1 by omega,
      show i - 24 < 8 by omega, show i - 24 < 7 by omega]
  · simp [top, show ¬ i - 24 < 7 by omega]

theorem scaled_table : ∀ e < 128, (BitVec.ofNat 32 e - 127#32) * 0x1000000#32 - 0x800000#32 =
    (BitVec.ofNat 32 e &&& 127#32) <<< 24 - 0x7f800000#32 := by decide +kernel

/-- A float times `2^(2 (e - 127) - 1)` for the exponent `e` of a float below 2, as word. -/
theorem exponent_scaled {x r : W} (h : BitVec.ult (x &&& 0x7fffffff#32) 0x40000000#32 = true) :
    r + ((x >>> 23 &&& 255#32) - 127#32) * 0x1000000#32 - 0x800000#32 =
      r + (x <<< 1 &&& 0x7f000000#32) - 0x7f800000#32 := by
  have h : (x &&& 0x7fffffff#32).toNat < 0x40000000 := of_decide_eq_true h
  rw [BitVec.toNat_and, show (0x7fffffff#32 : W).toNat = 2^31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h
  have e : (x >>> 23 &&& 255#32).toNat < 128 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (255#32 : W).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have t := scaled_table _ e
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← exponent_bits] at t
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, t, BitVec.sub_eq_add_neg,
    ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]

theorem exponent_scaled' {x r : W}
    (h : BitVec.ult (x &&& 0x7fffffff#32) 0x40000000#32 = true) :
    ((x >>> 23 &&& 255#32) - 127#32) * 0x1000000#32 + r - 0x800000#32 =
      r + (x <<< 1 &&& 0x7f000000#32) - 0x7f800000#32 := by
  rw [BitVec.add_comm, exponent_scaled h]

/-- Up to 1/2, or not. `logitf` takes `1 - x` above 1/2, and its hash is that of the new word. -/
theorem by_half {a : W} {G : Prop} (yes : Span.Is a [(0, 0x3f000000)] → G)
    (no : Span.Is a [(0x3f000001, 0xffffffff)] → G) : G := by
  have := a.isLt
  by_cases h : a.toNat ≤ 0x3f000000
  · exact yes (Word32.within_iff.mpr ⟨Nat.zero_le _, h⟩)
  · exact no (Word32.within_iff.mpr ⟨Nat.not_le.mp h, by omega⟩)

end AsIf.Machine.ExpFacts
