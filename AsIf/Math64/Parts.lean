import AsIf.Math64.Wide
import AsIf.Math64.Widen
import AsIf.Float.Nearest

/-!
The significand and the exponent of a binary64 word as natural numbers, the word for a sign and a
code, and the codes next to a number. `fmod`, `fma` and `hypot` share these.
-/

namespace AsIf.Math64.Parts
open Grid Format Fused EFT Widen
open AsIf.Dyadic (mant shift)

set_option exponentiation.threshold 2200

/-! Words -/

/-- The sign bit of `x` in front of a code. -/
theorem add_sign (x c : W64) :
    (x &&& 0x8000000000000000#64) + c =
      BitVec.ofNat 64 (D.pack (decide (D.sign ≤ x.toNat)) c.toNat) := by
  have lx := x.isLt
  have s : D.sign = 2^63 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, sign_eq, BitVec.toNat_ofNat]
  unfold Format.pack
  rw [s]
  by_cases c : 2^63 ≤ x.toNat
  · simp only [c, decide_true, ↓reduceIte]; omega
  · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem word_pack (x : W64) :
    BitVec.ofNat 64 (D.pack (decide (D.sign ≤ x.toNat)) (x.toNat % D.sign)) = x := by
  have lx := x.isLt
  have s : D.sign = 2^63 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  unfold Format.pack
  rw [s]
  by_cases c : 2^63 ≤ x.toNat
  · simp only [c, decide_true, ↓reduceIte]; omega
  · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- A finite word is its sign bit and its magnitude. -/
theorem val_word (x : W64) : Float64.val x =
    signed (decide (D.sign ≤ x.toNat)) (value D.n (x.toNat % D.sign)) := by
  unfold Float64.val signedVal signed
  simp only [decide_eq_true_eq]

theorem negative_word (x : W64) :
    negative (Float64.val x) (decide (D.sign ≤ x.toNat)) = decide (D.sign ≤ x.toNat) := by
  rw [val_word, negative_signed]

/-- The significand and the exponent that the code takes from a magnitude. -/
theorem parts (a : W64) :
    ∃ m i : W64,
      (cond ((a >>> 52) != 0#64)
        ((a &&& 0xfffffffffffff#64) + 0x10000000000000#64, (a >>> 52) - 1#64)
        (a &&& 0xfffffffffffff#64, a >>> 52)) = (m, i) ∧
      m.toNat = mant D.n a.toNat ∧ i.toNat = shift D.n a.toNat := by
  have hi : (a >>> 52).toNat = a.toNat / 2^52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm := frac_eq a
  have n : D.n = 2^52 := rfl
  unfold mant shift
  rw [n]
  by_cases z : a >>> 52 = 0#64
  · have z' : a.toNat / 2^52 = 0 := by rw [← hi, z]; rfl
    refine ⟨a &&& 0xfffffffffffff#64, 0#64, by rw [z]; rfl, ?_, ?_⟩
    · rw [hm, ite_eq_left z', Nat.zero_add]
    · rw [z']; rfl
  · have z' : a.toNat / 2^52 ≠ 0 := by
      intro e
      apply z
      apply BitVec.eq_of_toNat_eq
      rw [hi, e]; rfl
    refine ⟨(a &&& 0xfffffffffffff#64) + 0x10000000000000#64, (a >>> 52) - 1#64,
      by rw [bne_iff_ne.mpr z, Bool.cond_true], ?_, ?_⟩
    · rw [BitVec.toNat_add, hm, ite_eq_right z', show (0x10000000000000#64).toNat = 2^52 from rfl]
      omega
    · rw [BitVec.toNat_sub, hi, show (1#64).toNat = 1 from rfl]
      omega

/-- The bounds of both parts of a finite magnitude. -/
theorem part_bounds {c : Nat} (h : c < D.inf) :
    mant D.n c < 2^53 ∧ shift D.n c ≤ 2045 ∧ (shift D.n c = 0 ∨ 2^52 ≤ mant D.n c) := by
  have inf : D.inf = 0x7ff0000000000000 := rfl
  have n : D.n = 2^52 := rfl
  unfold mant shift
  rw [n]
  rw [inf] at h
  split <;> omega

/-- The leading zeros of a word, as the C code computes them. -/
theorem zeros_eq (x : W64) :
    (BitVec.signExtend 64 (clzll x)).toNat = 63 - x.toNat.log2 := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not, clzll_eq]; omega), BitVec.toNat_setWidth,
    clzll_eq]
  omega

/-! Codes -/

/-- The number with the code `k * 2^52 + y`. -/
theorem value_join {k y : Nat} (lo : k = 0 ∨ 2^52 ≤ y) (hi : y < 2^53) :
    value (2^52) (k * 2^52 + y) = y * 2^k := by
  rw [Nat.mul_comm k]
  exact (Dyadic.encoding (by decide) (by omega) lo).1

/-- `NearestEven` does not know the largest number. Rounding stops at the code of infinity. -/
theorem round_of_nearest (f : Format) {d z c : Nat} (hd : 0 < d)
    (h : NearestEven (fun i => d * value f.n i) z c) : round f d z = min c f.inf := by
  obtain ⟨le, cut⟩ := round_correct f hd z
  have same : ∀ i < f.inf, (i < round f d z ↔ i < c) := fun i hi => (cut i hi).trans (h i).symm
  rcases Nat.lt_or_ge c f.inf with lt | ge
  · have := same c lt
    rcases Nat.eq_or_lt_of_le le with e | l
    · omega
    · have := same _ l
      omega
  · rcases Nat.eq_or_lt_of_le le with e | l
    · omega
    · have := same _ l
      omega

/-! Quotients and sums with a NaN -/

/-- `t/t` is a NaN for a zero, an infinity and a NaN. -/
theorem div_self {t : W64} (h : t.toNat % D.sign = 0 ∨ D.inf ≤ t.toNat % D.sign) :
    ddiv t t = 0x7ff8000000000000#64 := by
  unfold ddiv Float64.div IEEE754.fdiv
  dsimp only
  change t.toNat % Float64.F.sign = 0 ∨ Float64.F.inf ≤ t.toNat % Float64.F.sign at h
  rcases h with h | h
  · have : 0 < Float64.F.inf := Float64.F.pos
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h, h⟩]
  · rcases Nat.eq_or_lt_of_le h with e | l
    · rw [ite_eq_right (by omega), ite_eq_left ⟨e.symm, e.symm⟩]
    · rw [ite_eq_left (.inl l)]

/-- The three kinds of words. -/
theorem read_word (a : W64) :
    (Float64.finite a ∧ read D a.toNat = .finite (Float64.val a) (decide (D.sign ≤ a.toNat))) ∨
      (¬ Float64.finite a ∧ (read D a.toNat = .nan ∨
        read D a.toNat = .infinity (decide (D.sign ≤ a.toNat)))) := by
  by_cases h : Float64.finite a
  · exact .inl ⟨h, Float64.read_val h⟩
  · refine .inr ⟨h, ?_⟩
    have h : ¬ a.toNat % D.sign < D.inf := h
    unfold Fused.read
    dsimp only
    by_cases n : D.inf < a.toNat % D.sign
    · rw [ite_eq_left n]; exact .inl rfl
    · rw [ite_eq_right n, ite_eq_left (by omega)]; exact .inr rfl

end AsIf.Math64.Parts
