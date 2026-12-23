import AsIf.Math64.Source.Wide

/-!
Integer steps that several functions share, as arithmetic of natural numbers: fields of a word,
products of more than 128 bits, the significand of a word, and a search bit by bit.
-/

namespace AsIf.Math64
open Grid

/-! Fields of a word -/

theorem and_low {w : Nat} (x : BitVec w) {k : Nat} {m : BitVec w} (hm : m.toNat = 2^k-1) :
    (x &&& m).toNat = x.toNat % 2^k := by
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem mag_eq (x : W64) : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2^63 :=
  and_low x (k := 63) rfl

theorem frac_eq (x : W64) : (x &&& 0xfffffffffffff#64).toNat = x.toNat % 2^52 :=
  and_low x (k := 52) rfl

theorem sign_eq (x : W64) : (x &&& 0x8000000000000000#64).toNat = x.toNat / 2^63 * 2^63 := by
  have lt := x.isLt
  rw [BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2^63 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  rcases Nat.lt_trichotomy i 63 with h | rfl | h
  · simp [show ¬ 63 ≤ i by omega, show 63 ≠ i by omega]
  · simp
  · rw [show i-63+63 = i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt
      (Nat.pow_le_pow_right (by decide) (show 64 ≤ i by omega)))]
    simp

theorem bit_ne (b : Bool) : (bit b != 0) = b := by cases b <;> rfl

/-- The test `u - 1 >= inf - 1` for zeros, infinities and NaNs. -/
theorem special_iff (u : W64) : BitVec.ule 0x7fefffffffffffff#64 (u - 1#64) = true ↔
    u.toNat = 0 ∨ 0x7ff0000000000000 ≤ u.toNat := by
  have := u.isLt
  rw [BitVec.ule, decide_eq_true_iff, BitVec.toNat_sub]
  change 0x7fefffffffffffff ≤ (2^64 - 1 + u.toNat) % 2^64 ↔ _
  omega

/-! Products -/

theorem toNat_widen (x : W64) : (BitVec.setWidth 128 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

/-- The product of two 64-bit words in 128 bits. -/
theorem mul_wide (x y : W64) :
    (BitVec.setWidth 128 x * BitVec.setWidth 128 y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul, toNat_widen, toNat_widen]
  exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_lt_of_lt (c := 2^64) (d := 2^64) x.isLt y.isLt)

/-- **`asif_m64_mul_high`** drops the low limb of the product, for all words. -/
theorem mul_high_eq (a : W128) (b : W64) :
    (asif_m64_mul_high a b).toNat = a.toNat * b.toNat / 2^64 := by
  have la := a.isLt
  have lb := b.isLt
  have hh : (BitVec.setWidth 64 (a >>> 64)).toNat = a.toNat / 2^64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hl : (BitVec.setWidth 64 a).toNat = a.toNat % 2^64 := BitVec.toNat_setWidth _ _
  have split : a.toNat * b.toNat / 2^64 =
      a.toNat / 2^64 * b.toNat + a.toNat % 2^64 * b.toNat / 2^64 := by
    conv => lhs; rw [← Nat.div_add_mod a.toNat (2^64)]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_add_div (by decide)]
  unfold asif_m64_mul_high
  dsimp only
  rw [BitVec.toNat_add, mul_wide, BitVec.toNat_ushiftRight, mul_wide, Nat.shiftRight_eq_div_pow, hh,
    hl, split]
  apply Nat.mod_eq_of_lt
  rw [← split]
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_lt (c := 2^64) (d := 2^128) lb la

/-- Comparison of a product of three factors with a multiple of `2^64`. -/
theorem mul_high_lt {a : W128} {b : W64} {c : Nat} :
    (asif_m64_mul_high a b).toNat < c ↔ a.toNat * b.toNat < c * 2^64 := by
  rw [mul_high_eq, Nat.div_lt_iff_lt_mul (by decide)]

/-! The significand of a word -/

theorem clzll_eq (x : W64) : (clzll x).toNat = 63 - x.toNat.log2 := by
  unfold clzll
  rw [BitVec.toNat_ofNat]
  omega

/-- **`asif_m64_normalize`.** `value` counts units of `2^-1074`. -/
theorem normalize_eq {u : W64} (h0 : 0 < u.toNat) (h : u.toNat < 0x7ff0000000000000) :
    2^52 ≤ (asif_m64_normalize u).m.toNat ∧ (asif_m64_normalize u).m.toNat < 2^53 ∧
    (asif_m64_normalize u).e.toNat ≤ 2097 ∧
    value (2^52) u.toNat * 2^52 =
      (asif_m64_normalize u).m.toNat * 2^(asif_m64_normalize u).e.toNat := by
  have he : (u >>> 52).toNat = u.toNat / 2^52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold asif_m64_normalize
  dsimp only
  by_cases z : u.toNat / 2^52 = 0
  · have small : u.toNat < 2^52 := by omega
    rw [show (u >>> 52 == 0#64) = true by
      rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [he, z]; rfl)]
    have l1 := Nat.log2_self_le (Nat.ne_of_gt h0)
    have l2 := Nat.lt_log2_self (n := u.toNat)
    have l3 : u.toNat.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr small
    generalize hl : u.toNat.log2 = l at l1 l2 l3
    have hs : (BitVec.signExtend 64 (clzll u) - 11#64).toNat = 52 - l := by
      have c := clzll_eq u
      rw [hl] at c
      have i : (BitVec.signExtend 64 (clzll u)).toNat = 63 - l := by
        rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
          rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega), BitVec.toNat_setWidth, c]
        omega
      rw [BitVec.toNat_sub, i]
      change (2^64 - 11 + (63 - l)) % 2^64 = _
      omega
    have hm : u.toNat * 2^(52-l) < 2^53 := by
      calc u.toNat * 2^(52-l) < 2^(l+1) * 2^(52-l) :=
            Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
        _ = 2^53 := by rw [← Nat.pow_add]; congr 1; omega
    have lo : 2^52 ≤ u.toNat * 2^(52-l) := by
      calc 2^52 = 2^l * 2^(52-l) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ l1
    rw [show ∀ a b : Sscaled, cond true a b = a from fun _ _ => rfl]
    dsimp only
    rw [hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), BitVec.toNat_sub,
      hs, show (2^64 - (52 - l) + (52#64).toNat) % 2^64 = l by
        change (2^64 - (52 - l) + 52) % 2^64 = l; omega]
    refine ⟨lo, hm, by omega, ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_add, show 52 - l + l = 52 by omega]
    unfold value spacing
    rw [z, Nat.mod_eq_of_lt small]
    simp
  · rw [show (u >>> 52 == 0#64) = false by
      rw [beq_eq_false_iff_ne]; intro c; apply z; rw [← he, c]; rfl]
    rw [show ∀ a b : Sscaled, cond false a b = b from fun _ _ => rfl]
    dsimp only
    have hm : ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat = 2^52 + u.toNat % 2^52 := by
      rw [BitVec.toNat_add, frac_eq, show (0x10000000000000#64).toNat = 2^52 from rfl]
      omega
    have hs : (u >>> 52 + 51#64).toNat = u.toNat / 2^52 + 51 := by
      rw [BitVec.toNat_add, he, show (51#64).toNat = 51 from rfl]
      omega
    rw [hm, hs]
    refine ⟨by omega, by omega, by omega, ?_⟩
    unfold value spacing
    rw [ite_eq_right z, Nat.mul_assoc, ← Nat.pow_add,
      show u.toNat / 2^52 - 1 + 52 = u.toNat / 2^52 + 51 by omega]

/-! A search bit by bit -/

private theorem search_step {f : Nat → W64 × W64 → W64 × W64} {p : W64 → Bool} {P : Nat → Prop}
    (hf : ∀ k y b, f k (y, b) = (cond (p (y+b)) (y+b) y, b >>> 1))
    (hp : ∀ y : W64, 0 < y.toNat → y.toNat ≤ 2^54 → (p y = true ↔ P y.toNat)) {s : W64 × W64}
    (s1 : s.1.toNat = 0) (s2 : s.2.toNat = 2^53) (last : ¬ P (2^54)) (k : Nat) (hk : k ≤ 54) :
    (loop f k s).2.toNat = 2^(54-k)/2 ∧ (loop f k s).1.toNat + 2^(54-k) ≤ 2^54 ∧
      ((loop f k s).1.toNat = 0 ∨ P (loop f k s).1.toNat) ∧
      ¬ P ((loop f k s).1.toNat + 2^(54-k)) := by
  induction k with
  | zero =>
    rw [loop, s1, s2, Nat.zero_add]
    exact ⟨rfl, Nat.le_refl _, .inl rfl, last⟩
  | succ k ih =>
    obtain ⟨hb, hy, now, next⟩ := ih (by omega)
    rw [loop]
    generalize loop f k s = t at *
    obtain ⟨y, b⟩ := t
    dsimp only at hb hy now next
    rw [hf]
    have two : 2^(54-k) = 2 * 2^(54-(k+1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have pos := Nat.two_pow_pos (54-(k+1))
    rw [two] at hb hy next
    generalize 2^(54-(k+1)) = v at two pos hb hy next ⊢
    have add : (y+b).toNat = y.toNat + v := by
      rw [BitVec.toNat_add, hb]; omega
    dsimp only
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hb]
    have h := hp (y+b) (by omega) (by omega)
    rw [add] at h
    cases c : p (y+b)
    · rw [show ∀ a b : W64, cond false a b = b from fun _ _ => rfl]
      refine ⟨by omega, by omega, now, fun g => ?_⟩
      rw [h.mpr g] at c
      cases c
    · rw [show ∀ a b : W64, cond true a b = a from fun _ _ => rfl, add]
      refine ⟨by omega, by omega, .inr (h.mp c), ?_⟩
      rw [show y.toNat + v + v = y.toNat + 2*v by omega]
      exact next

/-- 54 steps find a number `y` with `P y` and not `P (y+1)`. A step adds the bit `b` when `P` holds
for the sum. Nothing is assumed about `P` except its value at the two ends. -/
theorem search_eq {f : Nat → W64 × W64 → W64 × W64} {p : W64 → Bool} {P : Nat → Prop}
    (hf : ∀ k y b, f k (y, b) = (cond (p (y+b)) (y+b) y, b >>> 1))
    (hp : ∀ y : W64, 0 < y.toNat → y.toNat ≤ 2^54 → (p y = true ↔ P y.toNat)) {s r : W64 × W64}
    (hr : loop f 54 s = r) (s1 : s.1.toNat = 0) (s2 : s.2.toNat = 2^53) (first : P 1)
    (last : ¬ P (2^54)) : 0 < r.1.toNat ∧ r.1.toNat < 2^54 ∧ P r.1.toNat ∧ ¬ P (r.1.toNat + 1) := by
  obtain ⟨-, hy, now, next⟩ := search_step hf hp s1 s2 last 54 (Nat.le_refl _)
  rw [hr] at hy now next
  generalize r.1.toNat = y at *
  rw [Nat.sub_self, Nat.pow_zero] at hy next
  have y0 : 0 < y := by
    refine Nat.pos_of_ne_zero fun z => next ?_
    rw [z]; exact first
  exact ⟨y0, by omega, now.resolve_left (by omega), next⟩

/-- A guess `y` that passes three tests, or else the result `s` of the search. -/
theorem choice_eq (a b c : Bool) (s y : W64) :
    cond (!((a && b) && !c)) s y = s ∨
      (cond (!((a && b) && !c)) s y = y ∧ a = true ∧ b = true ∧ c = false) := by
  cases a <;> cases b <;> cases c <;> simp

end AsIf.Math64
