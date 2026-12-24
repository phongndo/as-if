import AsIf.Machine.Math32.Word

/-!
Intervals of the entries of a table, for an index that has an interval, and of the first and the
last bits of a word. `Cases.bound` uses them for the tables of the logarithms and exponentials.
-/

namespace AsIf.Machine

open AsIf.MathCore

namespace Range32

/-- `w` is a number with a key from `a` to `b`. -/
def Abs.holds (a b : Int) (w : W) : Bool := !isNaN32 w && (decide (a ≤ key w) && decide (key w ≤ b))

theorem Abs.holds_has {a b : Int} {w : W} (h : Abs.holds a b w = true) : (Abs.num a b).Has w := by
  unfold Abs.holds at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, of_decide_eq_true h.2.1, of_decide_eq_true h.2.2⟩

/-- This holds for the `n` entries of `t` from place `i` on. -/
def entries (t : List W) (a b : Int) : Nat → Nat → Bool
  | _, 0 => true
  | i, n+1 => Abs.holds a b (t.getD i 0) && entries t a b (i+1) n

theorem entries_has {t : List W} {a b : Int} : ∀ {n i : Nat}, entries t a b i n = true →
    ∀ j, i ≤ j → j < i + n → (Abs.num a b).Has (t.getD j 0)
  | 0, _, _, _, _, _ => by omega
  | n+1, i, h, j, h0, h1 => by
    unfold entries at h
    rw [Bool.and_eq_true] at h
    by_cases e : j = i
    · subst e; exact Abs.holds_has h.1
    · exact entries_has h.2 j (by omega) (by omega)

theorem at1_has {t : List W} {j : W} {l u n : Nat} {a b : Int} (h : Word32.Within l u j)
    (e : u + 1 - l = n) (c : entries t a b l n = true) : (Abs.num a b).Has (at1 t j) := by
  have r := Word32.within_iff.mp h
  exact entries_has c _ r.1 (by omega)

end Range32

namespace Word32

/-- The last `k` bits of words that have the same bits before them. -/
theorem low_within {a : W} {l u k m : Nat} (h : Within l u a) (e : 2^k - 1 = m) (k32 : k ≤ 32)
    (s : l / 2^k = u / 2^k) : Within (l % 2^k) (u % 2^k) (a &&& BitVec.ofNat 32 m) := by
  have r := within_iff.mp h
  have p : 0 < 2^k := Nat.two_pow_pos k
  have q : 2^k ≤ 2^32 := Nat.pow_le_pow_right (by decide) k32
  have c : (2^k - 1) % 2^32 = 2^k - 1 := Nat.mod_eq_of_lt (by omega)
  rw [within_iff, BitVec.toNat_and, BitVec.toNat_ofNat, ← e, c, Nat.and_two_pow_sub_one_eq_mod]
  have d1 : l / 2^k ≤ a.toNat / 2^k := Nat.div_le_div_right r.1
  have d2 : a.toNat / 2^k ≤ u / 2^k := Nat.div_le_div_right r.2
  have e1 := Nat.div_add_mod l (2^k)
  have e2 := Nat.div_add_mod u (2^k)
  have e3 := Nat.div_add_mod a.toNat (2^k)
  rw [show a.toNat / 2^k = u / 2^k by omega] at e3
  rw [s] at e1
  omega

/-- The bits from bit `k` on. -/
theorem high_within {a : W} {l u k m : Nat} (h : Within l u a) (e : 2^32 - 2^k = m) (k32 : k < 32) :
    Within (l / 2^k * 2^k) (u / 2^k * 2^k) (a &&& BitVec.ofNat 32 m) := by
  have r := within_iff.mp h
  have v : (a &&& BitVec.ofNat 32 m).toNat = a.toNat / 2^k * 2^k := by
    have g : a &&& BitVec.ofNat 32 m = a >>> k <<< k := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have t : (BitVec.ofNat 32 m).getLsbD i = decide (k ≤ i) := by
        have : 2^32 - 2^k = 2^k * (2^(32-k) - 1) := by
          rw [Nat.mul_sub, ← Nat.pow_add, show k + (32-k) = 32 by omega, Nat.mul_one]
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, ← e, this,
          Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
        by_cases c : k ≤ i
        · rw [decide_eq_true c, decide_eq_true (by omega : i - k < 32 - k)]; rfl
        · rw [decide_eq_false c]; rfl
      rw [BitVec.getLsbD_and, t, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        decide_eq_true hi, Bool.true_and]
      by_cases c : k ≤ i
      · rw [decide_eq_true c, decide_eq_false (by omega : ¬ i < k), show k + (i - k) = i by omega,
          Bool.and_true]; rfl
      · rw [decide_eq_false c, decide_eq_true (by omega : i < k), Bool.and_false]; rfl
    rw [g, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) a.isLt)
  rw [within_iff, v]
  exact ⟨Nat.mul_le_mul_right _ (Nat.div_le_div_right r.1),
    Nat.mul_le_mul_right _ (Nat.div_le_div_right r.2)⟩

end Word32

end AsIf.Machine
