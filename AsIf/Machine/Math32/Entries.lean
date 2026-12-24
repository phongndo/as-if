import AsIf.Machine.Math32.Word
import AsIf.Machine.Math32.Exps

/-!
Lemmas for `Cases.bound`: the first and the last bits of a word that has an interval, products with
a power of two in the forms that the programs use, and sets that a word is in or not.
-/

namespace AsIf.Machine

open AsIf.MathCore

theorem Span.Is.of_eq {S : Span} {e t : W} (q : e = t) (h : Span.Is t S) : Span.Is e S := q ▸ h

theorem Span.Is.cases {x : W} {S : Span} (h : Span.Is x S) (T : Span) :
    Span.Is x T ∨ Span.Is x (S.minus T) := by
  unfold Span.Is at *
  rw [Span.mem_minus, h, Bool.true_and]
  cases Span.mem x.toNat T
  · exact .inr rfl
  · exact .inl rfl

theorem Span.Is.sub {e : W} {S T : Span} (h : Span.Is e S) (c : Span.minus S T = []) :
    Span.Is e T := by
  have m : Span.mem e.toNat (Span.minus S T) = Bool.false := by rw [c]; rfl
  unfold Span.Is at *
  rw [Span.mem_minus, h, Bool.true_and] at m
  cases g : Span.mem e.toNat T with
  | «true» => rfl
  | «false» => rw [g] at m; cases m

namespace Range32

theorem Abs.Has.of_eq {A : Abs} {e t : W} (q : e = t) (h : A.Has t) : A.Has e := q ▸ h

/-- `-(a * b)` in the form of the machine, for a product that is a number. -/
theorem fnmul_has {a b : W} {x y : Int} (h : (Abs.num x y).Has (fmul a b)) :
    (negRange (.num x y)).Has (fnmul a b) := by
  rw [← Math32.Exps.neg_product h.1]
  exact negRange_has h

/-- The float `2^k` in the two forms that the programs use. -/
theorem scale_form (k : W) : k <<< 23 + 0x3f800000#32 = (k + 127#32) <<< 23 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_add,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (0x3f800000#32 : W).toNat = 127 * 2^23 from rfl,
    show (127#32 : W).toNat = 127 from rfl]
  omega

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

/-- `(a - a % 64) / 64`, as the exponentials compute their exponent. -/
theorem shift_signed {a : W} {x y : Int} (h : Signed x y a) :
    Signed (x / 64) (y / 64) ((a - (a &&& 63#32)).sshiftRight 6) := by
  have v : ((a - (a &&& 63#32)).sshiftRight 6).toInt = a.toInt / 64 := by
    rw [Math32.Exps.shift_index, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  unfold Signed at *
  rw [v]
  omega

end Word32

end AsIf.Machine
