import AsIf.Machine.ArithWide
import AsIf.Machine.Math64.AtanDivide

/-!
The division of a number of 128 bits that LLVM writes in the PTX text in place of a call, for any
dividend `c * 2^64 + x` and a divisor `d < 2^64` with `c < d`. AtanDivide.lean has the loop.

`early` is the test before the loop: the quotient is then 0 or `x`. `start` gives the invariant of
the loop from the shifts before it, and `last` the low word of the quotient after it. The terms are
those of the symbolic executor.
-/

namespace AsIf.Machine.DivideWords

open AsIf.Math64

/-! ## Conditions -/

theorem or_bit (p q : Bool) : Bi.or.eval (bit64 p) (bit64 q) = bit64 (p || q) := by
  cases p <;> cases q <;> rfl

theorem and_bit (p q : Bool) : Bi.and.eval (bit64 p) (bit64 q) = bit64 (p && q) := by
  cases p <;> cases q <;> rfl

theorem not_bit (p : Bool) : Bi.xor.eval (bit64 p) 1#64 = bit64 (!p) := by cases p <;> rfl

theorem zero_bit (p : Bool) : (bit64 p == 0#64) = !p := by cases p <;> rfl

/-! ## The number of leading zeros -/

theorem clz_of {u : W64} (h : u ≠ 0#64) : (clz64 u).toNat ≤ 63 ∧
    2^(63 - (clz64 u).toNat) ≤ u.toNat ∧ u.toNat < 2^(64 - (clz64 u).toNat) := by
  have h0 : u.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have l := (Nat.log2_lt h0).2 u.isLt
  have e : (clz64 u).toNat = 63 - u.toNat.log2 := by
    rw [clz64_eq h, BitVec.toNat_ofNat]; omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [e, show 63 - (63 - u.toNat.log2) = u.toNat.log2 by omega]
    exact Nat.log2_self_le h0
  · rw [e, show 64 - (63 - u.toNat.log2) = u.toNat.log2 + 1 by omega]
    exact Nat.lt_log2_self

/-- The leading zeros of the word `d` as a number of 128 bits. -/
def zerosD (d : W64) : W64 := Un.eval (.clz 64) d + 64#64

/-- The leading zeros of `c * 2^64 + x`. -/
def zerosN (x c : W64) : W64 :=
  Tr.sel.eval (Bi.xor.eval (Bi.eq.eval c 0#64) 1#64) (Un.eval (.clz 64) c)
    (Un.eval (.clz 64) x + 64#64)

theorem add_64 {u : W64} (h : u.toNat ≤ 63) : (u + 64#64).toNat = u.toNat + 64 := by
  rw [BitVec.toNat_add, show (64#64 : W64).toNat = 64 from rfl]; omega

theorem zerosD_of {d : W64} (h : d ≠ 0#64) : (zerosD d).toNat ≤ 127 ∧
    2^(127 - (zerosD d).toNat) ≤ d.toNat ∧ d.toNat < 2^(128 - (zerosD d).toNat) := by
  have ⟨l, a, b⟩ := clz_of h
  have e : (zerosD d).toNat = (clz64 d).toNat + 64 := add_64 l
  rw [e]
  rw [show 127 - ((clz64 d).toNat + 64) = 63 - (clz64 d).toNat by omega,
    show 128 - ((clz64 d).toNat + 64) = 64 - (clz64 d).toNat by omega]
  exact ⟨by omega, a, b⟩

theorem zerosN_of {x c : W64} (h : ¬ (x = 0#64 ∧ c = 0#64)) : (zerosN x c).toNat ≤ 127 ∧
    2^(127 - (zerosN x c).toNat) ≤ c.toNat * 2^64 + x.toNat ∧
    c.toNat * 2^64 + x.toNat < 2^(128 - (zerosN x c).toNat) := by
  have lx := x.isLt
  by_cases z : c = 0#64
  · subst z
    have ⟨l, a, b⟩ := clz_of fun e => h ⟨e, rfl⟩
    have e : (zerosN x 0#64).toNat = (clz64 x).toNat + 64 := add_64 l
    rw [e, show (0#64 : W64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add,
      show 127 - ((clz64 x).toNat + 64) = 63 - (clz64 x).toNat by omega,
      show 128 - ((clz64 x).toNat + 64) = 64 - (clz64 x).toNat by omega]
    exact ⟨by omega, a, b⟩
  · have ⟨l, a, b⟩ := clz_of z
    have e : zerosN x c = clz64 c := by
      show Tr.sel.eval (Bi.xor.eval (bit64 (c == 0#64)) 1#64) _ _ = _
      rw [beq_eq_false_iff_ne.2 z]; rfl
    rw [e]
    refine ⟨by omega, ?_, ?_⟩
    · rw [show 127 - (clz64 c).toNat = 63 - (clz64 c).toNat + 64 by omega, Nat.pow_add]
      omega
    · rw [show 128 - (clz64 c).toNat = 64 - (clz64 c).toNat + 64 by omega, Nat.pow_add]
      omega

/-! ## The test before the loop -/

/-- One less than the number of steps, in two words. -/
def steps0 (x c d : W64) : W64 := Bi.sub.eval (zerosD d) (zerosN x c)
def steps1 (x c d : W64) : W64 := Bi.sub.eval 0#64 (Tr.borrow.eval (zerosD d) (zerosN x c) 0#64)

/-- The quotient is 0. -/
def isZero (x c d : W64) : W64 :=
  Bi.or.eval (Bi.or.eval (Bi.eq.eval d 0#64) (Bi.eq.eval (Bi.or.eval x c) 0#64))
    (Bi.or.eval (Bi.and.eval (Bi.eq.eval (steps1 x c d) 0#64) (Bi.ult.eval 127#64 (steps0 x c d)))
      (Bi.xor.eval (Bi.eq.eval (steps1 x c d) 0#64) 1#64))

/-- There is no loop. -/
def isEarly (x c d : W64) : W64 :=
  Bi.or.eval (isZero x c d) (Bi.eq.eval
    (Bi.or.eval (Bi.xor.eval (steps0 x c d) 127#64) (steps1 x c d)) 0#64)

theorem quotient_nat (x c d : W64) : (Div128.quotient 0 [x, c, d, 0#64]).toNat =
    (c.toNat * 2^64 + x.toNat) / d.toNat % 2^64 := by
  show (BitVec.setWidth 64 (udiv (c ++ x) (0#64 ++ d))).toNat = _
  rw [BitVec.toNat_setWidth, udiv, BitVec.toNat_udiv, Div128.wide_toNat, Div128.wide_small]

variable {x c d : W64}

/-- What the test means for `d > 0`. -/
theorem cases_of (hd : d ≠ 0#64) (lt : c.toNat < d.toNat) :
    isZero x c d = bit64 true ∧ (c.toNat * 2^64 + x.toNat) / d.toNat = 0 ∨
    isZero x c d = bit64 false ∧ steps1 x c d = 0#64 ∧ (steps0 x c d).toNat ≤ 127 ∧
      (c.toNat * 2^64 + x.toNat) / 2^((steps0 x c d).toNat + 1) < d.toNat ∧
      ((steps0 x c d).toNat = 127 → d.toNat = 1) := by
  have ed : Bi.eq.eval d 0#64 = bit64 false := congrArg bit64 (beq_eq_false_iff_ne.2 hd)
  by_cases z : x = 0#64 ∧ c = 0#64
  · obtain ⟨rfl, rfl⟩ := z
    refine .inl ⟨?_, Nat.zero_div _⟩
    unfold isZero
    rw [ed, show Bi.eq.eval (Bi.or.eval 0#64 0#64) 0#64 = bit64 true from rfl, or_bit]
    show Bi.or.eval (bit64 true) (Bi.or.eval (Bi.and.eval (bit64 _) (bit64 _))
      (Bi.xor.eval (bit64 _) 1#64)) = _
    rw [and_bit, not_bit, or_bit, or_bit, Bool.true_or]
  · have nz : Bi.eq.eval (Bi.or.eval x c) 0#64 = bit64 false := by
      refine congrArg bit64 (beq_eq_false_iff_ne.2 fun e => z ?_)
      exact BitVec.or_eq_zero_iff.1 e
    have ⟨ln, an, bn⟩ := zerosN_of z
    have ⟨ld, ad, bd⟩ := zerosD_of hd
    have pos : 0 < d.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    unfold isZero
    rw [ed, nz, or_bit]
    by_cases b : (zerosD d).toNat < (zerosN x c).toNat
    · refine .inl ⟨?_, ?_⟩
      · have e1 : steps1 x c d = 0xffffffffffffffff#64 := by
          show 0#64 - bit64 (decide ((zerosD d).toNat < (zerosN x c).toNat + 0)) = _
          rw [Nat.add_zero, decide_eq_true b]; rfl
        rw [e1, show Bi.eq.eval 0xffffffffffffffff#64 0#64 = bit64 false from rfl]
        show Bi.or.eval _ (Bi.or.eval (Bi.and.eval (bit64 false) (bit64 _)) _) = _
        rw [and_bit, not_bit, or_bit, or_bit]
        simp only [Bool.false_and, Bool.false_or, Bool.not_false]
      · refine Nat.div_eq_of_lt (Nat.lt_of_lt_of_le bn (Nat.le_trans ?_ ad))
        exact Nat.pow_le_pow_right (by decide) (by omega)
    · have e1 : steps1 x c d = 0#64 := by
        show 0#64 - bit64 (decide ((zerosD d).toNat < (zerosN x c).toNat + 0)) = _
        rw [Nat.add_zero, decide_eq_false b]; rfl
      have e0 : (steps0 x c d).toNat = (zerosD d).toNat - (zerosN x c).toNat :=
        BitVec.toNat_sub_of_le (Nat.le_of_not_lt b)
      have small : Bi.ult.eval 127#64 (steps0 x c d) = bit64 false := by
        refine congrArg bit64 (decide_eq_false ?_)
        rw [e0, show (127#64 : W64).toNat = 127 from rfl]; omega
      refine .inr ⟨?_, e1, by omega, ?_, fun e => ?_⟩
      · rw [e1, small]; rfl
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), e0]
        refine Nat.lt_of_lt_of_le bn (Nat.le_trans ?_ (Nat.mul_le_mul_right _ ad))
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · rw [show (zerosD d).toNat = 127 by omega] at bd
        have : d.toNat < 2 := bd
        omega

/-- **Without a loop** the quotient is what the code selects. -/
theorem early (hd : d ≠ 0#64) (lt : c.toNat < d.toNat) (h : (isEarly x c d == 0#64) = false) :
    Tr.sel.eval (isZero x c d) 0#64 x = Div128.quotient 0 [x, c, d, 0#64] := by
  apply BitVec.eq_of_toNat_eq
  rw [quotient_nat]
  rcases cases_of (x := x) hd lt with ⟨e, q⟩ | ⟨e, e1, le, -, one⟩
  · rw [e, q]; rfl
  · unfold isEarly at h
    rw [e, e1] at h
    have s : steps0 x c d = 127#64 := by
      change (Bi.or.eval (bit64 false) (bit64 ((steps0 x c d ^^^ 127#64) ||| 0#64 == 0#64))
        == 0#64) = false at h
      rw [or_bit, zero_bit, Bool.false_or, Bool.not_eq_false', beq_iff_eq, BitVec.or_zero] at h
      exact BitVec.xor_eq_zero_iff.1 h
    have o := one (by rw [s]; rfl)
    have lx := x.isLt
    rw [e, o, show c.toNat = 0 by omega, Nat.zero_mul, Nat.zero_add, Nat.div_one,
      Nat.mod_eq_of_lt lx]
    rfl

/-- **With a loop** it has between 1 and 127 steps, and the first ones would only give zeros. -/
theorem late (hd : d ≠ 0#64) (lt : c.toNat < d.toNat) (h : (isEarly x c d == 0#64) = true) :
    steps1 x c d = 0#64 ∧ (steps0 x c d).toNat ≤ 126 ∧
      (c.toNat * 2^64 + x.toNat) / 2^((steps0 x c d).toNat + 1) < d.toNat := by
  unfold isEarly at h
  rcases cases_of (x := x) hd lt with ⟨e, -⟩ | ⟨e, e1, le, q, -⟩
  · rw [e] at h
    change (Bi.or.eval (bit64 true) (bit64 _) == 0#64) = true at h
    rw [or_bit, zero_bit, Bool.true_or] at h
    exact absurd h (by decide)
  · refine ⟨e1, ?_, q⟩
    have ne : steps0 x c d ≠ 127#64 := by
      intro s
      rw [e, e1, s] at h
      exact absurd h (by decide)
    have : (steps0 x c d).toNat ≠ 127 := fun z => ne (BitVec.eq_of_toNat_eq z)
    omega

/-! ## The shifts before the loop -/

/-- `shl.b64` and `shr.u64` with an amount above 63. -/
theorem shl_any (x n : W64) :
    Tr.sel.eval (Bi.ult.eval n 64#64) (Bi.shl.eval x n) 0#64 = x <<< n.toNat := by
  show cond (bit64 (decide (n.toNat < 64)) == 0#64) 0#64 (x <<< (n.toNat % 64)) = _
  by_cases h : n.toNat < 64
  · rw [decide_eq_true h, Nat.mod_eq_of_lt h]; rfl
  · rw [decide_eq_false h, BitVec.shiftLeft_eq_zero (Nat.le_of_not_lt h)]; rfl

theorem shr_any (x n : W64) :
    Tr.sel.eval (Bi.ult.eval n 64#64) (Bi.shr.eval x n) 0#64 = x >>> n.toNat := by
  show cond (bit64 (decide (n.toNat < 64)) == 0#64) 0#64 (x >>> (n.toNat % 64)) = _
  by_cases h : n.toNat < 64
  · rw [decide_eq_true h, Nat.mod_eq_of_lt h]; rfl
  · rw [decide_eq_false h, BitVec.ushiftRight_eq_zero (Nat.le_of_not_lt h)]; rfl

theorem low32 (n : W64) : (Un.eval (.zext 32) n).toNat = n.toNat % 2^32 := by
  show ((n.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega

/-- A signed comparison of amounts. -/
theorem above63 {n : W64} (h : n.toNat < 2^31) :
    Bi.slt.eval (Un.eval (.sext 32) 63#64) (Un.eval (.sext 32) n) =
      bit64 (decide (63 < n.toNat)) := by
  have e : Un.eval (.sext 32) n = n := by
    show (n.setWidth 32).signExtend 64 = n
    apply BitVec.eq_of_toNat_eq
    have m : (n.setWidth 32).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_setWidth]
      exact decide_eq_false (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false m, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  rw [e, show Un.eval (.sext 32) 63#64 = 63#64 from by decide]
  refine congrArg bit64 ?_
  show BitVec.slt 63#64 n = _
  rw [BitVec.slt, show (63#64 : W64).toInt = 63 from rfl, BitVec.toInt_eq_toNat_of_lt (by omega)]
  exact decide_eq_decide.2 (by omega)

/-- The amount `127 - k` of the shift of the dividend, as the code has it for `k = steps0`. -/
def up0 (k : W64) : W64 := Un.eval (.zext 32) (Bi.sub.eval 127#64 (Un.eval (.zext 32) k))

theorem up0_nat {k : W64} (h : k.toNat ≤ 126) : (up0 k).toNat = 127 - k.toNat := by
  unfold up0
  rw [low32]
  show (127#64 - _ : W64).toNat % _ = _
  rw [BitVec.toNat_sub, low32, show (127#64 : W64).toNat = 127 from rfl]
  omega

/-- The dividend, shifted left. -/
def shifted0 (x k : W64) : W64 :=
  Tr.sel.eval (Bi.ult.eval (up0 k) 64#64) (Bi.shl.eval x (up0 k)) 0#64

def shifted1 (x c k : W64) : W64 :=
  Tr.sel.eval (Bi.slt.eval (Un.eval (.sext 32) 63#64) (Un.eval (.sext 32) (up0 k)))
    (Tr.sel.eval (Bi.ult.eval (Un.eval (.zext 32) (Bi.sub.eval 63#64 (Un.eval (.zext 32) k))) 64#64)
      (Bi.shl.eval x (Un.eval (.zext 32) (Bi.sub.eval 63#64 (Un.eval (.zext 32) k)))) 0#64)
    (Bi.or.eval (Tr.sel.eval (Bi.ult.eval (up0 k) 64#64) (Bi.shl.eval c (up0 k)) 0#64)
      (Tr.sel.eval (Bi.ult.eval (Un.eval (.zext 32) (Bi.sub.eval 64#64 (up0 k))) 64#64)
        (Bi.shr.eval x (Un.eval (.zext 32) (Bi.sub.eval 64#64 (up0 k)))) 0#64))

/-- The first remainder: the dividend, shifted right by `n = k + 1`. -/
def rest0 (x c n : W64) : W64 :=
  Tr.sel.eval (Bi.slt.eval (Un.eval (.sext 32) 63#64) (Un.eval (.sext 32) (Un.eval (.zext 32) n)))
    (Tr.sel.eval (Bi.ult.eval (Un.eval (.zext 32) (Un.eval (.zext 32) n + 4294967232#64)) 64#64)
      (Bi.shr.eval c (Un.eval (.zext 32) (Un.eval (.zext 32) n + 4294967232#64))) 0#64)
    (Bi.or.eval
      (Tr.sel.eval (Bi.ult.eval (Un.eval (.zext 32) n) 64#64)
        (Bi.shr.eval x (Un.eval (.zext 32) n)) 0#64)
      (Tr.sel.eval (Bi.ult.eval (Un.eval (.zext 32) (Bi.sub.eval 64#64 (Un.eval (.zext 32) n)))
          64#64)
        (Bi.shl.eval c (Un.eval (.zext 32) (Bi.sub.eval 64#64 (Un.eval (.zext 32) n)))) 0#64))

def rest1 (c n : W64) : W64 :=
  Tr.sel.eval (Bi.ult.eval (Un.eval (.zext 32) n) 64#64) (Bi.shr.eval c (Un.eval (.zext 32) n)) 0#64

theorem sel_bit (p : Bool) (a b : W64) : Tr.sel.eval (bit64 p) a b = cond p a b := by
  cases p <;> rfl

theorem shifted_eq {k : W64} (h : k.toNat ≤ 126) :
    wide (shifted1 x c k) (shifted0 x k) = wide c x <<< (127 - k.toNat) := by
  have u := up0_nat h
  unfold shifted1 shifted0
  rw [above63 (by omega), shl_any, shl_any, shl_any, shr_any, sel_bit, wide_shl, shlHi_eq, u,
    low32, low32]
  congr 1
  by_cases b : 127 - k.toNat < 64
  · rw [decide_eq_true b, decide_eq_false (by omega), Bool.cond_true, Bool.cond_false]
    show _ ||| x >>> ((64#64 - up0 k : W64).toNat % 2^32) = _
    rw [BitVec.toNat_sub, u, show (64#64 : W64).toNat = 64 from rfl]
    congr 2
    omega
  · rw [decide_eq_false b, decide_eq_true (by omega), Bool.cond_true, Bool.cond_false]
    show x <<< ((63#64 - Un.eval (.zext 32) k : W64).toNat % 2^32) = _
    rw [BitVec.toNat_sub, low32, show (63#64 : W64).toNat = 63 from rfl]
    congr 1
    omega

theorem rest_eq {n : W64} (h0 : 0 < n.toNat) (h : n.toNat ≤ 127) :
    wide (rest1 c n) (rest0 x c n) = wide c x >>> n.toNat := by
  have u : (Un.eval (.zext 32) n).toNat = n.toNat := by rw [low32]; omega
  unfold rest1 rest0
  rw [above63 (by omega), shr_any, shr_any, shr_any, shl_any, sel_bit, wide_shr, shrLo_eq, u,
    low32, low32]
  congr 1
  by_cases b : n.toNat < 64
  · rw [decide_eq_true b, decide_eq_false (by omega), Bool.cond_true, Bool.cond_false]
    show _ ||| c <<< ((64#64 - Un.eval (.zext 32) n : W64).toNat % 2^32) = _
    rw [BitVec.toNat_sub, u, show (64#64 : W64).toNat = 64 from rfl]
    congr 2
    omega
  · rw [decide_eq_false b, decide_eq_true (by omega), Bool.cond_true, Bool.cond_false,
      BitVec.toNat_add, u, show (4294967232#64 : W64).toNat = 4294967232 from rfl]
    exact congrArg (fun i : Nat => c >>> i) (by omega)

/-- **The invariant before the first step.** -/
theorem start {k : W64} (h : k.toNat ≤ 126)
    (q : (c.toNat * 2^64 + x.toNat) / 2^(k.toNat + 1) < d.toNat) :
    Divide.Going (c.toNat * 2^64 + x.toNat) d.toNat
      ((shifted1 x c k).toNat * 2^64 + (shifted0 x k).toNat) (0#64 : W64).toNat
      ((rest1 c (k + 1#64)).toNat * 2^64 + (rest0 x c (k + 1#64)).toNat) (k + 1#64).toNat := by
  have e : (k + 1#64).toNat = k.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : W64).toNat = 1 from rfl]; omega
  have g := Divide.going_first q
  rw [← wide_toNat (shifted1 x c k), ← wide_toNat (rest1 c _), shifted_eq h,
    rest_eq (by omega) (by omega), e,
    BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    wide_toNat, show 127 - k.toNat = 128 - (k.toNat + 1) by omega,
    show 2^128 = 2^(k.toNat + 1) * 2^(128 - (k.toNat + 1)) by
      rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_right]
  exact g

/-! ## The counter -/

theorem count1 {n : W64} (h : 0 < n.toNat) :
    Bi.add.eval (0#64 + 18446744073709551615#64) (Tr.carry.eval n 18446744073709551615#64 0#64) =
      0#64 := by
  have e : Tr.carry.eval n 18446744073709551615#64 0#64 = 1#64 := by
    show BitVec.ofNat 64 ((n.toNat + 18446744073709551615 + 0) / 2^64) = _
    have := n.isLt
    rw [show (n.toNat + 18446744073709551615 + 0) / 2^64 = 1 by omega]
  rw [e]; rfl

/-- The high word of `d - 1`. -/
theorem above_pred {d : W64} (h : d ≠ 0#64) :
    Tr.carry.eval d 18446744073709551615#64 0#64 + 18446744073709551615#64 = 0#64 := by
  have e := count1 (n := d) (Nat.pos_of_ne_zero fun z => h (BitVec.eq_of_toNat_eq z))
  rw [BitVec.zero_add] at e
  rw [BitVec.add_comm]
  exact e

/-- The number of steps in two words. -/
theorem count0 {k k1 : W64} (z : k1 = 0#64) (h : k.toNat ≤ 126) :
    Bi.add.eval k1 (Tr.carry.eval k 1#64 0#64) = 0#64 := by
  subst z
  have e : Tr.carry.eval k 1#64 0#64 = 0#64 := by
    show BitVec.ofNat 64 ((k.toNat + 1 + 0) / 2^64) = _
    rw [Nat.div_eq_of_lt (by omega)]
  rw [e]; rfl

/-- A test of a number in two words, of which the upper one is 0. -/
theorem two_words {a b : W64} (z : b = 0#64) :
    (Bi.eq.eval (Bi.or.eval a b) 0#64 == 0#64) = !(a == 0#64) := by
  subst z
  show (bit64 (a ||| 0#64 == 0#64) == 0#64) = _
  rw [zero_bit, BitVec.or_zero]

/-! ## The loop -/

/-- A shift of two words by one bit, `shf.l.wrap.b32` twice. -/
def twice (h l : W64) : W64 :=
  Bi.or.eval
    (Un.eval (.zext 32) (Bi.or.eval (Bi.shl.eval (Un.eval (.zext 32) h) 1#64)
      (Bi.shr.eval (Bi.shr.eval l 32#64) 31#64)))
    (Bi.shl.eval (Un.eval (.zext 32) (Bi.or.eval (Bi.shl.eval (Bi.shr.eval h 32#64) 1#64)
      (Bi.shr.eval (Un.eval (.zext 32) h) 31#64))) 32#64)

theorem twice_eq (h l : W64) : twice h l = Divide.shl1 h l := by
  apply BitVec.eq_of_toNat_eq
  rw [Divide.shl1_toNat]
  have lh := h.isLt
  have ll := l.isLt
  have sl (a : W64) (i : Nat) (hi : i < 64) :
      (Bi.shl.eval a (BitVec.ofNat 64 i)).toNat = a.toNat * 2^i % 2^64 := by
    show (a <<< ((BitVec.ofNat 64 i).toNat % 64)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt hi,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have sr (a : W64) (i : Nat) (hi : i < 64) :
      (Bi.shr.eval a (BitVec.ofNat 64 i)).toNat = a.toNat / 2^i := by
    show (a >>> ((BitVec.ofNat 64 i).toNat % 64)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt hi,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have a := sl (Un.eval (.zext 32) h) 1 (by decide)
  have b := sr (Bi.shr.eval l 32#64) 31 (by decide)
  have b' := sr l 32 (by decide)
  have c := sl (Bi.shr.eval h 32#64) 1 (by decide)
  have c' := sr h 32 (by decide)
  have e := sr (Un.eval (.zext 32) h) 31 (by decide)
  rw [low32] at a e
  rw [b'] at b
  rw [c'] at c
  have o1 : (Bi.or.eval (Bi.shl.eval (Un.eval (.zext 32) h) 1#64)
      (Bi.shr.eval (Bi.shr.eval l 32#64) 31#64)).toNat = _ :=
    Divide.or_low 1 (by rw [a]; omega) (by rw [b]; omega)
  have o2 : (Bi.or.eval (Bi.shl.eval (Bi.shr.eval h 32#64) 1#64)
      (Bi.shr.eval (Un.eval (.zext 32) h) 31#64)).toNat = _ :=
    Divide.or_low 1 (by rw [c]; omega) (by rw [e]; omega)
  rw [a, b] at o1
  rw [c, e] at o2
  unfold twice
  have s := sl (Un.eval (.zext 32) (Bi.or.eval (Bi.shl.eval (Bi.shr.eval h 32#64) 1#64)
      (Bi.shr.eval (Un.eval (.zext 32) h) 31#64))) 32 (by decide)
  rw [low32, o2] at s
  show (_ ||| _ : W64).toNat = _
  rw [BitVec.or_comm, Divide.or_low 32 (by rw [s]; omega) (by rw [low32]; omega), s, low32, o1]
  omega

/-- The mask of a step: all ones if the divisor fits. -/
def mask (d r0 r1 x1 : W64) : W64 :=
  Bi.sar.eval (Bi.sub.eval (Bi.sub.eval 0#64 (twice r1 r0))
    (Tr.borrow.eval (d + 18446744073709551615#64) (twice r0 x1) 0#64)) 63#64

/-- **One step**, with the terms of the executor. -/
theorem step {N : Nat} {c n r0 r1 x0 x1 : W64}
    (g : Divide.Going N d.toNat (x1.toNat * 2^64 + x0.toNat) c.toNat (r1.toNat * 2^64 + r0.toNat)
      n.toNat) (h0 : 0 < n.toNat) (h1 : n.toNat ≤ 127) :
    Divide.Going N d.toNat
      ((twice x1 x0).toNat * 2^64 + (Bi.or.eval c (Bi.shl.eval x0 1#64)).toNat)
      (Bi.and.eval (mask d r0 r1 x1) 1#64).toNat
      ((Bi.sub.eval (twice r1 r0)
          (Tr.borrow.eval (twice r0 x1) (Bi.and.eval (mask d r0 r1 x1) d) 0#64)).toNat * 2^64 +
        (Bi.sub.eval (twice r0 x1) (Bi.and.eval (mask d r0 r1 x1) d)).toNat)
      (n + 18446744073709551615#64).toNat := by
  have m (a : W64) : a + 18446744073709551615#64 = a - 1#64 := by
    rw [BitVec.sub_eq_add_neg, show -(1#64) = (18446744073709551615#64 : W64) from by decide]
  have t := Divide.step g h0 h1 rfl
  rw [← twice_eq, ← twice_eq, ← twice_eq] at t
  unfold mask
  rw [m, m]
  exact t

/-- **The low word of the quotient** after the last step. -/
theorem last {c' x0 x1 n : W64} {r : Nat} (z : n = 0#64)
    (g : Divide.Going (c.toNat * 2^64 + x.toNat) d.toNat (x1.toNat * 2^64 + x0.toNat) c'.toNat
      r n.toNat) :
    Bi.or.eval c' (Bi.shl.eval x0 1#64) = Div128.quotient 0 [x, c, d, 0#64] := by
  subst z
  apply BitVec.eq_of_toNat_eq
  obtain ⟨q, -⟩ := Divide.going_done g
  have l := x0.isLt
  rw [quotient_nat, ← q]
  refine (Divide.low_toNat g.1).trans ?_
  have := g.1
  omega

end AsIf.Machine.DivideWords
