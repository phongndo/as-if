import AsIf.GPU.PTX64.Loop
import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.DivideWords
import AsIf.Machine.Math64.Fmod

/-!
**The PTX text of `as_if_fmod_cr` computes the Lean definition**, for all words.

NVPTX has no division of 128 bits, so LLVM writes a loop that finds one bit of the quotient at a
time. The text has it two times: inside of the loop over the exponent, and for the last division.
AtanDivide.lean has one step of it, and DivideWords.lean the leading zeros. This file has the test
and the shifts before it, what the code does with the last remainder, and an invariant for each of
the three loops.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

-- The last division, the loop over the exponent, and the division inside of it.
ptx_lift_loops as_if_fmod_cr [(0xc9, {
      vars := [(140, .word, 64), (144, .word, 53), (160, .word, 64), (172, .word, 64),
        (176, .word, 64), (488, .word, 64), (496, .word, 64), (500, .word, 64), (504, .word, 64),
        (508, .word, 64), (512, .word, 64), (516, .word, 64)]
      regs := [(64, .node 64), (475, .node 65), (492, .const 0), (564, .node 0)] }),
    (0x28, {
      vars := [(133, .word, 32), (137, .word, 7), (140, .word, 64), (144, .word, 53),
        (148, .word, 64), (170, .word, 1), (180, .word, 64), (353, .word, 64)]
      regs := [(64, .node 64), (475, .node 65), (564, .node 0)] }),
    (0x56, {
      vars := [(133, .word, 32), (137, .word, 7), (140, .word, 64), (144, .word, 53),
        (148, .word, 64), (170, .word, 1), (184, .word, 64), (188, .word, 64), (353, .word, 64),
        (528, .word, 64), (536, .word, 64), (540, .word, 64), (544, .word, 64), (548, .word, 64),
        (552, .word, 64), (556, .word, 64)]
      regs := [(64, .node 64), (475, .node 65), (532, .const 0), (564, .node 0)] })]

namespace Fmod

open Math64.Fmod

variable {x y : W64}

/-! ## The loop of a division -/

/-- The registers of the loop, for the dividend `N`: the divisor less one, the last bit of the
quotient, the steps to go, the remainder, and the dividend with the quotient. -/
structure Steps (N : Nat) (n e0 e1 c k0 k1 r0 r1 q0 q1 : W64) : Prop where
  low : e0 = n - 1#64
  high : e1 = 0#64
  short : k1 = 0#64
  pos : 0 < k0.toNat
  few : k0.toNat ≤ 127
  going : Divide.Going N n.toNat (q1.toNat * 2^64 + q0.toNat) c.toNat (r1.toNat * 2^64 + r0.toNat)
    k0.toNat

theorem Steps.next {N : Nat} {n e0 e1 c k0 k1 r0 r1 q0 q1 : W64}
    (h : Steps N n e0 e1 c k0 k1 r0 r1 q0 q1) :
    let x1 := Divide.shl1 r1 r0
    let x2 := Divide.shl1 r0 q1
    let x3 := c ||| q0 <<< 1
    let x4 := BitVec.sshiftRight (e1 - x1 - bit64 (BitVec.ult e0 x2)) 63
    let x5 := k1 - bit64 (k0 == 0#64)
    ((k0 == 1#64 && x5 == 0#64) = true →
        (x3 <<< 1 + (x4 &&& 1#64)).toNat = N / n.toNat % 2^64) ∧
      ((k0 == 1#64 && x5 == 0#64) = false →
        Steps N n e0 e1 (x4 &&& 1#64) (k0 - 1#64) x5 (x2 - (x4 &&& n))
          (x1 - bit64 (BitVec.ult x2 (x4 &&& n))) x3 (Divide.shl1 q1 q0) ∧
        (k0 - 1#64).toNat < k0.toNat) := by
  obtain ⟨rfl, rfl, rfl, pos, few, g⟩ := h
  intro x1 x2 x3 x4 x5
  have g' := Divide.step g pos few (v := x4) rfl
  have h5 : x5 = 0#64 := by
    have : (k0 == 0#64) = false := beq_eq_false_iff_ne.mpr fun z => by
      rw [z] at pos; exact absurd pos (by decide)
    show 0#64 - bit64 (k0 == 0#64) = _
    rw [this]; rfl
  have down : (k0 - 1#64).toNat = k0.toNat - 1 := by
    have := k0.isLt
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
  rw [h5, beq_self_eq_true, Bool.and_true]
  refine ⟨fun e => ?_, fun e => ⟨⟨rfl, rfl, rfl, ?_, by omega, g'⟩, by omega⟩⟩
  · rw [show (k0 - 1#64).toNat = 0 by rw [eq_of_beq e]; rfl] at g'
    have d := Divide.done g' rfl
    rw [Div128.wide_toNat] at d
    have := (x3 <<< 1 + (x4 &&& 1#64)).isLt
    change _ * 2^64 + (x3 <<< 1 + (x4 &&& 1#64)).toNat = _ at d
    omega
  · rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj] at e
    have : (1#64).toNat = 1 := rfl
    omega

/-- The remainder needs only the low word of the quotient. -/
theorem remainder {N : Nat} {a n q : W64} (h0 : 0 < n.toNat) (ha : a.toNat = N % 2^64)
    (hq : q.toNat = N / n.toNat % 2^64) : (a - n * q).toNat = N % n.toNat := by
  have l := n.isLt
  have m := Nat.mod_lt N h0
  have s := Nat.div_add_mod N n.toNat
  rw [BitVec.toNat_sub, BitVec.toNat_mul, hq, Nat.mul_mod_mod, ha]
  generalize n.toNat * (N / n.toNat) = P at *
  omega

/-! ## The shifts before it -/

theorem shl_cut {a : W64} {c : W} {i k : Nat} (hc : c.toNat = i) (hk : i < 64 → k = i) :
    (bif BitVec.ult c 64#32 then a <<< k else 0#64) = a <<< i := by
  rw [ult64, hc]
  by_cases h : i < 64
  · rw [decide_eq_true h, Bool.cond_true, hk h]
  · rw [decide_eq_false h, Bool.cond_false, BitVec.shiftLeft_eq_zero (Nat.le_of_not_lt h)]

theorem shr_cut {a : W64} {c : W} {i k : Nat} (hc : c.toNat = i) (hk : i < 64 → k = i) :
    (bif BitVec.ult c 64#32 then a >>> k else 0#64) = a >>> i := by
  rw [ult64, hc]
  by_cases h : i < 64
  · rw [decide_eq_true h, Bool.cond_true, hk h]
  · rw [decide_eq_false h, Bool.cond_false, BitVec.ushiftRight_eq_zero (Nat.le_of_not_lt h)]

theorem slt64 {c : W} (h : c.toNat < 2^31) : BitVec.slt c 64#32 = decide (c.toNat < 64) := by
  rw [BitVec.slt, show (64#32).toInt = 64 from rfl, BitVec.toInt_eq_toNat_of_lt (by omega)]
  exact decide_eq_decide.2 (by omega)

variable {a b n s : W64}

/-- The first remainder. -/
theorem right_eq (h : s.toNat ≤ 126) :
    AsIf.Machine.wide
      (bif BitVec.ult (lo s + 1#32) 64#32 then b >>> ((s + 1#64).toNat % 64) else 0#64)
      (bif BitVec.slt (lo s + 1#32) 64#32 then
        (bif BitVec.ult (lo s + 1#32) 64#32 then a >>> ((s + 1#64).toNat % 64) else 0#64) |||
          bif BitVec.ult (63#32 - lo s) 64#32 then b <<< (63 - s.toNat % 64) else 0#64
      else bif BitVec.ult (lo s - 63#32) 64#32 then b >>> ((s - 63#64).toNat % 64) else 0#64) =
      AsIf.Machine.wide b a >>> (s.toNat + 1) := by
  have l : (lo s).toNat = s.toNat := by rw [lo_toNat]; omega
  have e1 : (lo s + 1#32).toNat = s.toNat + 1 := by
    rw [BitVec.toNat_add, l, show (1#32).toNat = 1 from rfl]; omega
  have e2 : (s + 1#64).toNat = s.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
  rw [slt64 (by omega), e1, wide_shr, shrLo_eq, shr_cut e1 (by omega), shr_cut e1 (by omega)]
  congr 1
  by_cases c : s.toNat + 1 < 64
  · rw [decide_eq_true c, Bool.cond_true, Bool.cond_true,
      shl_cut (i := 64 - (s.toNat + 1)) _ (by omega)]
    rw [BitVec.toNat_sub, l, show (63#32).toNat = 63 from rfl]; omega
  · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false,
      shr_cut (i := s.toNat + 1 - 64)]
    · rw [BitVec.toNat_sub, l, show (63#32).toNat = 63 from rfl]; omega
    · rw [BitVec.toNat_sub, show (63#64).toNat = 63 from rfl]; omega

/-- The bits of the dividend that are left. -/
theorem left_eq (h : s.toNat ≤ 126) :
    AsIf.Machine.wide (bif BitVec.slt (127#32 - lo s) 64#32 then
        (bif BitVec.ult (127#32 - lo s) 64#32 then b <<< ((127#64 - s).toNat % 64) else 0#64) |||
          bif BitVec.ult (64#32 - (127#32 - lo s)) 64#32 then
            a >>> ((64#32 - (127#32 - lo s)).toNat % 64) else 0#64
      else bif BitVec.ult (63#32 - lo s) 64#32 then a <<< (63 - s.toNat % 64) else 0#64)
      (bif BitVec.ult (127#32 - lo s) 64#32 then a <<< ((127#64 - s).toNat % 64) else 0#64) =
      AsIf.Machine.wide b a <<< (127 - s.toNat) := by
  have l : (lo s).toNat = s.toNat := by rw [lo_toNat]; omega
  have e1 : (127#32 - lo s).toNat = 127 - s.toNat := by
    rw [BitVec.toNat_sub, l, show (127#32).toNat = 127 from rfl]; omega
  have e2 : (127#64 - s).toNat = 127 - s.toNat := by
    rw [BitVec.toNat_sub, show (127#64).toNat = 127 from rfl]; omega
  rw [slt64 (by omega), e1, wide_shl, shlHi_eq, shl_cut e1 (by omega), shl_cut e1 (by omega)]
  congr 1
  by_cases c : 127 - s.toNat < 64
  · have e3 : (64#32 - (127#32 - lo s)).toNat = 64 - (127 - s.toNat) := by
      rw [BitVec.toNat_sub, e1, show (64#32).toNat = 64 from rfl]; omega
    rw [decide_eq_true c, Bool.cond_true, Bool.cond_true, shr_cut e3 (by omega)]
  · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false,
      shl_cut (i := 127 - s.toNat - 64) _ (by omega)]
    rw [BitVec.toNat_sub, l, show (63#32).toNat = 63 from rfl]; omega

/-! ## The test before it -/

/-- The leading zeros of the dividend `b * 2^64 + a`. -/
def zerosN (a b : W64) : W64 := bif b == 0#64 then clz64 a + 64#64 else clz64 b

/-- The steps less one, in two words. -/
def count0 (a b n : W64) : W64 := clz64 n - zerosN a b + 64#64
def count1 (a b n : W64) : W64 := 0#64 - bit64 (BitVec.ult (clz64 n + 64#64) (zerosN a b))

/-- The dividend has more leading zeros than the divisor. -/
def out (s h : W64) : Bool := h == 0#64 && !BitVec.ult s 128#64 || !h == 0#64

theorem zerosN_eq (a b : W64) : zerosN a b = DivideWords.zerosN a b := by
  show (bif b == 0#64 then _ else _) =
    cond (Bi.xor.eval (bit64 (b == 0#64)) 1#64 == 0#64) (clz64 a + 64#64) (clz64 b)
  cases b == 0#64 <;> rfl

/-- What the test means. -/
theorem test (hn : n ≠ 0#64) :
    out (count0 a b n) (count1 a b n) = true ∧ b.toNat * 2^64 + a.toNat < n.toNat ∨
    out (count0 a b n) (count1 a b n) = false ∧ count1 a b n = 0#64 ∧
      (count0 a b n).toNat ≤ 127 ∧
      (b.toNat * 2^64 + a.toNat) / 2^((count0 a b n).toNat + 1) < n.toNat ∧
      ((count0 a b n).toNat = 127 → n.toNat = 1) := by
  have k : (clz64 n + 64#64).toNat ≤ 127 ∧
    2^(127 - (clz64 n + 64#64).toNat) ≤ n.toNat ∧
    n.toNat < 2^(128 - (clz64 n + 64#64).toNat) := DivideWords.zerosD_of hn
  obtain ⟨ld, ad, bd⟩ := k
  have e0 : count0 a b n = clz64 n + 64#64 - zerosN a b := by
    unfold count0
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-_),
      BitVec.add_assoc]
  have big (h : (clz64 n + 64#64).toNat < (zerosN a b).toNat) :
      out (count0 a b n) (count1 a b n) = true := by
    have : count1 a b n = 0xffffffffffffffff#64 := by
      unfold count1; rw [BitVec.ult_eq_decide, decide_eq_true h]; rfl
    unfold out
    rw [this, show (0xffffffffffffffff#64 == 0#64) = false from rfl, Bool.not_false, Bool.or_true]
  rw [zerosN_eq] at big e0
  by_cases z : a = 0#64 ∧ b = 0#64
  · obtain ⟨rfl, rfl⟩ := z
    refine .inl ⟨big ?_, ?_⟩
    · rw [show (DivideWords.zerosN 0#64 0#64).toNat = 128 by decide]; omega
    · have : n.toNat ≠ 0 := fun e => hn (BitVec.eq_of_toNat_eq e)
      show 0 < n.toNat
      omega
  have ⟨ln, an, bn⟩ := DivideWords.zerosN_of z
  by_cases c : (clz64 n + 64#64).toNat < (DivideWords.zerosN a b).toNat
  · refine .inl ⟨big c, Nat.lt_of_lt_of_le bn (Nat.le_trans ?_ ad)⟩
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have e1 : count1 a b n = 0#64 := by
      unfold count1; rw [zerosN_eq, BitVec.ult_eq_decide, decide_eq_false c]; rfl
    have t : (count0 a b n).toNat =
        (clz64 n + 64#64).toNat - (DivideWords.zerosN a b).toNat := by
      rw [e0]; exact BitVec.toNat_sub_of_le (Nat.le_of_not_lt c)
    refine .inr ⟨?_, e1, by omega, ?_, fun e => ?_⟩
    · unfold out
      rw [e1, BitVec.ult_eq_decide, show (128#64).toNat = 128 from rfl, decide_eq_true (by omega)]
      rfl
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), t]
      refine Nat.lt_of_lt_of_le bn (Nat.le_trans ?_ (Nat.mul_le_mul_right _ ad))
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [show (clz64 n + 64#64).toNat = 127 by omega] at bd
      have : 0 < n.toNat := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) ad
      change n.toNat < 2 at bd
      omega

/-- **Without the loop.** `p` is a test that the dividend is zero. -/
theorem early (hn : n ≠ 0#64) {p : Bool} (hp : p = true → b.toNat * 2^64 + a.toNat = 0)
    (h : ((n == 0#64 || p || out (count0 a b n) (count1 a b n)) ||
      count0 a b n == 127#64 && count1 a b n == 0#64) = true) :
    (a - n * bif n == 0#64 || p || out (count0 a b n) (count1 a b n) then 0#64 else a).toNat =
      (b.toNat * 2^64 + a.toNat) % n.toNat := by
  have h0 : 0 < n.toNat := Nat.pos_of_ne_zero fun e => hn (BitVec.eq_of_toNat_eq e)
  have la := a.isLt
  have small (l : b.toNat * 2^64 + a.toNat < n.toNat) :
      (a - n * 0#64).toNat = (b.toNat * 2^64 + a.toNat) % n.toNat := by
    have := n.isLt
    rw [Nat.mod_eq_of_lt l, BitVec.mul_zero, BitVec.sub_zero]; omega
  rw [beq_eq_false_iff_ne.mpr hn, Bool.false_or] at h ⊢
  cases p
  · rw [Bool.false_or] at h ⊢
    rcases test (a := a) (b := b) hn with ⟨e, l⟩ | ⟨e, -, -, -, one⟩
    · rw [e]; exact small l
    · rw [e, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
      have o := one (by rw [h.1]; rfl)
      rw [e, Bool.cond_false, o, Nat.mod_one, show n = 1#64 from BitVec.eq_of_toNat_eq o,
        BitVec.one_mul, BitVec.sub_self]
      rfl
  · have := hp rfl
    rw [Bool.true_or]
    exact small (by omega)

/-- **The registers before the first step.** -/
theorem late (hn : n ≠ 0#64) {p : Bool}
    (h : ((n == 0#64 || p || out (count0 a b n) (count1 a b n)) ||
      count0 a b n == 127#64 && count1 a b n == 0#64) = false) :
    let s := count0 a b n
    let k1 := count1 a b n + bit64 !BitVec.ult s 0xffffffffffffffff#64
    (s == 0xffffffffffffffff#64 && k1 == 0#64) = false ∧
      Steps (b.toNat * 2^64 + a.toNat) n (n - 1#64) ((bit64 !n == 0#64) - 1#64) 0#64 (s + 1#64) k1
        (bif BitVec.slt (lo s + 1#32) 64#32 then
          (bif BitVec.ult (lo s + 1#32) 64#32 then a >>> ((s + 1#64).toNat % 64) else 0#64) |||
            bif BitVec.ult (63#32 - lo s) 64#32 then b <<< (63 - s.toNat % 64) else 0#64
        else bif BitVec.ult (lo s - 63#32) 64#32 then b >>> ((s - 63#64).toNat % 64) else 0#64)
        (bif BitVec.ult (lo s + 1#32) 64#32 then b >>> ((s + 1#64).toNat % 64) else 0#64)
        (bif BitVec.ult (127#32 - lo s) 64#32 then a <<< ((127#64 - s).toNat % 64) else 0#64)
        (bif BitVec.slt (127#32 - lo s) 64#32 then
          (bif BitVec.ult (127#32 - lo s) 64#32 then b <<< ((127#64 - s).toNat % 64) else 0#64) |||
            bif BitVec.ult (64#32 - (127#32 - lo s)) 64#32 then
              a >>> ((64#32 - (127#32 - lo s)).toNat % 64) else 0#64
        else bif BitVec.ult (63#32 - lo s) 64#32 then a <<< (63 - s.toNat % 64) else 0#64) := by
  intro s k1
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  rcases test (a := a) (b := b) hn with ⟨e, -⟩ | ⟨-, e1, le, q, -⟩
  · rw [e] at h1; cases h1
  change s.toNat ≤ 127 at le
  change _ / 2^(s.toNat + 1) < _ at q
  rw [e1, beq_self_eq_true, Bool.and_true] at h2
  have ne : s.toNat ≠ 127 := fun z => ne_of_beq_false h2 (BitVec.eq_of_toNat_eq z)
  have hs : s.toNat ≤ 126 := by omega
  have hk : k1 = 0#64 := by
    show count1 a b n + _ = _
    rw [e1, BitVec.ult_eq_decide, show (0xffffffffffffffff#64).toNat = 2^64 - 1 from rfl,
      decide_eq_true (by omega)]
    rfl
  have up1 : (s + 1#64).toNat = s.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
  refine ⟨?_, rfl, ?_, hk, by omega, by omega, ?_⟩
  · have : (s == 0xffffffffffffffff#64) = false := beq_eq_false_iff_ne.mpr fun z => by
      rw [z] at hs; exact absurd hs (by decide)
    rw [this]; rfl
  · rw [beq_eq_false_iff_ne.mpr hn]; rfl
  · rw [← wide_toNat, ← wide_toNat, ← wide_toNat, left_eq hs, right_eq hs, up1,
      BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, wide_toNat,
      show 127 - s.toNat = 128 - (s.toNat + 1) by omega,
      show 2^128 = 2^(s.toNat + 1) * 2^(128 - (s.toNat + 1)) by
        rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_right]
    exact Divide.going_first q

/-! ## The end -/

/-- What the code does with the last remainder `t`. `z` is its test for zero. -/
def Ends (x y j : W64) (z : Bool) (t : W64) : Prop :=
  if* z then x &&& 0x8000000000000000#64 = as_if_fmod_cr x y else
    if* BitVec.ult j (clz64 t - 11#64) then
      (bif BitVec.ult (lo j) 64#32 then t <<< (j.toNat % 64) else 0#64) +
        (x &&& 0x8000000000000000#64) = as_if_fmod_cr x y else
      have w := lo (clz64 t) - 11#32
      ((j - clz64 t) <<< 52 + bif BitVec.ult w 64#32 then t <<< (w.toNat % 64) else 0#64) +
        (x &&& 0x8000000000000000#64) + 0xb0000000000000#64 = as_if_fmod_cr x y

/-- The same with `e = j + 1`, as it is without a loop over the exponent. -/
def Ends1 (x y e : W64) (z : Bool) (t : W64) : Prop :=
  if* z then x &&& 0x8000000000000000#64 = as_if_fmod_cr x y else
    if* BitVec.ult (e - 1#64) (clz64 t - 11#64) then
      (bif BitVec.ult (lo e - 1#32) 64#32 then t <<< ((e - 1#64).toNat % 64) else 0#64) +
        (x &&& 0x8000000000000000#64) = as_if_fmod_cr x y else
      have w := lo (clz64 t) - 11#32
      ((e - clz64 t) <<< 52 + bif BitVec.ult w 64#32 then t <<< (w.toNat % 64) else 0#64) +
        (x &&& 0x8000000000000000#64) + 0xa0000000000000#64 = as_if_fmod_cr x y

variable {j d m t : W64}

theorem order (a t s b : W64) : a + t + s + b = t + (a + b) + s := by ac_rfl

theorem order1 (a b t s c : W64) : a + b + t + s + c = a + t + s + (b + c) := by ac_rfl

theorem sub_11 (j z : W64) : j - (z - 11#64) = j - z + 11#64 := by
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  have := z.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem down_1 (e z : W64) : e - z = e - 1#64 - z + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have := e.isLt
  have := z.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem exponent_eq (j z : W64) :
    up (lo j - lo z + 11#32) <<< 52 = (j - z) <<< 52 + 0xb0000000000000#64 := by
  rw [lo_exponent, shl_lo, sub_11, BitVec.shiftLeft_add_distrib]
  rfl

theorem ends (h : as_if_fmod_cr x y = pack x t j) (l : t.toNat < 2^53) :
    Ends x y j (t == 0#64) t := by
  refine ⟨fun c => (pack_zero c).trans h.symm, fun c => ?_⟩
  have t0 : t ≠ 0#64 := ne_of_beq_false c
  have b : 11 ≤ (clz64 t).toNat ∧ (clz64 t).toNat < 64 := by
    have l3 : t.toNat.log2 < 53 := (Nat.log2_lt fun c => t0 (BitVec.eq_of_toNat_eq c)).mpr l
    rw [clz64_toNat, ite_eq_right t0]
    omega
  have e : (clz64 t - 11#64).toNat = (clz64 t).toNat - 11 := by
    rw [BitVec.toNat_sub, show (11#64).toNat = 11 from rfl]; omega
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have g := f
    rw [BitVec.ult_eq_decide, decide_eq_true_iff] at g
    rw [fits (by omega), Bool.cond_true]
    exact (pack_low c l f).trans h.symm
  · intro w
    have ew : w.toNat = (clz64 t).toNat - 11 := by
      show (lo (clz64 t) - 11#32).toNat = _
      rw [BitVec.toNat_sub, lo_toNat, show (11#32).toNat = 11 from rfl]; omega
    have p := (pack_high c l f).trans h.symm
    rw [exponent_eq, e] at p
    rw [ult64, ew, decide_eq_true (by omega), Bool.cond_true, ← p]
    exact order ..

theorem ends1 {e : W64} (h : as_if_fmod_cr x y = pack x t (e - 1#64)) (l : t.toNat < 2^53) :
    Ends1 x y e (t == 0#64) t := by
  obtain ⟨p, q⟩ := ends h l
  refine ⟨p, fun c => ⟨fun f => ?_, fun f => ?_⟩⟩
  · have := (q c).1 f
    rw [show lo (e - 1#64) = lo e - 1#32 from AsIf.Machine.lo_sub ..] at this
    exact this
  · have := (q c).2 f
    intro w
    rw [show (e - clz64 t) <<< 52 = (e - 1#64 - clz64 t) <<< 52 + 0x10000000000000#64 by
      rw [down_1, BitVec.shiftLeft_add_distrib]; rfl]
    rw [← this]
    show _ = (_ + bif BitVec.ult w 64#32 then t <<< (w.toNat % 64) else 0#64) + _ + _
    rw [show (0xb0000000000000#64 : W64) = 0x10000000000000#64 + 0xa0000000000000#64 from rfl]
    exact order1 ..

/-! ## The last division -/

/-- The loop of the last division. `a` is the low word of the dividend. -/
def Rest (x y j n a e0 e1 c k0 k1 r0 r1 q0 q1 : W64) : Prop :=
  ∃ N, ∃ t : W64, Steps N n e0 e1 c k0 k1 r0 r1 q0 q1 ∧ 0 < n.toNat ∧ a.toNat = N % 2^64 ∧
    t.toNat = N % n.toNat ∧ as_if_fmod_cr x y = pack x t j ∧ t.toNat < 2^53

/-- The code from the last division on. `P` is about its remainder, and `Q` about the loop. -/
def Last (P : Bool → W64 → Prop) (Q : List W64 → Prop) (j n d m : W64) : Prop :=
  if* BitVec.ult (d &&& 63#64) 12#64 then
    have x7 := bif BitVec.ult (d &&& 63#64) 64#64 then m <<< (d.toNat % 64) else 0#64
    if* (x7 ||| n) &&& 0xffffffff00000000#64 == 0#64 then
      up (lo n) ≠ 0#64 ∧
        have w8 := lo (Tr.rem.eval 0#64 (up (lo x7)) (up (lo n)))
        P (w8 == 0#32) (up w8) else
      n ≠ 0#64 ∧
        have x8 := Tr.rem.eval 0#64 x7 n
        P (x8 == 0#64) x8 else
    have x7 := bif BitVec.ult (d &&& 63#64) 64#64 then m <<< (d.toNat % 64) else 0#64
    have x8 := d &&& 63#64 ^^^ 63#64
    have x9 := bif BitVec.ult x8 64#64 then m >>> 1 >>> (x8.toNat % 64) else 0#64
    have x10 := bif x9 == 0#64 then clz64 x7 + 64#64 else clz64 x9
    have x11 := clz64 n - x10 + 64#64
    have x12 := 0#64 - bit64 (BitVec.ult (clz64 n + 64#64) x10)
    have b13 := n == 0#64 || m == 0#64 ||
      (x12 == 0#64 && !BitVec.ult x11 128#64 || !x12 == 0#64)
    if* b13 || x11 == 127#64 && x12 == 0#64 then
      have x14 := x7 - n * bif b13 then 0#64 else x7
      P (x14 == 0#64) x14 else
      have x14 := x12 + bit64 !BitVec.ult x11 0xffffffffffffffff#64
      have x15 := bif BitVec.ult (127#32 - lo x11) 64#32 then
        x7 <<< ((127#64 - x11).toNat % 64) else 0#64
      if* x11 == 0xffffffffffffffff#64 && x14 == 0#64 then
        have x16 := x7 - n * x15 <<< 1
        P (x16 == 0#64) x16 else
        have w16 := 64#32 - (127#32 - lo x11)
        Q [j, n, x7, n - 1#64, (bit64 !n == 0#64) - 1#64, 0#64, x11 + 1#64, x14,
          bif BitVec.slt (lo x11 + 1#32) 64#32 then
            (bif BitVec.ult (lo x11 + 1#32) 64#32 then
              x7 >>> ((x11 + 1#64).toNat % 64) else 0#64) |||
              bif BitVec.ult (63#32 - lo x11) 64#32 then x9 <<< (63 - x11.toNat % 64) else 0#64
          else bif BitVec.ult (lo x11 - 63#32) 64#32 then
            x9 >>> ((x11 - 63#64).toNat % 64) else 0#64,
          bif BitVec.ult (lo x11 + 1#32) 64#32 then x9 >>> ((x11 + 1#64).toNat % 64) else 0#64, x15,
          bif BitVec.slt (127#32 - lo x11) 64#32 then
            (bif BitVec.ult (127#32 - lo x11) 64#32 then
              x9 <<< ((127#64 - x11).toNat % 64) else 0#64) |||
              bif BitVec.ult w16 64#32 then x7 >>> (w16.toNat % 64) else 0#64
          else bif BitVec.ult (63#32 - lo x11) 64#32 then x7 <<< (63 - x11.toNat % 64) else 0#64]

/-- If two words are below `2^32`, the code divides 32 bits. -/
theorem low_words {a b : W64} (h : ((a ||| b) &&& 0xffffffff00000000#64 == 0#64) = true) :
    a.toNat < 2^32 ∧ b.toNat < 2^32 := by
  have s : (a ||| b) >>> 32 = 0#64 := by
    have f : ((a ||| b) &&& 0xffffffff00000000#64) >>> 32 = 0#64 >>> 32 := by rw [eq_of_beq h]
    rw [BitVec.ushiftRight_and_distrib, BitVec.zero_ushiftRight] at f
    rw [← f]
    apply BitVec.eq_of_toNat_eq
    have := (a ||| b).isLt
    rw [BitVec.toNat_and, show ((0xffffffff00000000#64) >>> 32).toNat = 2^32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [BitVec.ushiftRight_or_distrib, BitVec.or_eq_zero_iff] at s
  have small {c : W64} (e : c >>> 32 = 0#64) : c.toNat < 2^32 := by
    have f := congrArg BitVec.toNat e
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl] at f
    omega
  exact ⟨small s.1, small s.2⟩

theorem up_low {c : W64} (h : c.toNat < 2^32) : up (lo c) = c := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up, lo_toNat, Nat.mod_eq_of_lt h]

theorem and63 (d : W64) : BitVec.ult (d &&& 63#64) 64#64 = true ∧
    BitVec.ult (d &&& 63#64 ^^^ 63#64) 64#64 = true := by
  have a : (d &&& 63#64).toNat < 2^6 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  refine ⟨decide_eq_true a, decide_eq_true ?_⟩
  rw [BitVec.toNat_xor]
  exact Nat.xor_lt_two_pow a (by decide)

theorem last {P : Bool → W64 → Prop} {Q : List W64 → Prop} (g : Loop x y m n d j 0#32)
    (hP : ∀ t, as_if_fmod_cr x y = pack x t j → t.toNat < 2^53 → P (t == 0#64) t)
    (hQ : ∀ a e0 e1 c k0 k1 r0 r1 q0 q1, Rest x y j n a e0 e1 c k0 k1 r0 r1 q0 q1 →
      Q [j, n, a, e0, e1, c, k0, k1, r0, r1, q0, q1]) : Last P Q j n d m := by
  obtain ⟨f1, f2⟩ := and63 d
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, q⟩ := g.short_end h
    intro x7
    have e7 : x7 = m <<< (d.toNat % 64) := by
      show (bif _ then _ else _) = _; rw [f1, Bool.cond_true]
    rw [← e7] at p q
    refine ⟨fun z => ?_, fun _ => ⟨g.ne, ?_⟩⟩
    · obtain ⟨a, b⟩ := low_words z
      rw [up_low b, up_low a]
      refine ⟨g.ne, ?_⟩
      intro w8
      have e8 : up w8 = x7 % n := by
        show up (lo (Tr.rem.eval 0#64 x7 n)) = _
        rw [Math64.Fmodf.rem_eq _ g.ne]
        refine up_low (Nat.lt_of_le_of_lt ?_ a)
        rw [BitVec.toNat_umod]; exact Nat.mod_le _ _
      have z8 : (w8 == 0#32) = (up w8 == 0#64) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj,
          toNat_up]
        rfl
      rw [z8, e8]
      exact hP _ p q
    · intro x8
      have e8 : x8 = x7 % n := Math64.Fmodf.rem_eq _ g.ne
      rw [e8]
      exact hP _ p q
  · obtain ⟨p, q⟩ := g.long_end h (.inr rfl)
    intro x7 x8 x9 x10 x11 x12 b13
    have e7 : x7 = m <<< (d.toNat % 64) := by
      show (bif _ then _ else _) = _; rw [f1, Bool.cond_true]
    have e9 : x9 = m >>> 1 >>> ((d &&& 63#64 ^^^ 63#64).toNat % 64) := by
      show (bif BitVec.ult (d &&& 63#64 ^^^ 63#64) 64#64 then _ else _) = _
      rw [f2, Bool.cond_true]
    rw [← e7, ← e9] at p q
    have r := mod128_toNat x7 x9 g.pos
    have zero (z : (m == 0#64) = true) : x9.toNat * 2^64 + x7.toNat = 0 := by
      rw [e9, e7, eq_of_beq z, BitVec.zero_shiftLeft, BitVec.zero_ushiftRight,
        BitVec.zero_ushiftRight]
      rfl
    refine ⟨fun c => ?_, fun c => ?_⟩
    · intro x14
      have e := early (a := x7) (b := x9) g.ne zero c
      have : x14 = mod128 x7 x9 n := BitVec.eq_of_toNat_eq (e.trans r.symm)
      rw [this]
      exact hP _ p q
    · obtain ⟨no, s⟩ := late (a := x7) (b := x9) g.ne c
      intro x14 x15
      refine ⟨fun c => ?_, fun _ => ?_⟩
      · exact absurd (c.symm.trans no) (by decide)
      · exact hQ _ _ _ _ _ _ _ _ _ _ ⟨_, _, s, g.pos, by
          have := x7.isLt
          omega, r, p, q⟩

/-! ## The loop over the exponent -/

/-- Before a step: `i` of `cnt` steps are done. -/
structure Outer (x y cnt z j n d p m i : W64) : Prop where
  zeros : z = clz64 n
  zero : p = 0#64
  count : cnt = up (lo cnt)
  index : i = up (lo i)
  lt : (lo i).toNat < (lo cnt).toNat
  loop : Loop x y m n d j (lo cnt - lo i)

variable {cnt z p i : W64}

theorem Outer.next (o : Outer x y cnt z j n d p m i) {v : W64} (hv : v = mod128 0#64 m n) :
    ((up (lo i + 1#32) == cnt) = true → Loop x y v n d j 0#32) ∧
      ((up (lo i + 1#32) == cnt) = false → Outer x y cnt z j n d p v (up (lo i + 1#32)) ∧
        (lo cnt - lo (up (lo i + 1#32))).toNat < (lo cnt - lo i).toNat) := by
  obtain ⟨hz, hp, hc, hi, lt, g⟩ := o
  subst hv
  have l := (lo cnt).isLt
  have e : (lo i + 1#32).toNat = (lo i).toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]; omega
  have s : (lo cnt - lo i).toNat = (lo cnt - (lo i + 1#32)).toNat + 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, e]; omega
  have g' := g.next s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : lo cnt = lo i + 1#32 := by rw [← eq_of_beq h, AsIf.Machine.lo_up]
    rw [this, BitVec.sub_self] at g'
    exact g'
  · have ne : (lo i + 1#32).toNat ≠ (lo cnt).toNat := fun z => by
      rw [BitVec.eq_of_toNat_eq z, ← hc, beq_self_eq_true] at h; cases h
    refine ⟨⟨hz, hp, hc, by rw [AsIf.Machine.lo_up], ?_, ?_⟩, ?_⟩
    · rw [AsIf.Machine.lo_up]; omega
    · rw [AsIf.Machine.lo_up]; exact g'
    · rw [AsIf.Machine.lo_up]; omega

/-- The test in the loop, which is true if there is a division. `n = 0` cannot be. -/
theorem turn (hn : n ≠ 0#64) (p q r : Bool) :
    (0#64 == 0#64 && !p && !q && !r) = !((n == 0#64 || p || q) || r) := by
  rw [beq_eq_false_iff_ne.mpr hn]
  cases p <;> cases q <;> cases r <;> rfl

/-! ## The three invariants -/

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [j, n, a, e0, e1, c, k0, k1, r0, r1, q0, q1] =>
    Rest x y j n a e0 e1 c k0 k1 r0 r1 q0 q1
  | [x, y], [cnt, z, j, n, d, p, m, i] => Outer x y cnt z j n d p m i
  | [x, y], [cnt, z, j, n, d, p, e0, e1, i, c, k0, k1, r0, r1, q0, q1] =>
    ∃ m, Outer x y cnt z j n d p m i ∧
      Steps (m.toNat * 2^64 + (0#64).toNat) n e0 e1 c k0 k1 r0 r1 q0 q1
  | _, _ => False

/-- The steps over the exponent count more than those of a division, which are at most 127. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := match vs with
  | [_, _, _, _, _, _, k0, _, _, _, _, _] => k0.toNat
  | [cnt, _, _, _, _, _, _, i] => 1000 * ((lo cnt - lo i).toNat + 1) + 500
  | [cnt, _, _, _, _, _, _, _, i, _, k0, _, _, _, _, _] =>
    1000 * ((lo cnt - lo i).toNat + 1) + k0.toNat
  | _ => 0

/-! ## The start -/

theorem second (x y : W64) : (BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x7ff0000000000000#64 &&
      BitVec.ult ((y &&& 0x7fffffffffffffff#64) - 1#64) 0x7ff0000000000000#64) =
    !((BitVec.ule 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64) ||
      BitVec.ult 0x7ff0000000000000#64 (y &&& 0x7fffffffffffffff#64)) ||
        (y &&& 0x7fffffffffffffff#64 == 0#64)) := by
  rw [inf_ule, pred_inf, Bool.not_or, Bool.not_or, Bool.not_or, Bool.and_assoc]

/-- The exponent of a number, from the maximum with one. -/
theorem exponent (a : W64) : (bif a == 0#64 then 1#64 else a) - 1#64 =
    bif a == 0#64 then 0#64 else a - 1#64 := by
  cases a == 0#64
  · rfl
  · exact BitVec.sub_self 1#64

theorem apart {i j e : W64} (h : e - 1#64 = i) : ~~~j + e = i - j := by
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem Outer.first {c : W} (g : Loop x y m n d j c) (l : BitVec.slt c 1#32 = false) :
    Outer x y (up c) (clz64 n) j n d (bit64 (n == 0#64)) m 0#64 := by
  refine ⟨rfl, ?_, by rw [AsIf.Machine.lo_up], rfl, ?_, ?_⟩
  · rw [beq_eq_false_iff_ne.mpr g.ne]; rfl
  · rw [AsIf.Machine.lo_up, show (lo 0#64).toNat = 0 from rfl]
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [show c = 0#32 from BitVec.eq_of_toNat_eq z] at l
    exact absurd l (by decide)
  · rw [AsIf.Machine.lo_up, show lo 0#64 = 0#32 from rfl, BitVec.sub_zero]; exact g

end Fmod

open Math64.Fmod in
theorem fmod {W : World} : Fulfils W Lib.as_if_fmod_cr Specs.as_if_fmod_cr := by
  ptx_start_loops as_if_fmod_cr [] Fmod.Inv Fmod.left
  · machine_goal [x, y]
    ptx_contract
    rw [ule_inf, Fmod.second]
    refine ⟨fun h1 => (first_case h1).symm, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
    · rw [Bool.not_eq_true'] at h2
      have g := start (x := x) (y := y) rfl rfl ⟨h1, h2⟩
      rw [← sig_fst x, ← sig_fst y, ← sig_snd x, ← sig_snd y, count_eq] at g
      intro x1 x2 x3 x4 x5 x6
      have e4 : x4 - 1#64 = _ := Fmod.exponent x2
      have e6 : x6 = _ - (x4 - 1#64) := Fmod.apart (Fmod.exponent x1)
      have g : Loop x y x3 x5 x6 (x4 - 1#64) (lo (x6 >>> 6)) := by rw [e6, e4]; exact g
      clear_value x3 x4 x5 x6
      refine ⟨fun h3 => ?_, fun h3 => Fmod.Outer.first g h3⟩
      exact Fmod.last (P := Fmod.Ends1 x y x4) (Q := Fmod.Inv [x, y] 201) (g.none h3)
        (fun _ => Fmod.ends1) (fun _ _ _ _ _ _ _ _ _ _ r => r)
    · rw [Bool.not_eq_false'] at h2
      exact (second_case h1 h2).symm
  loop_pieces
  · machine_goal [x, y] [j, n, a, e0, e1, c, k0, k1, r0, r1, q0, q1]
    ptx_contract
    obtain ⟨N, t, s, pos, ha, ht, out, small⟩ := inv
    obtain ⟨done, more⟩ := s.next
    intro x1 x2 x3 x4 x5
    refine ⟨fun h => ?_, fun h => ?_⟩
    · intro x6
      have : x6 = t := BitVec.eq_of_toNat_eq
        ((Fmod.remainder pos ha (done h)).trans ht.symm)
      rw [this]
      exact Fmod.ends out small
    · obtain ⟨s, l⟩ := more h
      exact ⟨⟨N, t, s, pos, ha, ht, out, small⟩, l⟩
  · machine_goal [x, y] [cnt, z, j, n, d, p, m, i]
    ptx_contract
    have o : Fmod.Outer x y cnt z j n d p m i := inv
    have hz := o.zeros
    have hp := o.zero
    have hn := o.loop.ne
    subst hz hp
    intro x1 x2 x3
    have e1 : x1 = Fmod.zerosN 0#64 m := by
      unfold Fmod.zerosN; rw [clz64_zero]; rfl
    have e2 : x2 = Fmod.count0 0#64 m n := by
      show clz64 n - x1 + 64#64 = _; rw [e1]; rfl
    have e3 : x3 = Fmod.count1 0#64 m n := by
      show 0#64 - bit64 (BitVec.ult (clz64 n + 64#64) x1) = _; rw [e1]; rfl
    clear_value x1 x2 x3
    subst e1 e2 e3
    have flip := Fmod.turn hn (m == 0#64) (Fmod.out (Fmod.count0 0#64 m n) (Fmod.count1 0#64 m n))
      (Fmod.count0 0#64 m n == 127#64 && Fmod.count1 0#64 m n == 0#64)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h := Bool.not_eq_true' .. |>.mp (flip.symm.trans h)
      obtain ⟨no, s⟩ := Fmod.late (a := 0#64) (b := m) hn h
      simp only [BitVec.zero_ushiftRight, BitVec.zero_shiftLeft, Bool.cond_self, BitVec.zero_or,
        BitVec.or_zero] at s
      intro x4
      refine ⟨fun c => absurd (c.symm.trans no) (by decide), fun _ => ⟨⟨m, o, s⟩, ?_⟩⟩
      show 1000 * _ + _ < 1000 * _ + 500
      have := s.few
      omega
    · have h := Bool.not_eq_false' .. |>.mp (flip.symm.trans h)
      have e := Fmod.early (a := 0#64) (b := m) hn
        (fun z => by rw [eq_of_beq z]; rfl) h
      rw [Bool.cond_self] at e
      intro x5
      obtain ⟨t, f⟩ := o.next (v := x5)
        (BitVec.eq_of_toNat_eq (e.trans (mod128_toNat _ _ o.loop.pos).symm))
      refine ⟨fun c => ?_, fun c => ⟨(f c).1, ?_⟩⟩
      · refine Fmod.last (P := Fmod.Ends x y j)
          (Q := fun l => Fmod.Inv [x, y] 201 l ∧
            Fmod.left [x, y] 201 l < Fmod.left [x, y] 40 [cnt, clz64 n, j, n, d, 0#64, m, i])
          (t c) (fun _ => Fmod.ends) fun _ _ _ _ _ _ _ _ _ _ r => ⟨r, ?_⟩
        obtain ⟨_, _, s, _⟩ := r
        show BitVec.toNat _ < 1000 * _ + 500
        have := s.few
        omega
      · show 1000 * _ + 500 < 1000 * _ + 500
        have := (f c).2
        rw [AsIf.Machine.lo_up] at this
        omega
  · machine_goal [x, y] [cnt, z, j, n, d, p, e0, e1, i, c, k0, k1, r0, r1, q0, q1]
    ptx_contract
    obtain ⟨m, o, s⟩ := inv
    obtain ⟨done, more⟩ := s.next
    intro x1 x2 x3 x4 x5
    refine ⟨fun h => ?_, fun h => ?_⟩
    · intro x6
      have e := Fmod.remainder (a := 0#64) o.loop.pos
        (by rw [show (0#64).toNat = 0 from rfl]; omega) (done h)
      obtain ⟨t, f⟩ := o.next (v := x6)
        (BitVec.eq_of_toNat_eq (e.trans (mod128_toNat _ _ o.loop.pos).symm))
      refine ⟨fun e => ?_, fun e => ⟨(f e).1, ?_⟩⟩
      · refine Fmod.last (P := Fmod.Ends x y j)
          (Q := fun l => Fmod.Inv [x, y] 201 l ∧ Fmod.left [x, y] 201 l <
            Fmod.left [x, y] 86 [cnt, z, j, n, d, p, e0, e1, i, c, k0, k1, r0, r1, q0, q1])
          (t e) (fun _ => Fmod.ends) fun _ _ _ _ _ _ _ _ _ _ r => ⟨r, ?_⟩
        obtain ⟨_, _, s, _⟩ := r
        show BitVec.toNat _ < 1000 * _ + _
        have := s.few
        omega
      · show 1000 * _ + 500 < 1000 * _ + _
        have := (f e).2
        rw [AsIf.Machine.lo_up] at this
        omega
    · obtain ⟨s', l⟩ := more h
      refine ⟨⟨m, o, s'⟩, ?_⟩
      show 1000 * _ + _ < 1000 * _ + _
      omega

end AsIf.GPU.PTX64.Machine64
