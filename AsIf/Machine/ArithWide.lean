import AsIf.Machine.ArithSum

/-!
Words of 128 bits as pairs. The simp set `machine_wide` rewrites the 128-bit operations of
`AsIf.Math64.Source` to operations on the halves, in the form that the rules of `machine_simp` give
the machine code. So a proof uses `machine_goal` and then `simp only [machine_wide, machine_simp]`
on the unfolded source.

A shift by a variable amount has the halves `shlHi` and `shrLo`, and `<<<` and `>>>` of one word.
The machine code computes them from a test of the bit 64 of the amount, and rules of `machine_simp`
put them together again. It sees the amount modulo 128, so the source needs a proof that it is
smaller.
-/

namespace AsIf.Machine

open AsIf.Math64

/-- The word of 128 bits with the high half `h` and the low half `l`. -/
def wide (h l : W64) : W128 := h ++ l

theorem wide_toNat (h l : W64) : (wide h l).toNat = h.toNat * 2^64 + l.toNat := by
  unfold wide
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt l.isLt, Nat.shiftLeft_eq]

theorem wide_bit (h l : W64) (i : Nat) :
    (wide h l).getLsbD i = bif decide (i < 64) then l.getLsbD i else h.getLsbD (i - 64) := by
  unfold wide
  rw [BitVec.getLsbD_append]
  by_cases c : i < 64 <;> simp [c]

theorem wide_low (h l : W64) : (wide h l).setWidth 64 = l := by
  apply BitVec.eq_of_toNat_eq
  have := l.isLt
  rw [BitVec.toNat_setWidth, wide_toNat]; omega

theorem wide_high (h l : W64) : (wide h l >>> 64).setWidth 64 = h := by
  apply BitVec.eq_of_toNat_eq
  have := l.isLt
  have := h.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, wide_toNat, Nat.shiftRight_eq_div_pow]; omega

theorem wide_eta (x : W128) : wide ((x >>> 64).setWidth 64) (x.setWidth 64) = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [wide_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

theorem wide_inj {a b c d : W64} : wide a b = wide c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by rw [← wide_high a b, h, wide_high], by rw [← wide_low a b, h, wide_low]⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem wide_beq (a b c d : W64) : (wide a b == wide c d) = (a == c && b == d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, wide_inj]

theorem wide_zext (x : W64) : x.setWidth 128 = wide 0#64 x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_setWidth, wide_toNat, BitVec.toNat_ofNat]; omega

theorem wide_ofNat (n : Nat) :
    BitVec.ofNat 128 n = wide (BitVec.ofNat 64 (n / 2^64)) (BitVec.ofNat 64 n) := by
  apply BitVec.eq_of_toNat_eq
  rw [wide_toNat]; simp only [BitVec.toNat_ofNat]; omega

theorem wide_sext (x : W64) : x.signExtend 128 = wide (x.sshiftRight 63) x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [wide_bit, BitVec.getLsbD_signExtend]
  by_cases c : i < 64
  · simp [c, h]
  · have e : 63 + (i - 64) ≥ 64 ∨ 63 + (i-64) = 63 := by omega
    simp only [c, h, decide_true, decide_false, Bool.true_and, Bool.cond_false, ite_false,
      BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    rcases e with e | e
    · simp [show ¬ (64 ≤ i - 64) by omega, show ¬ (63 + (i-64) < 64) by omega]
    · simp [show i = 64 by omega]

theorem carryOut_toNat (a b : W64) (c : Bool) :
    (a + b + bit64 c).toNat + 2^64 * (carryOut a b c).toNat = a.toNat + b.toNat + c.toNat := by
  have := a.isLt
  have := b.isLt
  have e : (bit64 c).toNat = c.toNat := by cases c <;> rfl
  have : c.toNat ≤ 1 := Bool.toNat_le c
  unfold carryOut
  rw [BitVec.toNat_add, BitVec.toNat_add, e]
  by_cases h : 18446744073709551616 ≤ a.toNat + b.toNat + c.toNat
  · rw [decide_eq_true h, Bool.toNat_true]; omega
  · rw [decide_eq_false h, Bool.toNat_false]; omega

theorem borrowOut_toNat (a b : W64) (c : Bool) :
    (a - b - bit64 c).toNat + b.toNat + c.toNat = a.toNat + 2^64 * (borrowOut a b c).toNat := by
  have := a.isLt
  have := b.isLt
  have e : (bit64 c).toNat = c.toNat := by cases c <;> rfl
  have : c.toNat ≤ 1 := Bool.toNat_le c
  unfold borrowOut
  rw [BitVec.toNat_sub, BitVec.toNat_sub, e]
  by_cases h : a.toNat < b.toNat + c.toNat
  · rw [decide_eq_true h, Bool.toNat_true]; omega
  · rw [decide_eq_false h, Bool.toNat_false]; omega

theorem wide_adc (a b c d : W64) (k : Bool) : wide a b + wide c d + wide 0#64 (bit64 k) =
    wide (a + c + bit64 (carryOut b d k)) (b + d + bit64 k) := by
  apply BitVec.eq_of_toNat_eq
  have h := carryOut_toNat b d k
  have h' := carryOut_toNat a c (carryOut b d k)
  have e : (bit64 k).toNat = k.toNat := by cases k <;> rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, wide_toNat, wide_toNat, wide_toNat, wide_toNat, e,
    BitVec.toNat_ofNat]
  have := (a + c + bit64 (carryOut b d k)).isLt
  have := (b + d + bit64 k).isLt
  generalize (a + c + bit64 (carryOut b d k)).toNat = x at *
  generalize (b + d + bit64 k).toNat = y at *
  generalize (carryOut a c (carryOut b d k)).toNat = z at *
  omega

theorem wide_add (a b c d : W64) :
    wide a b + wide c d = wide (a + c + bit64 (carryOut b d false)) (b + d) := by
  have := wide_adc a b c d false
  simpa [bit64, show wide 0#64 0#64 = 0#128 from rfl] using this

theorem wide_sbb (a b c d : W64) (k : Bool) : wide a b - wide c d - wide 0#64 (bit64 k) =
    wide (a - c - bit64 (borrowOut b d k)) (b - d - bit64 k) := by
  apply BitVec.eq_of_toNat_eq
  have h := borrowOut_toNat b d k
  have h' := borrowOut_toNat a c (borrowOut b d k)
  have e : (bit64 k).toNat = k.toNat := by cases k <;> rfl
  rw [BitVec.toNat_sub, BitVec.toNat_sub, wide_toNat, wide_toNat, wide_toNat, wide_toNat, e,
    BitVec.toNat_ofNat]
  have := (a - c - bit64 (borrowOut b d k)).isLt
  have := (b - d - bit64 k).isLt
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  have : k.toNat ≤ 1 := Bool.toNat_le k
  have := Bool.toNat_le (borrowOut b d k)
  have := Bool.toNat_le (borrowOut a c (borrowOut b d k))
  generalize (a - c - bit64 (borrowOut b d k)).toNat = x at *
  generalize (b - d - bit64 k).toNat = y at *
  generalize (borrowOut a c (borrowOut b d k)).toNat = z at *
  generalize (borrowOut b d k).toNat = z' at *
  omega

theorem wide_sub (a b c d : W64) :
    wide a b - wide c d = wide (a - c - bit64 (BitVec.ult b d)) (b - d) := by
  have := wide_sbb a b c d false
  simpa [bit64, show wide 0#64 0#64 = 0#128 from rfl, borrowOut_false] using this

theorem wide_ult (a b c d : W64) :
    BitVec.ult (wide a b) (wide c d) = borrowOut a c (BitVec.ult b d) := by
  have := b.isLt
  have := d.isLt
  unfold borrowOut BitVec.ult
  rw [wide_toNat, wide_toNat, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  by_cases h : b.toNat < d.toNat
  · rw [decide_eq_true h, Bool.toNat_true]; omega
  · rw [decide_eq_false h, Bool.toNat_false]; omega

theorem mulhu_toNat (a b : W64) : (mulhu a b).toNat = a.toNat * b.toNat / 2^64 := by
  have := Nat.mul_lt_mul'' a.isLt b.isLt
  unfold mulhu
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem wide_mul (a b c d : W64) :
    wide a b * wide c d = wide (mulhu b d + a * d + b * c) (b * d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, wide_toNat, wide_toNat, wide_toNat, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul, mulhu_toNat]
  have e : (a.toNat * 2^64 + b.toNat) * (c.toNat * 2^64 + d.toNat) =
      2^128 * (a.toNat * c.toNat) + 2^64 * (a.toNat * d.toNat + b.toNat * c.toNat) +
        b.toNat * d.toNat := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : a.toNat * 2^64 * (c.toNat * 2^64) = 2^128 * (a.toNat * c.toNat) := by
      rw [Nat.mul_mul_mul_comm, Nat.mul_comm]
    have h2 : a.toNat * 2^64 * d.toNat = 2^64 * (a.toNat * d.toNat) := by
      rw [Nat.mul_right_comm, Nat.mul_comm]
    have h3 : b.toNat * (c.toNat * 2^64) = 2^64 * (b.toNat * c.toNat) := by
      rw [← Nat.mul_assoc, Nat.mul_comm]
    rw [h1, h2, h3]; omega
  rw [e]
  generalize a.toNat * c.toNat = p
  generalize a.toNat * d.toNat = q
  generalize b.toNat * c.toNat = r
  generalize b.toNat * d.toNat = s
  omega

theorem wide_mul_zext (x y : W64) : wide 0#64 x * wide 0#64 y = wide (mulhu x y) (x * y) := by
  rw [wide_mul]; simp

theorem wide_and (a b c d : W64) : wide a b &&& wide c d = wide (a &&& c) (b &&& d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [wide_bit, BitVec.getLsbD_and]; cases decide (i < 64) <;> rfl
theorem wide_or (a b c d : W64) : wide a b ||| wide c d = wide (a ||| c) (b ||| d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [wide_bit, BitVec.getLsbD_or]; cases decide (i < 64) <;> rfl
theorem wide_xor (a b c d : W64) : wide a b ^^^ wide c d = wide (a ^^^ c) (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [wide_bit, BitVec.getLsbD_xor]; cases decide (i < 64) <;> rfl

theorem wide_shl_eq (h l : W64) (n : Nat) : wide h l <<< n =
    wide (bif decide (n < 64) then h <<< n ||| l >>> (64 - n) else l <<< (n - 64)) (l <<< n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_shiftLeft, wide_bit, wide_bit]
  by_cases c : i < 64
  · rw [decide_eq_true c, Bool.cond_true, BitVec.getLsbD_shiftLeft, decide_eq_true hi,
      decide_eq_true c, decide_eq_true (show i - n < 64 by omega), Bool.cond_true]
  · rw [decide_eq_false c, Bool.cond_false, decide_eq_true hi, Bool.true_and]
    by_cases d : n < 64
    · rw [decide_eq_true d, Bool.cond_true, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, decide_eq_true (show i - 64 < 64 by omega), Bool.true_and,
        decide_eq_false (show ¬ i < n by omega), Bool.not_false, Bool.true_and]
      by_cases e : i - n < 64
      · rw [decide_eq_true e, Bool.cond_true, decide_eq_true (show i - 64 < n by omega),
          Bool.not_true, Bool.false_and, Bool.false_or, show 64 - n + (i - 64) = i - n by omega]
      · rw [decide_eq_false e, Bool.cond_false, decide_eq_false (show ¬ i - 64 < n by omega),
          Bool.not_false, Bool.true_and, BitVec.getLsbD_of_ge l _ (by omega), Bool.or_false,
          show i - n - 64 = i - 64 - n by omega]
    · rw [decide_eq_false d, Bool.cond_false, BitVec.getLsbD_shiftLeft,
        decide_eq_true (show i - 64 < 64 by omega), Bool.true_and,
        decide_eq_true (show i - n < 64 by omega), Bool.cond_true,
        show i - 64 - (n - 64) = i - n by omega]
      by_cases e : i < n
      · rw [decide_eq_true e, decide_eq_true (show i - 64 < n - 64 by omega)]
      · rw [decide_eq_false e, decide_eq_false (show ¬ i - 64 < n - 64 by omega)]

theorem wide_shr_eq (h l : W64) (n : Nat) : wide h l >>> n =
    wide (h >>> n) (bif decide (n < 64) then l >>> n ||| h <<< (64 - n) else h >>> (n - 64)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ushiftRight, wide_bit, wide_bit]
  by_cases c : i < 64
  · rw [decide_eq_true c, Bool.cond_true]
    by_cases d : n < 64
    · rw [decide_eq_true d, Bool.cond_true, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, decide_eq_true c, Bool.true_and]
      by_cases e : n + i < 64
      · rw [decide_eq_true e, Bool.cond_true, decide_eq_true (show i < 64 - n by omega),
          Bool.not_true, Bool.false_and, Bool.or_false]
      · rw [decide_eq_false e, Bool.cond_false, decide_eq_false (show ¬ i < 64 - n by omega),
          Bool.not_false, Bool.true_and, BitVec.getLsbD_of_ge l _ (by omega), Bool.false_or,
          show n + i - 64 = i - (64 - n) by omega]
    · rw [decide_eq_false d, Bool.cond_false, BitVec.getLsbD_ushiftRight,
        decide_eq_false (show ¬ n + i < 64 by omega), Bool.cond_false,
        show n + i - 64 = n - 64 + i by omega]
  · rw [decide_eq_false c, Bool.cond_false, BitVec.getLsbD_ushiftRight,
      decide_eq_false (show ¬ n + i < 64 by omega), Bool.cond_false,
      show n + i - 64 = n + (i - 64) by omega]

/-- The high half of `wide h l <<< n`, and the low half of `wide h l >>> n`. -/
def shlHi (h l : W64) (n : Nat) : W64 := (wide h l <<< n >>> 64).setWidth 64
def shrLo (h l : W64) (n : Nat) : W64 := (wide h l >>> n).setWidth 64

theorem wide_shl (h l : W64) (n : Nat) : wide h l <<< n = wide (shlHi h l n) (l <<< n) := by
  unfold shlHi; rw [wide_shl_eq, wide_high]
theorem wide_shr (h l : W64) (n : Nat) : wide h l >>> n = wide (h >>> n) (shrLo h l n) := by
  unfold shrLo; rw [wide_shr_eq, wide_low]

theorem shlHi_eq (h l : W64) (n : Nat) : shlHi h l n =
    bif decide (n < 64) then h <<< n ||| l >>> (64 - n) else l <<< (n - 64) := by
  unfold shlHi; rw [wide_shl_eq, wide_high]
theorem shrLo_eq (h l : W64) (n : Nat) : shrLo h l n =
    bif decide (n < 64) then l >>> n ||| h <<< (64 - n) else h >>> (n - 64) := by
  unfold shrLo; rw [wide_shr_eq, wide_low]

theorem wide_shl_lit (h l : W64) (n : Nat) (hn : n < 64) :
    wide h l <<< n = wide (h <<< n ||| l >>> (64 - n)) (l <<< n) := by
  rw [wide_shl_eq, decide_eq_true hn, Bool.cond_true]
theorem wide_shl_big (h l : W64) (n : Nat) (hn : 64 ≤ n) :
    wide h l <<< n = wide (l <<< (n - 64)) 0#64 := by
  rw [wide_shl_eq, decide_eq_false (by omega), Bool.cond_false, BitVec.shiftLeft_eq_zero hn]
theorem wide_shr_lit (h l : W64) (n : Nat) (hn : n < 64) :
    wide h l >>> n = wide (h >>> n) (h <<< (64 - n) ||| l >>> n) := by
  rw [wide_shr_eq, decide_eq_true hn, Bool.cond_true, BitVec.or_comm]
theorem wide_shr_big (h l : W64) (n : Nat) (hn : 64 ≤ n) :
    wide h l >>> n = wide 0#64 (h >>> (n - 64)) := by
  rw [wide_shr_eq, decide_eq_false (by omega), Bool.cond_false, BitVec.ushiftRight_eq_zero hn]

theorem wide_cond (p : Bool) (a b c d : W64) :
    (bif p then wide a b else wide c d) = wide (bif p then a else c) (bif p then b else d) := by
  cases p <;> rfl

/-- `div` of x86 and `__udivti3`. -/
theorem wide_quot (h l d : W64) : (wide h l / wide 0#64 d).setWidth 64 = Tr.eval .quot h l d := by
  apply BitVec.eq_of_toNat_eq
  unfold Tr.eval
  rw [BitVec.toNat_setWidth, BitVec.toNat_udiv, wide_toNat, wide_toNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
theorem wide_rem (h l d : W64) : (wide h l % wide 0#64 d).setWidth 64 = Tr.eval .rem h l d := by
  apply BitVec.eq_of_toNat_eq
  unfold Tr.eval
  rw [BitVec.toNat_setWidth, BitVec.toNat_umod, wide_toNat, wide_toNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]

theorem cond_pair {α β : Type} (p : Bool) (a c : α) (b d : β) :
    (bif p then (a, b) else (c, d)) = (bif p then a else c, bif p then b else d) := by
  cases p <;> rfl

attribute [machine_wide] cond_pair wide_low wide_zext wide_ofNat wide_sext wide_beq wide_add
  wide_sub wide_ult wide_mul_zext wide_and wide_or wide_xor wide_cond wide_quot wide_rem
attribute [machine_wide high] wide_shl_lit wide_shl_big wide_shr_lit wide_shr_big
attribute [machine_wide low] wide_shl wide_shr wide_mul

/-! ### The same shifts in machine code -/

@[machine_simp] theorem zero_shr (n : Nat) : 0#64 >>> n = 0#64 := BitVec.zero_ushiftRight
@[machine_simp] theorem zero_shr32 (n : Nat) : 0#32 >>> n = 0#32 := BitVec.zero_ushiftRight

/-- The halves for any names of the amounts. The rules below are the case of one name. -/
theorem shlHi_of {h l : W64} {n m k : Nat} (hm : m = n % 64) (hk : k = 63 - n % 64) :
    (bif decide (n % 128 < 64) then h <<< m ||| l >>> 1 >>> k else l <<< m) =
      shlHi h l (n % 128) := by
  subst hm hk
  rw [shlHi_eq]
  by_cases c : n % 128 < 64
  · rw [decide_eq_true c, Bool.cond_true, Bool.cond_true, ← BitVec.shiftRight_add,
      show n % 64 = n % 128 by omega]
    by_cases z : n % 128 = 0
    · rw [z]
    · rw [show 1 + (63 - n % 128) = 64 - n % 128 by omega]
  · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false, show n % 64 = n % 128 - 64 by omega]

theorem shrLo_of {h l : W64} {n m k : Nat} (hm : m = n % 64) (hk : k = 63 - n % 64) :
    (bif decide (n % 128 < 64) then h <<< 1 <<< k ||| l >>> m else h >>> m) =
      shrLo h l (n % 128) := by
  subst hm hk
  rw [shrLo_eq]
  by_cases c : n % 128 < 64
  · rw [decide_eq_true c, Bool.cond_true, Bool.cond_true, ← BitVec.shiftLeft_add,
      show n % 64 = n % 128 by omega, BitVec.or_comm]
    by_cases z : n % 128 = 0
    · rw [z]
    · rw [show 1 + (63 - n % 128) = 64 - n % 128 by omega]
  · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false, show n % 64 = n % 128 - 64 by omega]

@[machine_simp] theorem shlHi_fold (h l : W64) (n : Nat) :
    (bif decide (n % 128 < 64) then h <<< (n % 64) ||| l >>> 1 >>> (63 - n % 64)
      else l <<< (n % 64)) = shlHi h l (n % 128) := shlHi_of rfl rfl
@[machine_simp] theorem shrLo_fold (h l : W64) (n : Nat) :
    (bif decide (n % 128 < 64) then h <<< 1 <<< (63 - n % 64) ||| l >>> (n % 64)
      else h >>> (n % 64)) = shrLo h l (n % 128) := shrLo_of rfl rfl

@[machine_simp] theorem shlHi_fold' (h l : W64) (n : Nat) :
    (bif decide (n % 128 < 64) then l >>> 1 >>> (63 - n % 64) ||| h <<< (n % 64)
      else l <<< (n % 64)) = shlHi h l (n % 128) := by rw [BitVec.or_comm, shlHi_fold]
@[machine_simp] theorem shrLo_fold' (h l : W64) (n : Nat) :
    (bif decide (n % 128 < 64) then l >>> (n % 64) ||| h <<< 1 <<< (63 - n % 64)
      else h >>> (n % 64)) = shrLo h l (n % 128) := by rw [BitVec.or_comm, shrLo_fold]


/-- The complement of the amount has another form. `simp` proves `hk` for the forms it knows. -/
@[machine_simp] theorem shlHi_flip (h l : W64) (n k : Nat) (hk : k % 64 = 63 - n % 64) :
    (bif decide (n % 128 < 64) then h <<< (n % 64) ||| l >>> 1 >>> (k % 64)
      else l <<< (n % 64)) = shlHi h l (n % 128) := shlHi_of rfl hk
@[machine_simp] theorem shlHi_flip' (h l : W64) (n k : Nat) (hk : k % 64 = 63 - n % 64) :
    (bif decide (n % 128 < 64) then l >>> 1 >>> (k % 64) ||| h <<< (n % 64)
      else l <<< (n % 64)) = shlHi h l (n % 128) := by rw [BitVec.or_comm, shlHi_flip _ _ _ _ hk]
@[machine_simp] theorem shrLo_flip (h l : W64) (n k : Nat) (hk : k % 64 = 63 - n % 64) :
    (bif decide (n % 128 < 64) then h <<< 1 <<< (k % 64) ||| l >>> (n % 64)
      else h >>> (n % 64)) = shrLo h l (n % 128) := shrLo_of rfl hk
@[machine_simp] theorem shrLo_flip' (h l : W64) (n k : Nat) (hk : k % 64 = 63 - n % 64) :
    (bif decide (n % 128 < 64) then l >>> (n % 64) ||| h <<< 1 <<< (k % 64)
      else h >>> (n % 64)) = shrLo h l (n % 128) := by rw [BitVec.or_comm, shrLo_flip _ _ _ _ hk]

/-- One half is a constant or missing. -/
@[machine_simp] theorem shlHi_lit (h : W64) (n a b : Nat)
    (e : BitVec.ofNat 64 a >>> 1 = BitVec.ofNat 64 b) :
    (bif decide (n % 128 < 64) then h <<< (n % 64) ||| BitVec.ofNat 64 b >>> (63 - n % 64)
      else BitVec.ofNat 64 a <<< (n % 64)) = shlHi h (BitVec.ofNat 64 a) (n % 128) := by
  rw [← e, shlHi_fold]
@[machine_simp] theorem shlHi_one (h : W64) (n : Nat) :
    (bif decide (n % 128 < 64) then h <<< (n % 64) else 1#64 <<< (n % 64)) =
      shlHi h 1#64 (n % 128) := by
  rw [← shlHi_fold, show (1#64) >>> 1 = 0#64 from rfl, BitVec.zero_ushiftRight, BitVec.or_zero]
@[machine_simp] theorem shlHi_low (l : W64) (n : Nat) :
    (bif decide (n % 128 < 64) then l >>> 1 >>> (63 - n % 64) else l <<< (n % 64)) =
      shlHi 0#64 l (n % 128) := by
  rw [← shlHi_fold, BitVec.zero_shiftLeft, BitVec.zero_or]
@[machine_simp] theorem shrLo_high (h : W64) (n : Nat) :
    (bif decide (n % 128 < 64) then h <<< 1 <<< (63 - n % 64) else h >>> (n % 64)) =
      shrLo h 0#64 (n % 128) := by
  rw [← shrLo_fold, BitVec.zero_ushiftRight, BitVec.or_zero]

@[machine_simp] theorem shl_fold (l : W64) (n : Nat) :
    (bif decide (n % 128 < 64) then l <<< (n % 64) else 0#64) = l <<< (n % 128) := by
  by_cases c : n % 128 < 64
  · rw [decide_eq_true c, Bool.cond_true, show n % 64 = n % 128 by omega]
  · rw [decide_eq_false c, Bool.cond_false, BitVec.shiftLeft_eq_zero (by omega)]
@[machine_simp] theorem shr_fold (h : W64) (n : Nat) :
    (bif decide (n % 128 < 64) then h >>> (n % 64) else 0#64) = h >>> (n % 128) := by
  by_cases c : n % 128 < 64
  · rw [decide_eq_true c, Bool.cond_true, show n % 64 = n % 128 by omega]
  · rw [decide_eq_false c, Bool.cond_false, BitVec.ushiftRight_eq_zero (by omega)]

/-- The high half of a power of two. -/
@[machine_simp] theorem one_fold (n : Nat) :
    (bif decide (n % 128 < 64) then 0#64 else 1#64 <<< (n % 64)) = shlHi 0#64 1#64 (n % 128) := by
  rw [← shlHi_fold]; simp

@[machine_simp] theorem shlHi_zero (h : W64) (n : Nat) : shlHi h 0#64 n = h <<< n := by
  rw [shlHi_eq]
  by_cases c : n < 64
  · rw [decide_eq_true c, Bool.cond_true, BitVec.zero_ushiftRight, BitVec.or_zero]
  · rw [decide_eq_false c, Bool.cond_false, BitVec.zero_shiftLeft,
      BitVec.shiftLeft_eq_zero (by omega)]
@[machine_simp] theorem shrLo_zero (l : W64) (n : Nat) : shrLo 0#64 l n = l >>> n := by
  rw [shrLo_eq]
  by_cases c : n < 64
  · rw [decide_eq_true c, Bool.cond_true, BitVec.zero_shiftLeft, BitVec.or_zero]
  · rw [decide_eq_false c, Bool.cond_false, BitVec.zero_ushiftRight,
      BitVec.ushiftRight_eq_zero (by omega)]
@[machine_simp] theorem shlHi_none (h l : W64) : shlHi h l 0 = h := by
  unfold shlHi; rw [BitVec.shiftLeft_zero, wide_high]
@[machine_simp] theorem shrLo_none (h l : W64) : shrLo h l 0 = l := by
  unfold shrLo; rw [BitVec.ushiftRight_zero, wide_low]

/-- The amount of a 128-bit shift that a test has bounded. -/
theorem amount_lt {x : W64} (h : BitVec.ult x 128#64 = true) : x.toNat % 128 = x.toNat :=
  Nat.mod_eq_of_lt (of_decide_eq_true h)
theorem amount_lt32 {a : W} (h0 : BitVec.slt a 0#32 = false) (h : BitVec.slt a 128#32 = true) :
    a.toNat % 128 = a.toNat := by
  apply Nat.mod_eq_of_lt
  have := a.isLt
  rw [← msb_slt32, msb_nat32] at h0
  rw [BitVec.slt_eq_ult, msb_nat32 a, h0, ult_toNat] at h
  simp only [msb_nat32, BitVec.toNat_ofNat] at h
  simpa using h

end AsIf.Machine
