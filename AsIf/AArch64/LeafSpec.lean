import AsIf.Machine.Arith
import AsIf.Machine.Float
import AsIf.Machine.Lift
import AsIf.Optimizations.CastWindow

/-!
What the leaves of `kernels/leaf_image` compute, for both instruction sets.

`meanGuard` and `tryScale` are the C functions `as_if_mean_guard` and `as_if_try_scale` on words. A
result is the pair of the C function as one word: the upper half is 1 if the result counts, and the
lower half has its bits.

`meanGuard_correct` and `tryScale_correct` say what a result that counts means: it has the bits that
the serial loop gives. They hold for every tree of sums `t`, by `SquareMean.correct` and
`CastWindow.observe_correct`. A result that does not count is the word 0 and says nothing.

Not covered:

* The image is built from the portable branch of `square_mean.h` and `observed_scale.h`. The branch
  with SSE (`AS_IF_MEAN_X86`), and copies of either function inside of a kernel, are other machine
  code.
* That `t` is such a tree of sums is a hypothesis. No theorem shows it for the bytes of
  `as_if_mean_tree`.
* The inputs of the loops are not NaNs.
-/

namespace AsIf.Leaf
open Grid Format IEEE754 Optimizations Optimizations.OrderedMean
open Math64 hiding fdiv

set_option exponentiation.threshold 2200

/-! ## The functions -/

/-- `accepted << 32 | bits`. -/
def pack (r : Option W) : W64 :=
  match r with
  | none => 0#64
  | some a => Machine.up a + 0x100000000#64

def inf : W64 := 0x7ff0000000000000#64

/-- The encodings `r` steps below and above `p`, inside of the numbers that are not negative. -/
def below (p r : W64) : W64 := bif BitVec.ult r p then p - r else 0#64
def above (p r : W64) : W64 := bif BitVec.ult (p + r) inf then p + r else inf

/-- `as_if_mean_guard`. -/
def meanGuard (t : W64) (n : W) : Option W :=
  let d := Machine.up n - 1#64
  let a := d2f (ddiv (below t d) (u32d n))
  let b := d2f (ddiv (above t d) (u32d n))
  bif !(n == 0#32) && !BitVec.ult inf t && feq a b then some a else none

/-- `1.0f / sqrtf(m + eps)`. -/
def scale (eps m : W) : W := MathCore.fdiv 0x3f800000#32 (MathCore.sqrtf (MathCore.fadd m eps))

/-- `as_if_try_scale`. -/
def tryScale (t : W64) (n : W) (reciprocal : W64) (eps : W) : Option W :=
  let p := dmul t reciprocal
  let r := Machine.up n <<< 1 - 1#64
  let a := scale eps (d2f (below p r))
  let b := scale eps (d2f (above p r))
  bif !(n == 0#32) && !BitVec.ult 0x8000000#32 n &&
      BitVec.ult t (inf - (Machine.up n - 1#64)) && feq a b then
    some a else none

/-- The contract of `as_if_mean_guard_leaf`, for all words. -/
def meanGuardC (c : Machine.Sym.Call) : Machine.Sym.Callee where
  call := c
  f
    | _, [t, n] => pack (meanGuard t (Machine.lo n))
    | _, _ => 0#64

/-- The contract of `as_if_try_scale_leaf`. For `n ≠ 0` the reciprocal is finite and not negative.
All other words are free. -/
def tryScaleC (c : Machine.Sym.Call) : Machine.Sym.Callee where
  call := c
  pre
    | [_, n, r, _] => Machine.lo n ≠ 0#32 → r.toNat < 0x7ff0000000000000
    | _ => False
  f
    | _, [t, n, r, eps] => pack (tryScale t (Machine.lo n) r (Machine.lo eps))
    | _, _ => 0#64

/-! ## Operations on words -/

theorem ddiv_word {a b : W64} (ha : a.toNat ≤ binary64.inf) (hb : 0 < b.toNat)
    (hb' : b.toNat < binary64.inf) :
    (ddiv a b).toNat = fdiv binary64 .rn 0 a.toNat b.toNat ∧
      (ddiv a b).toNat ≤ binary64.inf := by
  have room : (binary64.inf : Nat) < binary64.sign := binary64.room
  have ma : a.toNat % binary64.sign = a.toNat := Nat.mod_eq_of_lt (by omega)
  have mb : b.toNat % binary64.sign = b.toNat := Nat.mod_eq_of_lt (by omega)
  have c1 : ¬(binary64.inf < a.toNat ∨ binary64.inf < b.toNat) := by omega
  have c2 : ¬(a.toNat = binary64.inf ∧ b.toNat = binary64.inf) := by omega
  have c3 : ¬(a.toNat = 0 ∧ b.toNat = 0) := by omega
  have same : fdiv binary64 .rn 0x7ff8000000000000 a.toNat b.toNat =
      fdiv binary64 .rn 0 a.toNat b.toNat := by
    simp only [fdiv, ma, mb, c1, c2, c3, ↓reduceIte]
  have le : fdiv binary64 .rn 0 a.toNat b.toNat ≤ binary64.inf := by
    have sa : ¬binary64.sign ≤ a.toNat := by omega
    have sb : ¬binary64.sign ≤ b.toNat := by omega
    simp only [fdiv, ma, mb, c1, c2, c3, sa, sb, ↓reduceIte, decide_false, Bool.xor_false,
      Format.pack, Bool.false_eq_true]
    split
    · exact Nat.le_refl _
    split
    · exact Nat.zero_le _
    · exact roundMag_bound _ _ _ (Division.positive binary64.nt hb) _
  have e : (ddiv a b).toNat = fdiv binary64 .rn 0 a.toNat b.toNat := by
    unfold ddiv Float64.div
    rw [BitVec.toNat_ofNat, same]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le (by decide))
  exact ⟨e, e ▸ le⟩

theorem d2f_word {a : W64} (ha : a.toNat ≤ binary64.inf) :
    (d2f a).toNat = f64ToF32Mode .rn a.toNat ∧ (d2f a).toNat ≤ binary32.inf := by
  have room : (binary64.inf : Nat) < binary64.sign := binary64.room
  have ma : a.toNat % binary64.sign = a.toNat := Nat.mod_eq_of_lt (by omega)
  have le := (narrow_order (Nat.le_refl a.toNat) ha).2
  have small : ∀ {n}, n ≤ binary32.inf → (BitVec.ofNat 32 n).toNat = n := fun h => by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))
  have e : d2f a = BitVec.ofNat 32 (f64ToF32Mode .rn a.toNat) := by
    unfold d2f
    rcases Nat.eq_or_lt_of_le ha with e | l
    · rw [e]; decide +kernel
    · rw [CastWindow.cast_eq ha]
      have r : Fused.read binary64 a.toNat = .finite ↑(value binary64.n a.toNat) false := by
        unfold Fused.read
        dsimp only
        rw [ma, ite_eq_right (by omega), ite_eq_right (by omega), decide_eq_false (by omega)]
        rfl
      rw [r]
      have n : Fused.negative (↑(value binary64.n a.toNat)) false = false := by
        simp [Fused.negative]
      simp only [n, Format.pack, Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]
  rw [e, small le]
  exact ⟨rfl, le⟩

theorem u32d_word (n : W) : (u32d n).toNat = count n.toNat := by
  have k : (2 : Int)^1074 = ((2^binary64.q : Nat) : Int) := (Int.natCast_pow 2 1074).symm
  have z (a : Nat) : Fused.negative (↑a) false = false := by simp [Fused.negative]
  unfold u32d dofInteger count
  rw [Float64.stored, k, ← Int.natCast_mul, z, Int.natAbs_natCast]
  simp only [Format.pack, Bool.false_eq_true, ↓reduceIte]

theorem count_word {n : W} (h : n ≠ 0#32) :
    0 < (u32d n).toNat ∧ (u32d n).toNat < binary64.inf := by
  have p : 0 < n.toNat := Nat.pos_of_ne_zero fun e => h (BitVec.eq_of_toNat_eq e)
  have := count_exact p (by omega)
  rw [u32d_word]
  exact ⟨this.1, this.2.1⟩

theorem dmul_word {a b : W64} (ha : a.toNat < binary64.inf) (hb : b.toNat < binary64.inf) :
    (dmul a b).toNat = fmul binary64 .rn 0 a.toNat b.toNat ∧ (dmul a b).toNat ≤ binary64.inf := by
  have read {a : Nat} (ha : a < binary64.inf) :
      Fused.read binary64 a = .finite (value binary64.n a) false := by
    have room := Nat.lt_trans ha binary64.room
    unfold Fused.read
    simp [Nat.mod_eq_of_lt room, Nat.not_lt.mpr (Nat.le_of_lt ha), Nat.ne_of_lt ha,
      Nat.not_le.mpr room]
  have z (a : Nat) : Fused.negative (↑a) false = false := by simp [Fused.negative]
  have le := (round_correct binary64 (Nat.pow_pos (n := binary64.q) (by decide : 0 < 2))
    (value binary64.n a.toNat * value binary64.n b.toNat)).1
  have e : (dmul a b).toNat = fmul binary64 .rn 0 a.toNat b.toNat := by
    rw [fmul_nonneg_rn binary64 0 ha hb]
    unfold dmul Float64.mul
    rw [read ha, read hb]
    simp only [Fused.Exact.mul, ← Int.natCast_mul, z, Bool.xor_self, Fused.write, Format.pack,
      Bool.false_eq_true, ↓reduceIte, Fused.magnitude, Int.natAbs_natCast]
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le (by decide))
  refine ⟨e, ?_⟩
  rw [e, fmul_nonneg_rn binary64 0 ha hb]
  exact le

/-- Equal floats have equal bits, or both are zero. -/
theorem feq_same {a b : W} (h : feq a b = true) :
    a = b ∨ (a.toNat % 2^31 = 0 ∧ b.toNat % 2^31 = 0) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold MathCore.feq Ordered.ordEq at h
  obtain ⟨p, e⟩ := of_decide_eq_true h
  have fin : ∀ {x : W}, 0 < Ordered.word binary32 x.toNat → x.toNat % 2^31 ≤ 0x7f800000 := by
    intro x hx
    apply Nat.le_of_not_gt
    intro bad
    rw [Ordered.word_nan bad] at hx
    exact absurd hx (Nat.lt_irrefl _)
  have fa := fin p
  have fb := fin (e ▸ p)
  rw [Ordered.word_of_nonnan binary32 (d := a.toNat) ha fa,
    Ordered.word_of_nonnan binary32 (d := b.toNat) hb fb] at e
  unfold Ordered.signed Ordered.zero at e
  change (if decide (2^31 ≤ a.toNat) = true then 0x7f800000 + 1 - a.toNat % 2^31
    else 0x7f800000 + 1 + a.toNat % 2^31) = (if decide (2^31 ≤ b.toNat) = true
    then 0x7f800000 + 1 - b.toNat % 2^31 else 0x7f800000 + 1 + b.toNat % 2^31) at e
  by_cases sa : 2^31 ≤ a.toNat <;> by_cases sb : 2^31 ≤ b.toNat <;>
    simp only [sa, sb, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] at e
  · exact .inl (BitVec.eq_of_toNat_eq (by omega))
  · exact .inr (by omega)
  · exact .inr (by omega)
  · exact .inl (BitVec.eq_of_toNat_eq (by omega))

/-- Equal floats that are not negative have equal bits. -/
theorem feq_bits {a b : W} (ha : a.toNat ≤ binary32.inf) (hb : b.toNat ≤ binary32.inf)
    (h : feq a b = true) : a = b := by
  have ha : a.toNat ≤ 0x7f800000 := ha
  have hb : b.toNat ≤ 0x7f800000 := hb
  rcases feq_same h with e | ⟨h, k⟩
  · exact e
  · exact BitVec.eq_of_toNat_eq (by omega)

/-- `ucomiss` with the tests `jne` and `jp`. -/
theorem feq_flags (a b : W) : feq a b =
    (!(flt a b || flt b a) && !(Machine.isNaN32 a || Machine.isNaN32 b)) := by
  have nan : ∀ x : W, Machine.isNaN32 x = decide (Ordered.word binary32 x.toNat = 0) := by
    intro x
    unfold Machine.isNaN32
    by_cases h : 0x7f800000 < x.toNat % 2^31
    · rw [decide_eq_true h, Ordered.word_nan h]; rfl
    · have p : 0 < Ordered.word binary32 x.toNat := by
        have g : binary32.sign = 2^31 := rfl
        have i : binary32.inf = 0x7f800000 := rfl
        rw [Ordered.word_of_nonnan binary32 (d := x.toNat) x.isLt (by rw [g, i]; omega)]
        unfold Ordered.signed Ordered.zero
        rw [g, i]
        split <;> omega
      rw [decide_eq_false h, decide_eq_false (by omega)]
  rw [nan, nan]
  unfold MathCore.feq MathCore.flt Ordered.ordEq Ordered.ordLt
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not]
  change (0 < Ordered.word binary32 a.toNat ∧
      Ordered.word binary32 a.toNat = Ordered.word binary32 b.toNat) ↔
    (¬(0 < Ordered.word binary32 a.toNat ∧
        Ordered.word binary32 a.toNat < Ordered.word binary32 b.toNat) ∧
      ¬(0 < Ordered.word binary32 b.toNat ∧
        Ordered.word binary32 b.toNat < Ordered.word binary32 a.toNat)) ∧ _
  omega

theorem pack_some (a : W) : pack (some a) = Machine.up a ||| 0x100000000#64 :=
  (Machine.up_or_high a _ (by decide)).symm

/-! ## The functions in the form of the machine code -/

theorem below_code (p r : W64) : below p r = bif BitVec.ult p r then 0#64 else p - r := by
  unfold below
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide]
  rcases Nat.lt_trichotomy r.toNat p.toNat with h | h | h
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [BitVec.eq_of_toNat_eq h, BitVec.sub_self, Bool.cond_self]
  · rw [decide_eq_false (by omega), decide_eq_true h]; rfl

theorem meanGuard_none {t : W64} {n : W} (h : (BitVec.ult inf t || n == 0#32) = true) :
    meanGuard t n = none := by
  unfold meanGuard
  rcases (Bool.or_eq_true ..).mp h with h | h <;>
    simp only [h, Bool.not_true, Bool.and_false, Bool.false_and, Bool.cond_false]

theorem meanGuard_some {t : W64} {n : W} (h : (BitVec.ult inf t || n == 0#32) = false) :
    meanGuard t n = bif feq (d2f (ddiv (below t (Machine.up n - 1#64)) (u32d n)))
        (d2f (ddiv (above t (Machine.up n - 1#64)) (u32d n))) then
      some (d2f (ddiv (below t (Machine.up n - 1#64)) (u32d n))) else none := by
  obtain ⟨h, k⟩ := Bool.or_eq_false_iff.mp h
  unfold meanGuard
  simp only [h, k, Bool.not_false, Bool.true_and]

/-- Clang adds the operands in the other order. -/
theorem scale_code (eps m : W) :
    MathCore.fdiv 0x3f800000#32 (MathCore.sqrtf (MathCore.fadd eps m)) = scale eps m := by
  have : MathCore.fadd eps m = MathCore.fadd m eps := by
    unfold MathCore.fadd EFT.Lane.add
    rw [AsIf.Machine.add_comm']
  rw [this]; rfl

/-- The test `n && n <= 1 << 27`. -/
theorem range_code (n : W) :
    (!(n == 0#32) && !BitVec.ult 0x8000000#32 n) = BitVec.ult (n - 1#32) 0x8000000#32 := by
  have l := n.isLt
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    BitVec.toNat_eq, BitVec.ult_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
    BitVec.toNat_sub]
  change (¬n.toNat = 0 ∧ ¬2^27 < n.toNat) ↔ (2^32 - 1 + n.toNat) % 2^32 < 2^27
  omega

/-- The same test, on the high bits. -/
theorem range_high (n : W) :
    ((n - 0x8000001#32) >>> 27).ult 31#32 = !BitVec.ult (n - 1#32) 0x8000000#32 := by
  have l := n.isLt
  rw [Machine.shr_ult _ 27 31 (by decide), BitVec.ult_eq_decide, BitVec.ult_eq_decide,
    ← decide_not, decide_eq_decide, BitVec.toNat_sub, BitVec.toNat_sub]
  change (2^32 - 0x8000001 + n.toNat) % 2^32 < 31 * 2^27 ↔ ¬(2^32 - 1 + n.toNat) % 2^32 < 2^27
  omega

theorem range_word {n : W} (h : BitVec.ult (n - 1#32) 0x8000000#32 = true) :
    0 < n.toNat ∧ n.toNat ≤ 2^27 := by
  have l := n.isLt
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub] at h
  change (2^32 - 1 + n.toNat) % 2^32 < 2^27 at h
  omega

theorem pos_ne {n : W} (h : 0 < n.toNat) : n ≠ 0#32 := fun e => by
  rw [e] at h; exact absurd h (by decide)

theorem up_pred {n : W} (h : 0 < n.toNat) : Machine.up (n - 1#32) = Machine.up n - 1#64 := by
  have l := n.isLt
  apply BitVec.eq_of_toNat_eq
  rw [Machine.toNat_up, BitVec.toNat_sub, BitVec.toNat_sub, Machine.toNat_up]
  change (2^32 - 1 + n.toNat) % 2^32 = (2^64 - 1 + n.toNat) % 2^64
  omega

theorem up_twice {n : W} (h : n.toNat ≤ 2^27) : Machine.up (n <<< 1) = Machine.up n <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [Machine.toNat_up, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Machine.toNat_up,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The number of terms or the sum is out of range. -/
theorem tryScale_none {t r : W64} {n eps : W}
    (h : (BitVec.ult (n - 1#32) 0x8000000#32 && BitVec.ult t (inf - Machine.up (n - 1#32))) =
      false) : tryScale t n r eps = none := by
  unfold tryScale
  rw [range_code]
  cases c : BitVec.ult (n - 1#32) 0x8000000#32 with
  | false => rfl
  | true =>
    rw [c, Bool.true_and, up_pred (range_word c).1] at h
    rw [h]; rfl

theorem tryScale_some {t r : W64} {n eps : W} (c : BitVec.ult (n - 1#32) 0x8000000#32 = true)
    (h : BitVec.ult t (inf - Machine.up (n - 1#32)) = true) :
    tryScale t n r eps =
      bif feq (scale eps (d2f (below (dmul t r) (Machine.up n <<< 1 - 1#64))))
        (scale eps (d2f (above (dmul t r) (Machine.up n <<< 1 - 1#64)))) then
      some (scale eps (d2f (below (dmul t r) (Machine.up n <<< 1 - 1#64)))) else none := by
  rw [up_pred (range_word c).1] at h
  unfold tryScale
  rw [range_code, c, h]
  rfl

/-- The product with the reciprocal is a number. -/
theorem dmul_number {t r : W64} {n : W} (hr : r.toNat < 0x7ff0000000000000)
    (h : BitVec.ult t (inf - Machine.up (n - 1#32)) = true) :
    Machine.isNaN64 (dmul t r) = false := by
  have ht : t.toNat < 0x7ff0000000000000 := by
    have l := (n - 1#32).isLt
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub, Machine.toNat_up] at h
    change _ < (2^64 - (n - 1#32).toNat + 0x7ff0000000000000) % 2^64 at h
    omega
  have := (dmul_word ht hr).2
  change _ ≤ 0x7ff0000000000000 at this
  unfold Machine.isNaN64
  exact decide_eq_false (by omega)

/-! ## The mean -/

theorem below_word {p r : W64} : (below p r).toNat = p.toNat - r.toNat := by
  unfold below
  rw [BitVec.ult_eq_decide]
  by_cases h : r.toNat < p.toNat
  · rw [decide_eq_true h, Bool.cond_true, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  · rw [decide_eq_false h, Bool.cond_false, show (0#64).toNat = 0 from rfl]; omega

theorem above_word {p r : W64} (h : p.toNat + r.toNat < 2^64) :
    (above p r).toNat = min (p.toNat + r.toNat) binary64.inf := by
  unfold above
  have e : (p + r).toNat = p.toNat + r.toNat := BitVec.toNat_add_of_lt h
  have i : inf.toNat = binary64.inf := rfl
  rw [BitVec.ult_eq_decide, e, i]
  by_cases h : p.toNat + r.toNat < binary64.inf
  · rw [decide_eq_true h, Bool.cond_true, e]; omega
  · rw [decide_eq_false h, Bool.cond_false, i]; omega

theorem steps_word {n : W} (h : n ≠ 0#32) : (Machine.up n - 1#64).toNat = n.toNat - 1 := by
  have p : n.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have := n.isLt
  rw [BitVec.toNat_sub, Machine.toNat_up]
  change (2^64 - 1 + n.toNat) % 2^64 = _
  omega

theorem mean_word {a : W64} {n : W} (ha : a.toNat ≤ binary64.inf) (h : n ≠ 0#32) :
    (d2f (ddiv a (u32d n))).toNat = mean (count n.toNat) a.toNat ∧
      (d2f (ddiv a (u32d n))).toNat ≤ binary32.inf := by
  obtain ⟨p, q⟩ := count_word h
  obtain ⟨e, l⟩ := ddiv_word ha p q
  obtain ⟨e', l'⟩ := d2f_word l
  exact ⟨by rw [e', e, u32d_word]; rfl, l'⟩

/-- A result of `as_if_mean_guard` that counts is the mean of the squares, as the serial loop with
one accumulator rounds it. `t` is a sum of the same terms in any order and shape. No
input is a NaN. -/
theorem meanGuard_correct {xs ys : List Nat} {t : W64} {n a : W}
    (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf) (len : xs.length = n.toNat)
    (perm : (xs.map SquareMean.term).Perm ys) (tree : OrderDistance.Sum binary64 ys t.toNat)
    (h : meanGuard t n = some a) : a.toNat = SquareMean.reference xs := by
  unfold meanGuard at h
  dsimp only at h
  cases c : (!(n == 0#32) && !BitVec.ult inf t &&
      feq (d2f (ddiv (below t (Machine.up n - 1#64)) (u32d n)))
        (d2f (ddiv (above t (Machine.up n - 1#64)) (u32d n)))) with
  | false => rw [c] at h; exact absurd h (by simp)
  | true =>
    rw [c, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at c
    obtain ⟨⟨n0, t1⟩, e⟩ := c
    have t1 : t.toNat ≤ binary64.inf := by
      rw [BitVec.ult_eq_decide] at t1
      exact Nat.le_of_not_gt (of_decide_eq_false t1)
    have s := steps_word n0
    have nl := n.isLt
    have big : (binary64.inf : Nat) = 0x7ff0000000000000 := rfl
    have w := below_word (p := t) (r := Machine.up n - 1#64)
    have v := above_word (p := t) (r := Machine.up n - 1#64) (by omega)
    rw [s] at w v
    obtain ⟨a1, a2⟩ := mean_word (a := below t (Machine.up n - 1#64)) (by omega) n0
    obtain ⟨b1, b2⟩ := mean_word (a := above t (Machine.up n - 1#64)) (by omega) n0
    have same := feq_bits a2 b2 e
    rw [same, b1, v, w] at a1
    have p : 0 < n.toNat := Nat.pos_of_ne_zero fun e => n0 (BitVec.eq_of_toNat_eq e)
    rw [← SquareMean.correct input (by omega) (by omega) perm tree]
    unfold SquareMean.speculate
    dsimp only
    rw [len, ite_eq_left a1.symm, ← Option.some.inj h, same, b1, v]
    exact a1

/-! ## The scale -/

/-- The square root of a float is never below −0. -/
theorem sqrtf_word (a : W) : (MathCore.sqrtf a).toNat ≤ 2^31 := by
  have ha := a.isLt
  unfold MathCore.sqrtf
  rw [BitVec.toNat_ofNat]
  refine Nat.le_trans (Nat.mod_le ..) ?_
  have lim : binary32.last = 0x7f7fffff := rfl
  have i : binary32.inf = 0x7f800000 := rfl
  have g : binary32.sign = 2^31 := rfl
  change fsqrt binary32 .rn 0x7fc00000 a.toNat ≤ 2^31
  simp only [fsqrt, i, g]
  split
  · decide
  split
  · omega
  split
  · decide
  split
  · decide
  have x : a.toNat % 2^31 ≤ binary32.last := by omega
  have bound := (root_correct binary32.precision x (by
    rw [binary32.endpoint]; exact binary32.one)).1
  omega

/-- The coefficient is never −0. -/
theorem scale_zero {eps m : W} (h : (scale eps m).toNat % 2^31 = 0) : scale eps m = 0#32 := by
  have s := sqrtf_word (MathCore.fadd m eps)
  unfold scale at h ⊢
  generalize MathCore.sqrtf (MathCore.fadd m eps) = r at *
  by_cases e : r.toNat = 2^31
  · rw [show r = 0x80000000#32 from BitVec.eq_of_toNat_eq e] at h
    exact absurd h (by decide +kernel)
  have i : binary32.inf = 0x7f800000 := rfl
  have g : binary32.sign = 2^31 := rfl
  have small : (MathCore.fdiv 0x3f800000#32 r).toNat < 2^31 := by
    unfold MathCore.fdiv Real32.div
    rw [BitVec.toNat_ofNat]
    refine Nat.lt_of_le_of_lt (Nat.mod_le ..) ?_
    change Division.divide binary32 0x7fc00000 0x3f800000 r.toNat < 2^31
    have r1 : ¬2^31 ≤ r.toNat := by omega
    have b1 : ¬2^31 ≤ 0x3f800000 := by decide
    simp only [Division.divide, i, g, r1, b1, decide_false, Bool.xor_false, Format.pack,
      Bool.false_eq_true, ↓reduceIte]
    split
    · decide
    rename_i c
    split
    · decide
    split
    · decide
    · have pos : 0 < r.toNat % 2^31 := by omega
      have := (round_correct binary32 (Division.positive binary32.nt pos)
        (value binary32.n (0x3f800000 % 2^31) * 2^binary32.q)).1
      omega
  exact BitVec.eq_of_toNat_eq (by rw [Nat.mod_eq_of_lt small] at h; exact h)

theorem scale_bits {eps a b : W} (h : feq (scale eps a) (scale eps b) = true) :
    scale eps a = scale eps b := by
  rcases feq_same h with e | ⟨h, k⟩
  · exact e
  · rw [scale_zero h, scale_zero k]

theorem reciprocal_word {n : W} (h : n ≠ 0#32) :
    (ddiv 0x3ff0000000000000#64 (u32d n)).toNat =
      fdiv binary64 .rn 0 0x3ff0000000000000 (count n.toNat) ∧
    (ddiv 0x3ff0000000000000#64 (u32d n)).toNat < binary64.inf := by
  obtain ⟨p, q⟩ := count_word h
  obtain ⟨e, -⟩ := ddiv_word (a := 0x3ff0000000000000#64) (by decide) p q
  rw [u32d_word] at e
  have n0 : 0 < n.toNat := Nat.pos_of_ne_zero fun e => h (BitVec.eq_of_toNat_eq e)
  have nl := n.isLt
  refine ⟨e, ?_⟩
  rw [e]
  change fdiv binary64 .rn 0 0x3ff0000000000000 (count n.toNat) < _
  rw [MeanRank.by_count (by decide +kernel) n0 (by omega),
    show value binary64.n 0x3ff0000000000000 = 2^binary64.q by decide +kernel]
  exact (MeanRank.recip_normal n0
    (Nat.le_trans (Nat.mul_le_mul_right _ (show n.toNat ≤ 2^53 by omega)) (by decide +kernel))).2

/-- A result of `as_if_try_scale` that counts is `1.0f / sqrtf(mean + eps)`, for the mean of the
squares that the serial loop with one accumulator gives. `t` is a sum of the same terms in any order
and shape, and the caller gives the reciprocal of the number of terms. No input is a NaN, and `eps`
is any float. -/
theorem tryScale_correct {xs ys : List Nat} {t : W64} {n eps a : W}
    (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf) (len : xs.length = n.toNat)
    (perm : (xs.map SquareMean.term).Perm ys) (tree : OrderDistance.Sum binary64 ys t.toNat)
    (h : tryScale t n (ddiv 0x3ff0000000000000#64 (u32d n)) eps = some a) :
    a = scale eps (BitVec.ofNat 32 (SquareMean.reference xs)) := by
  unfold tryScale at h
  dsimp only at h
  generalize hr : ddiv 0x3ff0000000000000#64 (u32d n) = r at h
  generalize hp : dmul t r = p at h
  generalize hk : Machine.up n <<< 1 - 1#64 = k at h
  cases c : (!(n == 0#32) && !BitVec.ult 0x8000000#32 n && BitVec.ult t
      (inf - (Machine.up n - 1#64)) &&
      feq (scale eps (d2f (below p k))) (scale eps (d2f (above p k)))) with
  | false => rw [c] at h; exact absurd h (by simp)
  | true =>
    rw [c, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at c
    obtain ⟨⟨⟨n0, n1⟩, t1⟩, e⟩ := c
    have big : (binary64.inf : Nat) = 0x7ff0000000000000 := rfl
    have p0 : 0 < n.toNat := Nat.pos_of_ne_zero fun e => n0 (BitVec.eq_of_toNat_eq e)
    have n1 : n.toNat ≤ 2^27 := by
      rw [BitVec.ult_eq_decide] at n1
      exact Nat.le_of_not_gt (of_decide_eq_false n1)
    have s := steps_word n0
    have t1 : t.toNat + (n.toNat - 1) < binary64.inf := by
      rw [BitVec.ult_eq_decide, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [s]; change _ ≤ 0x7ff0000000000000; omega)), s] at t1
      have t1 := of_decide_eq_true t1
      change t.toNat < 0x7ff0000000000000 - _ at t1
      omega
    obtain ⟨r1, r2⟩ := reciprocal_word n0
    rw [hr] at r1 r2
    obtain ⟨m1, m2⟩ := dmul_word (a := t) (b := r) (by omega) r2
    rw [hp, r1] at m1
    rw [hp] at m2
    have k1 : k.toNat = 2 * (n.toNat - 1) + 1 := by
      rw [← hk, BitVec.toNat_sub, BitVec.toNat_shiftLeft, Machine.toNat_up, Nat.shiftLeft_eq]
      change (2^64 - 1 + n.toNat * 2 % 2^64) % 2^64 = _
      omega
    have w := below_word (p := p) (r := k)
    have v := above_word (p := p) (r := k) (by omega)
    obtain ⟨a1, -⟩ := d2f_word (a := below p k) (by omega)
    obtain ⟨b1, -⟩ := d2f_word (a := above p k) (by omega)
    have back (x : W) : BitVec.ofNat 32 x.toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have done := CastWindow.observe_correct (fun m => scale eps (BitVec.ofNat 32 m)) input
      (by omega) perm tree
    rw [← done]
    unfold CastWindow.observe
    dsimp only
    rw [len, show MeanRank.multiply n.toNat t.toNat = p.toNat from m1.symm, ← k1, ← w, ← v, ← a1,
      ← b1]
    have pass := scale_bits e
    rw [← back (d2f (below p k)), ← back (d2f (above p k))] at pass
    rw [ite_eq_left ⟨n1, t1, pass⟩, back]
    exact (Option.some.inj h).symm

/-! ## The returned words -/

theorem pack_word (a : W) : (pack (some a)).toNat = 2^32 + a.toNat := by
  have l := a.isLt
  have e : pack (some a) = Machine.up a + 0x100000000#64 := rfl
  rw [e, BitVec.toNat_add, Machine.toNat_up, show (0x100000000#64).toNat = 2^32 from rfl]
  omega

/-- The word that `as_if_mean_guard_leaf` returns is 0, or has the mean of the serial loop. -/
theorem meanGuard_word {xs ys : List Nat} {t : W64} {n : W}
    (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf) (len : xs.length = n.toNat)
    (perm : (xs.map SquareMean.term).Perm ys) (tree : OrderDistance.Sum binary64 ys t.toNat) :
    pack (meanGuard t n) = 0#64 ∨
      (pack (meanGuard t n)).toNat = 2^32 + SquareMean.reference xs := by
  cases h : meanGuard t n with
  | none => exact .inl rfl
  | some a => exact .inr (by rw [pack_word, meanGuard_correct input len perm tree h])

/-- The word that `as_if_try_scale_leaf` returns is 0, or has the scale of the serial loop. -/
theorem tryScale_word {xs ys : List Nat} {t : W64} {n eps : W}
    (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf) (len : xs.length = n.toNat)
    (perm : (xs.map SquareMean.term).Perm ys) (tree : OrderDistance.Sum binary64 ys t.toNat) :
    let r := pack (tryScale t n (ddiv 0x3ff0000000000000#64 (u32d n)) eps)
    r = 0#64 ∨
      r.toNat = 2^32 + (scale eps (BitVec.ofNat 32 (SquareMean.reference xs))).toNat := by
  dsimp only
  cases h : tryScale t n (ddiv 0x3ff0000000000000#64 (u32d n)) eps with
  | none => exact .inl rfl
  | some a => exact .inr (by rw [pack_word, tryScale_correct input len perm tree h])

/-- The reciprocal of the caller meets the condition of `tryScaleC`. -/
theorem reciprocal_pre (n : W) (h : n ≠ 0#32) :
    (ddiv 0x3ff0000000000000#64 (u32d n)).toNat < 0x7ff0000000000000 := (reciprocal_word h).2

/-! Both outcomes occur: the sum 1 of one term, no terms, and the sum `2 + 2⁻²³` of two terms, whose
mean is halfway between two floats. -/

example : meanGuard 0x3ff0000000000000#64 1#32 = some 0x3f800000#32 := by decide +kernel
example : meanGuard 0x3ff0000000000000#64 0#32 = none := by decide +kernel
example : meanGuard 0x4000000010000000#64 2#32 = none := by decide +kernel
example : meanGuard 0x4000000018000000#64 2#32 = some 0x3f800001#32 := by decide +kernel
example : tryScale 0x4010000000000000#64 1#32 0x3ff0000000000000#64 0#32 = some 0x3f000000#32 := by
  decide +kernel
example : tryScale 0x4000000030000000#64 2#32 0x3fe0000000000000#64 0#32 = none := by
  decide +kernel
/-- The floats next to this mean are 1 and `1 + 2⁻²³`. Their scales agree, so the result counts. -/
example : tryScale 0x4000000010000000#64 2#32 0x3fe0000000000000#64 0#32 =
    some 0x3f800000#32 := by decide +kernel

end AsIf.Leaf
