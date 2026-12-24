import AsIf.Optimizations.PackedKey

/-!
The words that a radix sort reads in place of XLA's comparison. For signed and unsigned
integers, for floats by IEEE 754 totalOrder and for floats in the order of NumPy, the
unsigned order of the word is the order of the comparator, for every bit pattern. So a
stable sort by the words, digit by digit, is the stable sort by the comparator, and one
such sort for each key, the last key first, is the sort by XLA's comparator of several
keys, with a type and a direction for each key (`radix_chain`).

NVIDIA's CUB gives a float key one more rule: -0 sorts as +0. By totalOrder -0 comes
first, so with that rule the sort is wrong (`cubFloat_le`, `cub_zeros_differ`). XLA
avoids it: it passes the float as a signed integer. For the order of NumPy the rule
changes nothing.

Written like the code, for every width `n+1`:
- `ordered`: ApplySignedTotalOrderBits in xla/backends/gpu/hlo/transforms/sort_rewriter.cc and
  BitcastConvertFloatingPointToIntegral in xla/hlo/transforms/expanders/comparison_expander.cc
- `canon`: `_canonicalize_float_for_sort` in jax/_src/lax/lax.py, matched by
  MatchCanonicalizedZerosAndNans in xla/hlo/utils/sort_utils.cc
- `numpyKey`: AddNumpySortKey in sort_rewriter.cc
- `intKey`, `twiddle`, `untwiddle`: TwiddleIn and TwiddleOut in cub/cub/util_type.cuh
- `cubFloatKey`: ProcessFloatMinusZero in cub/cub/block/radix_rank_sort_operations.cuh
- `comparator`: what MatchLexicographicComparator in benchmarks/xla_sorts/xla-sort-rewriter.patch accepts
XLA is at c5670eb1f4, with CCCL 2.8.5, 3.2.0 and 3.4.0. Their three copies agree here.

Scope: comparisons with zero that do not flush subnormals, as on a GPU. Not covered: the
C++, the GPU code of CUB (here a digit pass is any stable sort by that digit), gathers and
transposes, and types without a negative zero.
-/

namespace AsIf.Optimizations.RadixKey

open List SortChain PackedKey

variable {n : Nat}

/-! The maps. -/

/-- `x < 0 ? MAX ^ x : x`, on the bits as a signed integer. -/
def ordered (x : BitVec (n+1)) : BitVec (n+1) := if x.slt 0 then BitVec.intMax (n+1) ^^^ x else x

/-- `key ^ ((key & HIGH_BIT) ? -1 : HIGH_BIT)`. -/
def twiddle (x : BitVec (n+1)) : BitVec (n+1) :=
  x ^^^ if x &&& sign n ≠ 0 then BitVec.allOnes (n+1) else sign n

/-- `key ^ ((key & HIGH_BIT) ? HIGH_BIT : -1)`. -/
def untwiddle (x : BitVec (n+1)) : BitVec (n+1) :=
  x ^^^ if x &&& sign n ≠ 0 then sign n else BitVec.allOnes (n+1)

/-- What the digits of a float key come from in CUB. -/
def cubFloatKey (x : BitVec (n+1)) : BitVec (n+1) :=
  if twiddle x = twiddle (sign n) then twiddle 0 else twiddle x

/-- `isnan(x) ? nan : x == 0 ? 0 : x`. -/
def canon (f : Format) (nan x : BitVec (n+1)) : BitVec (n+1) :=
  if Ordered.ordEq f x.toNat x.toNat then if Ordered.ordEq f x.toNat 0 then 0 else x else nan

def numpyKey (f : Format) (nan x : BitVec (n+1)) : BitVec (n+1) :=
  let c := canon f nan x
  if Ordered.ordLt f c.toNat 0 then ~~~c else sign n ^^^ c

theorem high_iff (x : BitVec (n+1)) : x &&& sign n ≠ 0 ↔ 2^n ≤ x.toNat := by
  have bit : x.getLsbD n = decide (2^n ≤ x.toNat) := BitVec.getLsbD_last x
  rw [sign, BitVec.and_twoPow, bit]
  by_cases h : 2^n ≤ x.toNat
  · simp only [h, decide_true, ↓reduceIte, ne_eq, iff_true]
    intro z
    have := congrArg BitVec.toNat z
    rw [← sign, sign_toNat] at this
    have := Nat.two_pow_pos n
    simp at *
  · simp [h]

theorem negative_iff (x : BitVec (n+1)) : x.slt 0 ↔ 2^n ≤ x.toNat := by
  have := x.isLt
  have pow : 2^(n+1) = 2 * 2^n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [BitVec.slt_iff_toInt_lt, show (0 : BitVec (n+1)).toInt = 0 from BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem not_toNat (x : BitVec (n+1)) : (~~~x).toNat = 2 * 2^n - 1 - x.toNat := by
  rw [BitVec.toNat_not, Nat.pow_succ, Nat.mul_comm]

theorem max_xor_sign : BitVec.intMax (n+1) ^^^ sign n = BitVec.allOnes (n+1) := by
  have : BitVec.intMax (n+1) = ~~~sign n := by
    apply BitVec.eq_of_toNat_eq
    rw [not_toNat, sign_toNat, BitVec.toNat_intMax, Nat.add_sub_cancel]
    omega
  rw [this, ← BitVec.not_xor_left, BitVec.xor_self, BitVec.not_zero]

/-- Flipping the top bit adds or takes away its value. -/
theorem flip_toNat (x : BitVec (n+1)) :
    (x ^^^ sign n).toNat = if 2^n ≤ x.toNat then x.toNat - 2^n else 2^n + x.toNat := by
  have hx := x.isLt
  have pos := Nat.two_pow_pos n
  have low := Nat.xor_mod_two_pow (a := x.toNat) (b := 2^n) (n := n)
  have high := Nat.xor_div_two_pow (a := x.toNat) (b := 2^n) (n := n)
  have split := Nat.div_add_mod (x.toNat ^^^ 2^n) (2^n)
  rw [Nat.pow_succ] at hx
  rw [Nat.mod_self, Nat.xor_zero] at low
  rw [Nat.div_self pos] at high
  rw [BitVec.toNat_xor, sign_toNat]
  by_cases h : 2^n ≤ x.toNat
  · have one : x.toNat / 2^n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have rest : x.toNat % 2^n = x.toNat - 2^n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [one, Nat.xor_self] at high
    rw [high, Nat.mul_zero, low, rest] at split
    rw [ite_eq_left h]
    omega
  · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge h), Nat.zero_xor] at high
    rw [high, Nat.mul_one, low, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)] at split
    rw [ite_eq_right h]
    omega

theorem ordered_eq (x : BitVec (n+1)) :
    ordered x = if 2^n ≤ x.toNat then BitVec.intMax (n+1) ^^^ x else x := by
  simp only [ordered, negative_iff]

theorem twiddle_eq (x : BitVec (n+1)) :
    twiddle x = if 2^n ≤ x.toNat then ~~~x else x ^^^ sign n := by
  simp only [twiddle, high_iff]
  split <;> simp

theorem untwiddle_eq (x : BitVec (n+1)) :
    untwiddle x = if 2^n ≤ x.toNat then x ^^^ sign n else ~~~x := by
  simp only [untwiddle, high_iff]
  split <;> simp

theorem twiddle_toNat (x : BitVec (n+1)) :
    (twiddle x).toNat = if 2^n ≤ x.toNat then 2 * 2^n - 1 - x.toNat else 2^n + x.toNat := by
  rw [twiddle_eq]
  split
  · exact not_toNat x
  · rename_i h; rw [flip_toNat, ite_eq_right h]

/-- XLA's signed integer, with the rule of CUB for signed integers, is CUB's word for a float. -/
theorem intKey_ordered (x : BitVec (n+1)) : intKey (ordered x) = twiddle x := by
  rw [ordered_eq, twiddle_eq, intKey]
  split
  · rw [BitVec.xor_assoc, BitVec.xor_comm x, ← BitVec.xor_assoc, max_xor_sign, BitVec.allOnes_xor]
  · rfl

/-! Every map is a bijection, and the code takes the inverse. -/

theorem intKey_intKey (x : BitVec (n+1)) : intKey (intKey x) = x := by
  rw [intKey, intKey, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem untwiddle_twiddle (x : BitVec (n+1)) : untwiddle (twiddle x) = x := by
  have hx := x.isLt
  have pos := Nat.two_pow_pos n
  rw [Nat.pow_succ] at hx
  rw [untwiddle_eq, twiddle_toNat, twiddle_eq]
  by_cases h : 2^n ≤ x.toNat
  · simp only [h, ↓reduceIte]
    rw [ite_eq_right (by omega), BitVec.not_not]
  · simp only [h, ↓reduceIte]
    rw [ite_eq_left (by omega), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem twiddle_untwiddle (x : BitVec (n+1)) : twiddle (untwiddle x) = x := by
  have hx := x.isLt
  have pos := Nat.two_pow_pos n
  rw [Nat.pow_succ] at hx
  rw [twiddle_eq, untwiddle_eq]
  by_cases h : 2^n ≤ x.toNat
  · simp only [h, ↓reduceIte, flip_toNat]
    rw [ite_eq_right (by omega), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · simp only [h, ↓reduceIte, not_toNat]
    rw [ite_eq_left (by omega), BitVec.not_not]

theorem ordered_eq_twiddle (x : BitVec (n+1)) : ordered x = intKey (twiddle x) := by
  rw [← intKey_ordered, intKey_intKey]

/-- FloatFromOrderedIntegral uses the same map to go back. -/
theorem ordered_ordered (x : BitVec (n+1)) : ordered (ordered x) = x := by
  have hx := x.isLt
  have pos := Nat.two_pow_pos n
  rw [Nat.pow_succ] at hx
  have word : (ordered x).toNat = if 2^n ≤ x.toNat then 2^n + (2 * 2^n - 1 - x.toNat) else x.toNat := by
    rw [ordered_eq_twiddle, intKey, flip_toNat, twiddle_toNat]
    split <;> split <;> omega
  rw [ordered_eq (ordered x), word, ordered_eq]
  by_cases h : 2^n ≤ x.toNat
  · simp only [h, ↓reduceIte]
    rw [ite_eq_left (by omega), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · simp only [h, ↓reduceIte]

/-! Orders. -/

theorem slt_iff (x y : BitVec (n+1)) : x.slt y ↔ (intKey x).toNat < (intKey y).toNat := by
  rw [BitVec.slt_iff_toInt_lt, ← Int.not_le, ← intKey_le, Nat.not_le]

/-- Unsigned `<` of CUB's words is `<` of totalOrder as XLA expands it, for all bit patterns. -/
theorem total_lt (x y : BitVec (n+1)) :
    (twiddle x).toNat < (twiddle y).toNat ↔ (ordered x).slt (ordered y) := by
  rw [slt_iff, intKey_ordered, intKey_ordered]

/-- totalOrder in terms of sign and magnitude: a negative word is below a positive one, and
among negative ones the larger magnitude is below. NaN and zero are not special. -/
theorem total_sign_magnitude {f : Format} (hf : f.sign = 2^n) (s t : Bool) {a b : Nat}
    (ha : a < f.sign) (hb : b < f.sign) {x y : BitVec (n+1)} (hx : x.toNat = f.pack s a)
    (hy : y.toNat = f.pack t b) :
    (ordered x).slt (ordered y) ↔
      s ∧ !t ∨ !s ∧ !t ∧ a < b ∨ s ∧ t ∧ b < a := by
  rw [← total_lt, twiddle_toNat, twiddle_toNat, hx, hy]
  rw [hf] at ha hb
  cases s <;> cases t <;> simp [Format.pack, hf] <;> (repeat' split) <;> omega

private theorem bits {f : Format} (hf : f.sign = 2^n) (x : BitVec (n+1)) :
    ∃ s m, m < f.sign ∧ x.toNat = f.pack s m := by
  have := x.isLt
  rw [Nat.pow_succ, ← hf, Nat.mul_comm] at this
  exact Format.words this

/-- totalOrder refines the numbers: if both are numbers and `x < y`, then x comes first. -/
theorem total_of_number {f : Format} (hf : f.sign = 2^n) {x y : BitVec (n+1)}
    (h : Ordered.ordLt f x.toNat y.toNat) : (ordered x).slt (ordered y) := by
  obtain ⟨s, a, ha, hx⟩ := bits hf x
  obtain ⟨t, b, hb, hy⟩ := bits hf y
  rw [Ordered.ordLt, decide_eq_true_eq, hx, hy] at h
  have na : a ≤ f.inf := by
    refine Nat.le_of_not_lt fun large => ?_
    rw [Ordered.word_nan (by rw [(Format.packed s ha).1]; exact large)] at h
    omega
  have nb : b ≤ f.inf := by
    refine Nat.le_of_not_lt fun large => ?_
    rw [Ordered.word_nan (nan := f.pack t b) (by rw [(Format.packed t hb).1]; exact large)] at h
    omega
  rw [Ordered.word_pack f s na, Ordered.word_pack f t nb] at h
  rw [total_sign_magnitude hf s t ha hb hx hy]
  cases s <;> cases t <;> simp [Ordered.signed] at h ⊢ <;> omega

/-- With CUB's rule for zeros the order is another one, for exactly one pair: +0 before -0 is
no longer out of order. -/
theorem cubFloat_le (x y : BitVec (n+1)) :
    (cubFloatKey x).toNat ≤ (cubFloatKey y).toNat ↔
      (twiddle x).toNat ≤ (twiddle y).toNat ∨ x = 0 ∧ y = sign n := by
  have pos := Nat.two_pow_pos n
  have inj {u v : BitVec (n+1)} : twiddle u = twiddle v ↔ u = v :=
    ⟨fun h => by rw [← untwiddle_twiddle u, h, untwiddle_twiddle], fun h => by rw [h]⟩
  have minus : (twiddle (sign n)).toNat = 2^n - 1 := by
    rw [twiddle_toNat, sign_toNat, ite_eq_left (Nat.le_refl _)]; omega
  have plus : (twiddle (0 : BitVec (n+1))).toNat = 2^n := by
    rw [twiddle_toNat, show (0 : BitVec (n+1)).toNat = 0 from BitVec.toNat_zero, ite_eq_right (by omega), Nat.add_zero]
  have ne {u v : BitVec (n+1)} (h : u ≠ v) : (twiddle u).toNat ≠ (twiddle v).toNat :=
    fun e => h (inj.1 (BitVec.eq_of_toNat_eq e))
  simp only [cubFloatKey, inj]
  by_cases hx : x = sign n <;> by_cases hy : y = sign n <;> simp only [hx, hy, ↓reduceIte, and_true, and_false,
    or_false, Nat.le_refl, true_or]
  · have := ne hy
    rw [minus, plus]
    rw [minus] at this
    omega
  · by_cases h0 : x = 0
    · simp [h0]
    · have := ne h0
      rw [plus] at this
      simp only [h0, or_false, minus, plus]
      omega

/-! The order of NumPy: -0 equals +0, every NaN is equal and last. -/

/-- `nan` is a positive NaN of the format, whose sign is the top bit. -/
structure Canonical (f : Format) (nan : BitVec (n+1)) : Prop where
  sign : f.sign = 2^n
  isNaN : f.inf < nan.toNat
  positive : nan.toNat < 2^n

private theorem number {f : Format} (s : Bool) {m : Nat} (hm : m < f.sign) :
    Ordered.ordEq f (f.pack s m) (f.pack s m) = decide (m ≤ f.inf) := by
  rw [Ordered.ordEq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  by_cases h : m ≤ f.inf
  · simp only [Ordered.word_pack f s h, h, and_true, iff_true]
    unfold Ordered.signed Ordered.zero
    split <;> omega
  · simp only [h, iff_false, Ordered.word_nan (nan := f.pack s m)
      (by rw [(Format.packed s hm).1]; exact Nat.lt_of_not_ge h)]
    omega

private theorem word_zero (f : Format) : Ordered.word f 0 = Ordered.zero f := by
  simpa [Format.pack, Ordered.signed] using Ordered.word_pack f false (Nat.zero_le f.inf)

/-- What `canon` returns: the NaN, +0, or the number itself. -/
theorem canon_eq {f : Format} (nan : BitVec (n+1)) {x : BitVec (n+1)} {s : Bool} {m : Nat}
    (hm : m < f.sign) (hx : x.toNat = f.pack s m) :
    canon f nan x = if f.inf < m then nan else if m = 0 then 0 else x := by
  rw [canon, hx, number s hm]
  by_cases h : m ≤ f.inf
  · have small : ¬ f.inf < m := Nat.not_lt.2 h
    have zero : Ordered.ordEq f (f.pack s m) 0 ↔ m = 0 := by
      rw [Ordered.ordEq, decide_eq_true_eq, Ordered.word_pack f s h, word_zero]
      unfold Ordered.signed Ordered.zero
      split <;> omega
    simp only [h, decide_true, ↓reduceIte, small, zero]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.lt_of_not_ge h]

/-- XLA's word for the order of NumPy is CUB's word for the float that JAX's comparator reads. -/
theorem numpyKey_eq {f : Format} {nan : BitVec (n+1)} (h : Canonical f nan) (x : BitVec (n+1)) :
    numpyKey f nan x = twiddle (canon f nan x) := by
  obtain ⟨s, m, hm, hx⟩ := bits h.sign x
  have neg : Ordered.ordLt f (canon f nan x).toNat 0 ↔ 2^n ≤ (canon f nan x).toNat := by
    have pos := Nat.two_pow_pos n
    have npos := h.positive
    have nnan := h.isNaN
    rw [canon_eq nan hm hx, Ordered.ordLt, decide_eq_true_eq, word_zero]
    by_cases large : f.inf < m
    · have : Ordered.word f nan.toNat = 0 :=
        Ordered.word_nan (by rw [h.sign, Nat.mod_eq_of_lt npos]; exact nnan)
      simp only [large, ↓reduceIte, this]
      omega
    · by_cases h0 : m = 0
      · have zero : (0 : BitVec (n+1)).toNat = 0 := BitVec.toNat_zero
        rw [ite_eq_right large, ite_eq_left h0, zero, word_zero]
        omega
      · simp only [large, h0, ↓reduceIte, hx, Ordered.word_pack f s (Nat.le_of_not_lt large)]
        have := h.sign
        unfold Ordered.signed Ordered.zero Format.pack
        split <;> omega
  simp only [numpyKey, neg, twiddle_eq]
  split
  · rfl
  · exact BitVec.xor_comm _ _

/-- CUB's rule for zeros has nothing to do here. -/
theorem cubFloatKey_canon {f : Format} {nan : BitVec (n+1)} (h : Canonical f nan) (x : BitVec (n+1)) :
    cubFloatKey (canon f nan x) = twiddle (canon f nan x) := by
  obtain ⟨s, m, hm, hx⟩ := bits h.sign x
  have pos := Nat.two_pow_pos n
  have npos := h.positive
  have ne : canon f nan x ≠ sign n := by
    intro e
    have e := congrArg BitVec.toNat e
    rw [canon_eq nan hm hx, sign_toNat] at e
    split at e
    · omega
    · split at e
      · rw [show (0 : BitVec (n+1)).toNat = 0 from BitVec.toNat_zero] at e; omega
      · rw [hx, Format.pack, h.sign] at e
        rw [h.sign] at hm
        split at e <;> omega
  rw [cubFloatKey, ite_eq_right]
  intro e
  exact ne (by rw [← untwiddle_twiddle (canon f nan x), e, untwiddle_twiddle])

/-- The comparator of JAX is the order of cuDF and NumPy in `PackedKey`. -/
theorem numpy_le {f : Format} {nan : BitVec (n+1)} (h : Canonical f nan) (x y : BitVec (n+1)) :
    (!(ordered (canon f nan y)).slt (ordered (canon f nan x))) = floatLe f x y := by
  obtain ⟨s, a, ha, hx⟩ := bits h.sign x
  obtain ⟨t, b, hb, hy⟩ := bits h.sign y
  have pos := Nat.two_pow_pos n
  have npos := h.positive
  have nnan := h.isNaN
  have hs := h.sign
  have word (u : Bool) (m : Nat) (hm : m < f.sign) : Ordered.word f (f.pack u m)
      = if f.inf < m then 0 else Ordered.signed f u m := by
    split
    · rename_i large; exact Ordered.word_nan (by rw [(Format.packed u hm).1]; exact large)
    · rename_i small; exact Ordered.word_pack f u (Nat.le_of_not_lt small)
  have key (z : BitVec (n+1)) (u : Bool) (m : Nat) (hm : m < f.sign) (hz : z.toNat = f.pack u m) :
      (twiddle (canon f nan z)).toNat = if f.inf < m then 2^n + nan.toNat else
        if u then (if m = 0 then 2^n else 2^n - 1 - m) else 2^n + m := by
    rw [canon_eq nan hm hz, twiddle_toNat]
    rw [hs] at hm
    by_cases large : f.inf < m
    · simp only [large, ↓reduceIte]; rw [ite_eq_right (by omega)]
    · by_cases h0 : m = 0
      · have zero : (0 : BitVec (n+1)).toNat = 0 := BitVec.toNat_zero
        rw [ite_eq_right large, ite_eq_right large, ite_eq_left h0, zero, ite_eq_right (by omega)]
        cases u <;> simp [h0]
      · simp only [large, h0, ↓reduceIte, hz, Format.pack, hs]
        cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> omega
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, ← total_lt, Nat.not_lt, floatLe,
    decide_eq_true_eq, hx, hy, word s a ha, word t b hb, key x s a ha hx, key y t b hb hy]
  rw [hs] at ha hb
  unfold Ordered.signed Ordered.zero
  by_cases la : f.inf < a <;> by_cases lb : f.inf < b <;>
    simp only [la, lb, ↓reduceIte, true_or, or_false, ne_eq, not_true_eq_false, false_and, iff_true, Nat.le_refl] <;>
    cases s <;> cases t <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> (repeat' split) <;> omega

/-! One key of a sort. -/

/-- How XLA compares two words, and with it the word that CUB sorts. -/
inductive Kind (n : Nat) where
  | unsigned
  | signed
  /-- floats, `order=TOTAL` on the values themselves -/
  | total
  /-- floats as JAX compares them, `order=TOTAL` on `canon` -/
  | numpy (f : Format) (nan : BitVec (n+1)) (h : Canonical f nan)

/-- The integers that the comparison reads. -/
def Kind.value : Kind n → BitVec (n+1) → BitVec (n+1)
  | unsigned, x | signed, x => x
  | total, x => ordered x
  | numpy f nan _, x => ordered (canon f nan x)

/-- `compare(x, y), direction=LT`. -/
def Kind.less : Kind n → BitVec (n+1) → BitVec (n+1) → Bool
  | unsigned, x, y => x.ult y
  | k, x, y => (k.value x).slt (k.value y)

/-- The word that is sorted: CUB's rule for the type that XLA passes, which is a signed integer
for `total` and an unsigned one for `numpy`. -/
def Kind.word : Kind n → BitVec (n+1) → BitVec (n+1)
  | unsigned, x => x
  | signed, x => intKey x
  | total, x => intKey (ordered x)
  | numpy f nan _, x => numpyKey f nan x

theorem Kind.word_lt (k : Kind n) (x y : BitVec (n+1)) :
    (k.word x).toNat < (k.word y).toNat ↔ k.less x y := by
  cases k with
  | unsigned => rw [word, word, less, BitVec.ult_eq_decide, decide_eq_true_eq]
  | signed => rw [word, word, less, value, value, slt_iff]; simp
  | total => rw [word, word, less, value, value, slt_iff]; simp
  | numpy f nan h =>
    rw [word, word, less, value, value, numpyKey_eq h, numpyKey_eq h, total_lt]; simp

theorem Kind.word_eq (k : Kind n) (x y : BitVec (n+1)) :
    (k.word x).toNat = (k.word y).toNat ↔ k.value x = k.value y := by
  have inj (u v : BitVec (n+1)) : intKey u = intKey v ↔ u = v :=
    ⟨fun h => by rw [← intKey_intKey u, h, intKey_intKey], fun h => by rw [h]⟩
  rw [← BitVec.toNat_eq]
  cases k with
  | unsigned => rfl
  | signed => exact inj ..
  | total => exact inj ..
  | numpy f nan h =>
    rw [word, word, value, value, numpyKey_eq h, numpyKey_eq h, ← intKey_ordered, ← intKey_ordered]
    exact inj ..

/-- A key of the sort: `down` for `direction=GT`, `bits i` for the element at position `i`. -/
structure Key (α : Type _) where
  n : Nat
  kind : Kind n
  down : Bool
  bits : α → BitVec (n+1)

variable {α : Type _}

def Key.less (k : Key α) (a b : α) : Bool :=
  if k.down then k.kind.less (k.bits b) (k.bits a) else k.kind.less (k.bits a) (k.bits b)

/-- `compare(x, y), direction=EQ` on the same two operands. -/
def Key.equal (k : Key α) (a b : α) : Bool :=
  decide (k.kind.value (k.bits a) = k.kind.value (k.bits b))

def Key.word (k : Key α) (a : α) : Nat := (k.kind.word (k.bits a)).toNat

/-- CUB with `descending` orders the words from the largest to the smallest. -/
def Key.radixLe (k : Key α) (a b : α) : Bool :=
  if k.down then byWord k.word b a else byWord k.word a b

/-- The order by the words is the order of the comparator, `!less b a`. -/
theorem Key.radixLe_eq (k : Key α) (a b : α) : k.radixLe a b = !k.less b a := by
  have le (x y : BitVec (k.n+1)) :
      decide ((k.kind.word x).toNat ≤ (k.kind.word y).toNat) = !k.kind.less y x := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, ← Kind.word_lt,
      Nat.not_lt]
  cases h : k.down
  · simp only [radixLe, less, byWord, word, h, Bool.false_eq_true, ↓reduceIte]; exact le ..
  · simp only [radixLe, less, byWord, word, h, ↓reduceIte]; exact le ..

theorem Key.preorder (k : Key α) : Preorder k.radixLe := by
  have up : Preorder (byWord k.word) := preorder_key _
  cases h : k.down
  · have : k.radixLe = byWord k.word := by funext a b; simp [radixLe, h]
    rw [this]; exact up
  · have : k.radixLe = fun a b => byWord k.word b a := by funext a b; simp [radixLe, h]
    rw [this]; exact ⟨fun a b c x y => up.trans c b a y x, fun a b => up.total b a⟩

/-- Whatever sorts stably by the words sorts stably by the comparator, and the other way round. -/
theorem Key.stable (k : Key α) (l s : List α) :
    StableSort k.radixLe l s ↔ StableSort (fun a b => !k.less b a) l s := by
  rw [show k.radixLe = fun a b => !k.less b a from funext fun a => funext fun b => k.radixLe_eq a b]

/-! Several keys. -/

/-- `or(lt(a0, b0), and(eq(a0, b0), rest))`, the last key without `eq`. -/
def comparator : List (Key α) → α → α → Bool
  | [], _, _ => false
  | [k], a, b => k.less a b
  | k :: ks, a, b => k.less a b || (k.equal a b && comparator ks a b)

theorem comparator_eq (ks : List (Key α)) (a b : α) :
    (!comparator ks b a) = lexAll (ks.map Key.radixLe) a b := by
  have step (k : Key α) (rest : Bool) :
      (!(k.less b a || (k.equal b a && !rest))) = (k.radixLe a b && (!k.radixLe b a || rest)) := by
    have ties : k.equal b a = (!k.less b a && !k.less a b) := by
      have lt (x y : BitVec (k.n+1)) : k.kind.less x y = decide ((k.kind.word x).toNat < (k.kind.word y).toNat) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, Kind.word_lt]
      cases h : k.down <;>
        simp only [Key.equal, ← Kind.word_eq, Key.less, h, lt, Bool.false_eq_true, ↓reduceIte] <;>
        rw [Bool.eq_iff_iff] <;>
        simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] <;> omega
    rw [Key.radixLe_eq, Key.radixLe_eq, ties]
    cases k.less b a <;> cases k.less a b <;> cases rest <;> rfl
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [map_cons, lexAll, SortChain.lex, ← ih, ← step]
    cases ks with
    | nil => simp [comparator]
    | cons _ _ => simp [comparator]

/-- One radix sort for each key, the last key first, is XLA's stable sort by its comparator,
for any number of keys with their own types and directions. -/
theorem radix_chain (ks : List (Key α)) {l : List α} (nd : l.Nodup) :
    ks.foldr (fun k s => s.mergeSort k.radixLe) l = l.mergeSort fun a b => !comparator ks b a := by
  have chain := chain_eq_lexsort (ks.map Key.radixLe)
    (by simp only [mem_map]; rintro _ ⟨k, _, rfl⟩; exact k.preorder) nd
  rw [foldr_map] at chain
  rw [chain, show lexAll (ks.map Key.radixLe) = fun a b => !comparator ks b a from
    funext fun a => funext fun b => (comparator_eq ks a b).symm]

/-! Digits. A radix sort makes one pass for each digit, the lowest first. -/

/-- The digits of `d` bits, the highest first. -/
def digits (d : Nat) (w : α → Nat) : Nat → List (α → Nat)
  | 0 => []
  | m+1 => (fun a => w a / 2^(d*m) % 2^d) :: digits d w m

theorem pack_digits (d : Nat) (w : α → Nat) (m : Nat) (a : α) :
    (digits d w m).length = m ∧ pack d (digits d w m) a = w a % 2^(d*m) := by
  induction m with
  | zero => simp [digits, pack, Nat.mod_one]
  | succ m ih =>
    refine ⟨by simp [digits, ih.1], ?_⟩
    rw [digits, pack, ih.1, ih.2, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]
    rw [Nat.mul_comm (2^(d*m)), Nat.add_comm]

/-- Stable passes by the digits make the stable sort by the word. -/
theorem digit_passes (d m : Nat) (w : α → Nat) (h : ∀ a, w a < 2^(d*m)) {l : List α} (nd : l.Nodup) :
    (digits d w m).foldr (fun k s => s.mergeSort (byWord k)) l = l.mergeSort (byWord w) := by
  have small : ∀ k ∈ digits d w m, ∀ a, k a < 2^d := by
    clear h
    induction m with
    | zero => simp [digits]
    | succ m ih =>
      intro k hk a
      rcases mem_cons.1 hk with rfl | hk
      · exact Nat.mod_lt _ (Nat.two_pow_pos d)
      · exact ih k hk a
  have chain := chain_eq_lexsort ((digits d w m).map byWord)
    (by simp only [mem_map]; rintro _ ⟨k, _, rfl⟩; exact preorder_key k) nd
  rw [foldr_map, ← pack_order small] at chain
  rw [chain]
  congr 1
  funext a b
  rw [byWord, byWord, (pack_digits d w m a).2, (pack_digits d w m b).2, Nat.mod_eq_of_lt (h a),
    Nat.mod_eq_of_lt (h b)]

/-! The types of XLA, and wrong keys. -/

theorem canonical16 : Canonical (n := 15) Format.binary16 0x7E00 := ⟨rfl, by decide, by decide⟩
theorem canonicalB16 : Canonical (n := 15) Format.bfloat16 0x7FC0 := ⟨rfl, by decide, by decide⟩
theorem canonical32 : Canonical (n := 31) Format.binary32 0x7FC00000 := ⟨rfl, by decide, by decide⟩
theorem canonical64 : Canonical (n := 63) Format.binary64 0x7FF8000000000000 := ⟨rfl, by decide, by decide⟩

def u16 : Kind 15 := .unsigned
def u32 : Kind 31 := .unsigned
def i32 : Kind 31 := .signed
def i64 : Kind 63 := .signed
def f16 : Kind 15 := .numpy _ _ canonical16
def bf16 : Kind 15 := .numpy _ _ canonicalB16
def f32 : Kind 31 := .numpy _ _ canonical32
def f64 : Kind 63 := .numpy _ _ canonical64

/-- `lexsort` with keys of four types, one of them descending. -/
example (rows : Nat) (a : Nat → BitVec 32) (b : Nat → BitVec 32) (c : Nat → BitVec 16) (d : Nat → BitVec 64) :
    let ks : List (Key Nat) := [⟨31, f32, true, a⟩, ⟨31, i32, false, b⟩, ⟨15, u16, false, c⟩, ⟨63, .total, false, d⟩]
    ks.foldr (fun k s => s.mergeSort k.radixLe) (range rows)
      = (range rows).mergeSort fun i j => !comparator ks j i :=
  radix_chain _ nodup_range

/-- Only the sign turned, as for integers: -1 comes before -2. -/
theorem no_flip_differs :
    (intKey (0xBF800000 : BitVec 32)).toNat < (intKey (0xC0000000 : BitVec 32)).toNat ∧
      (ordered (0xC0000000 : BitVec 32)).slt (ordered 0xBF800000) := by decide

/-- A float key in CUB itself: [+0, -0] stays, and totalOrder wants [-0, +0]. -/
theorem cub_zeros_differ :
    let x : Nat → BitVec 32 := fun i => [0, 0x80000000].getD i 0
    (range 2).mergeSort (byWord fun i => (cubFloatKey (x i)).toNat) = [0, 1] ∧
      (range 2).mergeSort (fun i j => !(ordered (x j)).slt (ordered (x i))) = [1, 0] := by
  intro x
  have two (le : Nat → Nat → Bool) : (range 2).mergeSort le = if le 0 1 then [0, 1] else [1, 0] := by
    simp [range_succ]
  rw [two, two]
  decide

/-- XLA packs the float above the position, `key << v | value` in a word of `w` bits, sorts by
the numpy word beside it, and takes both apart again. -/
theorem unpack_pack {k v w : Nat} (h : k + v ≤ w) (key : BitVec k) (value : BitVec v) :
    let packed := key.setWidth w <<< v ||| value.setWidth w
    (packed >>> v).setWidth k = key ∧ packed.setWidth v = value := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  · simp [hi, show v + i < w by omega, show i < w by omega]
  · simp [hi, show i < w by omega]

/-- The word for the order of NumPy forgets the sign of a zero, so XLA carries the float beside it. -/
theorem numpyKey_forgets :
    numpyKey Format.binary32 0x7FC00000 0 = numpyKey Format.binary32 0x7FC00000 (0x80000000 : BitVec 32) := by
  decide

end AsIf.Optimizations.RadixKey
