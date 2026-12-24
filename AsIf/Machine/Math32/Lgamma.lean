import AsIf.Machine.Math32.PairRange
import AsIf.Machine.Math32.Word

/-!
# The loop of `asif_lgamma_pos_df`

For `2.5 < y.hi < 10` the function multiplies `y - 1`, ..., `y - k` with `k = floor(y.hi - 1.5)`.
`At y k j m p` says that the product is `p` before the factor `y - j`, with `m` factors to go.
-/

namespace AsIf.Machine.Math32.Lgamma

open AsIf.MathCore

/-- The number of factors. -/
def count (h : W) : W := toInt (floorf (fsub h 0x3fc00000#32))

def factor (y : DF) (j : W) (p : DF) : DF := asif_df_mul p (asif_df_add_f y (fneg (ofInt j)))

def product (y : DF) (i : Nat) : DF :=
  loop (fun k p => factor y (1#32 + BitVec.ofNat 32 k) p) i ⟨0x3f800000#32, 0#32⟩

/-- What is behind the loop. -/
def last (y : DF) (k : W) (p : DF) : DF :=
  let t : DF := asif_df_add_f y (fneg (ofInt (k + 2#32)))
  asif_df_add (asif_df_mul t (asif_lgamma_2_div_t t)) (asif_lgamma_log_df_pos p)

theorem source {y : DF} (h1 : fle 0x41200000#32 y.hi = false) (h2 : flt y.hi 0x3f000000#32 = false)
    (h3 : fle y.hi 0x3fc00000#32 = false) (h4 : fle y.hi 0x40200000#32 = false) :
    asif_lgamma_pos_df y = last y (count y.hi) (product y (stepsTo 1#32 (count y.hi))) := by
  unfold asif_lgamma_pos_df
  rw [h1, h2, h3, h4]
  rfl

/-- `k` factors, if `k` is positive as a signed number. -/
theorem steps_all {k : W} (h : BitVec.slt k 1#32 = false) :
    stepsTo 1#32 k = k.toNat ∧ 1 ≤ k.toNat := by
  have h : (1#32 : W).toInt ≤ k.toInt := Int.not_lt.mp (of_decide_eq_false h)
  have one : (1#32 : W).toInt = 1 := rfl
  have low := k.isLt
  rw [one, BitVec.toInt_eq_toNat_cond] at h
  unfold stepsTo
  rw [one, BitVec.toInt_eq_toNat_cond]
  split at h <;> rename_i g
  · rw [ite_eq_left g]; omega
  · omega

/-! ### No logarithm of zero

The code computes the logarithms of `y`, of `y + 1` and of the product, and the definition of the
logarithm in Source.lean has no meaning at zero. So the contract asks for a positive `y.hi`, and for
a small `y.lo` below 10.
-/

section Zero

open Range (leb leb_iff)
open Range32

/-- `y.hi` is positive, and `|y.lo|` is at most `2^-16` for `y.hi < 10`. -/
def Fine (y : DF) : Prop := Span.Is y.hi [(1, 0x7f800000)] ∧
  Span.Is (cond (fle 0x41200000#32 y.hi) 0#32 y.lo) [(0, 0x37800000), (0x80000000, 0xb7800000)]

variable {y : DF} {Y : Range32.Pair}

/-- The pairs with `y.hi` in `S` and a small `y.lo`. -/
def near (S : Span) : Range32.Pair := ⟨hull S, hull [(0, 0x37800000), (0x80000000, 0xb7800000)]⟩

theorem Fine.near (f : Fine y) (h : fle 0x41200000#32 y.hi = false) {S : Span}
    (s : Span.Is y.hi S) : (near S).Has y :=
  have l := f.2
  ⟨hull_has s, hull_has (by rw [h] at l; exact l)⟩

theorem Fine.first (f : Fine y) : Span.Is y.hi [(1, 0xffffffff)] :=
  within_set f.1 (by decide +kernel)

theorem Fine.below (f : Fine y) (h1 : fle 0x41200000#32 y.hi = false) :
    Span.Is y.hi [(1, 0x411fffff)] :=
  f.1.no (c := .test .fge 0x41200000 []) rfl (by decide +kernel) h1

/-- The argument of the logarithm of `y + 1` for `y < 1/2`. -/
theorem Fine.half (f : Fine y) (h1 : fle 0x41200000#32 y.hi = false)
    (h2 : flt y.hi 0x3f000000#32 = true) :
    Span.Is (asif_df_add_f y 0x3f800000#32).hi [(1, 0xffffffff)] :=
  have s : Span.Is y.hi [(1, 0x3effffff)] :=
    (f.below h1).yes (c := .test .flt 0x3f000000 []) rfl (by decide +kernel) h2
  (addWord_has (f.near h1 s) (point_has 0x3f800000#32)).1.nonzero (by decide +kernel)

/-- The argument of the logarithm of `(y - 1) + 1` for `1/2 <= y <= 3/2`. -/
theorem Fine.middle (f : Fine y) (h1 : fle 0x41200000#32 y.hi = false)
    (h2 : flt y.hi 0x3f000000#32 = false) (h3 : fle y.hi 0x3fc00000#32 = true) :
    Span.Is (asif_df_add_f (asif_df_add_f y 0xbf800000#32) 0x3f800000#32).hi [(1, 0xffffffff)] :=
  have s : Span.Is y.hi [(0x3f000000, 0x411fffff)] :=
    (f.below h1).no (c := .test .flt 0x3f000000 []) rfl (by decide +kernel) h2
  have s : Span.Is y.hi [(0x3f000000, 0x3fc00000)] :=
    s.yes (c := .test .fle 0x3fc00000 []) rfl (by decide +kernel) h3
  (addWord_has (addWord_has (f.near h1 s) (point_has 0xbf800000#32))
    (point_has 0x3f800000#32)).1.nonzero (by decide +kernel)

theorem Fine.above (f : Fine y) (h1 : fle 0x41200000#32 y.hi = false)
    (h4 : fle y.hi 0x40200000#32 = false) : Span.Is y.hi [(0x40200001, 0x411fffff)] :=
  (f.below h1).no (c := .test .fle 0x40200000 []) rfl (by decide +kernel) h4

/-- The interval of `y.hi - 3/2`, rounded down. -/
def whole (S : Span) : Abs := wholeRange (· / 2^149) (subRange (hull S) (point 0x3fc00000#32))

theorem whole_has {h : W} {S : Span} (s : Span.Is h S) :
    (whole S).Has (floorf (fsub h 0x3fc00000#32)) :=
  wholeRange_has floorf_mono (subRange_has (hull_has s) (point_has _))

/-- The number of factors is in `[k, n]`. -/
def between (S : Span) (k n : Int) : Bool :=
  match (whole S).inner with
  | some (x, y) => leb (-2^31) k && leb n (2^31-1) && leb k ((num x).tdiv (2^149)) &&
      leb ((num y).tdiv (2^149)) n
  | none => false

theorem count_between {h : W} {S : Span} {k n : Int} (s : Span.Is h S)
    (e : between S k n = true) :
    (toIntX (floorf (fadd h 0xbfc00000#32)) = count h ∧
      toIntA (floorf (fadd h 0xbfc00000#32)) = count h) ∧
      k ≤ (count h).toInt ∧ (count h).toInt ≤ n := by
  rw [show fadd h 0xbfc00000#32 = fsub h 0x3fc00000#32 from
    congrArg (fadd h) (show (0xbfc00000#32 : W) = fneg 0x3fc00000#32 by decide +kernel)]
  unfold between at e
  split at e
  · rename_i x y i
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, leb_iff, leb_iff, leb_iff,
      leb_iff] at e
    obtain ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩ := e
    obtain ⟨⟨a, b⟩, l, u⟩ := toInt_range (whole_has s) i (leb_iff.mpr (Int.le_trans e0 e2))
      (leb_iff.mpr (Int.le_trans e3 e1))
    exact ⟨⟨toIntX_of a, toIntA_of b⟩, Int.le_trans e2 l, Int.le_trans u e3⟩
  · cases e

/-- The intervals of `product`. -/
def products (Y : Range32.Pair) : Nat → Range32.Pair
  | 0 => ⟨point 0x3f800000#32, point 0#32⟩
  | i+1 => mulPair (products Y i) (addWord Y (point (fneg (ofInt (1#32 + BitVec.ofNat 32 i)))))

theorem products_has (h : Y.Has y) : ∀ i, (products Y i).Has (product y i)
  | 0 => ⟨point_has 0x3f800000#32, point_has 0#32⟩
  | i+1 => mulPair_has (products_has h i) (addWord_has h (point_has _))

/-- What the last logarithm needs. -/
def Good (y : DF) (k : W) : Prop := (1 ≤ k.toInt ∧ k.toInt ≤ 8) ∧
  Span.Is (product y (stepsTo 1#32 k)).hi [(1, 0xffffffff)]

/-- For `y.hi` in `S` there are `k` factors, and the product is not zero. -/
theorem Fine.cell (f : Fine y) (h1 : fle 0x41200000#32 y.hi = false) (a b k : Nat)
    (s0 : a ≤ y.hi.toNat) (s1 : y.hi.toNat ≤ b) (k1 : 1 ≤ k) (k8 : k ≤ 8)
    (c : between [(a, b)] k k = true) (p : (products (Lgamma.near [(a, b)]) k).hi.nonzero = true) :
    Good y (count y.hi) := by
  have s : Span.Is y.hi [(a, b)] := is_one.mpr ⟨s0, s1⟩
  obtain ⟨-, l, u⟩ := count_between s c
  have t : (count y.hi).toInt = k := Int.le_antisymm u l
  have n : stepsTo 1#32 (count y.hi) = k := by
    unfold stepsTo
    rw [t]
    show ((k : Int) - 1 + 1).toNat = k
    omega
  unfold Good
  rw [n, t]
  exact ⟨by omega, (products_has (f.near h1 s) k).1.nonzero p⟩

theorem Fine.good (f : Fine y) (h1 : fle 0x41200000#32 y.hi = false)
    (h4 : fle y.hi 0x40200000#32 = false) : Good y (count y.hi) := by
  have s := is_one.mp (f.above h1 h4)
  rcases Nat.lt_or_ge y.hi.toNat 0x40600000 with g | g
  · exact f.cell h1 0x40200001 0x405fffff 1 (by omega) (by omega) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  rcases Nat.lt_or_ge y.hi.toNat 0x40900000 with g | g
  · exact f.cell h1 0x40600000 0x408fffff 2 (by omega) (by omega) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  rcases Nat.lt_or_ge y.hi.toNat 0x40b00000 with g | g
  · exact f.cell h1 0x40900000 0x40afffff 3 (by omega) (by omega) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  rcases Nat.lt_or_ge y.hi.toNat 0x40d00000 with g | g
  · exact f.cell h1 0x40b00000 0x40cfffff 4 (by omega) (by omega) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  rcases Nat.lt_or_ge y.hi.toNat 0x40f00000 with g | g
  · exact f.cell h1 0x40d00000 0x40efffff 5 (by omega) (by omega) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  rcases Nat.lt_or_ge y.hi.toNat 0x41080000 with g | g
  · exact f.cell h1 0x40f00000 0x4107ffff 6 (by omega) (by omega) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  rcases Nat.lt_or_ge y.hi.toNat 0x41180000 with g | g
  · exact f.cell h1 0x41080000 0x4117ffff 7 (by omega) (by omega) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact f.cell h1 0x41180000 0x411fffff 8 (by omega) (by omega) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

/-- The conversions of both machines give the number of factors. -/
theorem Fine.same (f : Fine y) (h1 : fle 0x41200000#32 y.hi = false)
    (h4 : fle y.hi 0x40200000#32 = false) :
    toIntX (floorf (fadd y.hi 0xbfc00000#32)) = count y.hi ∧
      toIntA (floorf (fadd y.hi 0xbfc00000#32)) = count y.hi :=
  (count_between (k := 1) (n := 8) (f.above h1 h4) (by decide +kernel)).1

/-- For the call `asif_lgamma_pos_df (x, 0)`. -/
theorem fine_word {x : W} (h : Span.Is x [(1, 0x7f800000)]) : Fine ⟨x, 0#32⟩ := by
  refine ⟨h, ?_⟩
  show Span.Is (cond (fle 0x41200000#32 x) 0#32 0#32) _
  rw [Bool.cond_self]
  unfold Span.Is
  decide +kernel

/-- For the call `asif_lgamma_pos_df (1 - x)` with a negative `x`, here `z = -x`. -/
theorem fine_sum {z : W} (h : z.toNat ≤ 0x4b000000) : Fine (asif_df_2sum 0x3f800000#32 z) := by
  have is {a b : Nat} (l : a ≤ z.toNat) (u : z.toNat ≤ b) : Span.Is z [(a, b)] :=
    is_one.mpr ⟨l, u⟩
  have t := twoSum_has (point_has 0x3f800000#32) (hull_has (is (Nat.zero_le _) h))
  refine ⟨within_set t.1.span (by decide +kernel), ?_⟩
  rcases Nat.lt_or_ge z.toNat 0x41180000 with g | g
  · have t := twoSum_has (point_has 0x3f800000#32) (hull_has (is (Nat.zero_le _) (Nat.le_of_lt g)))
    cases fle 0x41200000#32 (asif_df_2sum 0x3f800000#32 z).hi with
    | true => rw [Bool.cond_true]; unfold Span.Is; decide +kernel
    | false => exact within_set t.2.span (by decide +kernel)
  · have t := twoSum_has (point_has 0x3f800000#32) (hull_has (is g h))
    have s := within_set (T := [(0x41200000, 0x7f800000)]) t.1.span (by decide +kernel)
    have u : fle 0x41200000#32 (asif_df_2sum 0x3f800000#32 z).hi = true :=
      s.true (c := .test .fge 0x41200000 []) rfl (by decide +kernel)
    rw [u, Bool.cond_true]
    unfold Span.Is
    decide +kernel

end Zero

/-! ### The loop -/

def At (y : DF) (k j m : W) (p : DF) : Prop :=
  asif_lgamma_pos_df y = last y k (product y (stepsTo 1#32 k)) ∧ Good y k ∧
    ∃ i, j = 1#32 + BitVec.ofNat 32 i ∧ i + m.toNat = k.toNat ∧ 1 ≤ m.toNat ∧ p = product y i

theorem Good.some {y : DF} {k : W} (g : Good y k) : BitVec.slt k 1#32 = false :=
  decide_eq_false (Int.not_lt.mpr g.1.1)

theorem start {y : DF} (f : Fine y) (h1 : fle 0x41200000#32 y.hi = false)
    (h2 : flt y.hi 0x3f000000#32 = false) (h3 : fle y.hi 0x3fc00000#32 = false)
    (h4 : fle y.hi 0x40200000#32 = false) :
    At y (count y.hi) 1#32 (count y.hi) ⟨0x3f800000#32, 0#32⟩ :=
  have g := f.good h1 h4
  ⟨source h1 h2 h3 h4, g, 0, rfl, Nat.zero_add _, (steps_all g.some).2, rfl⟩

variable {y p : DF} {k j m : W}

theorem At.next (h : At y k j m p) (g : m ≠ 1#32) :
    At y k (j + 1#32) (m - 1#32) (factor y j p) := by
  obtain ⟨e, s, i, rfl, sum, pos, rfl⟩ := h
  have g : m.toNat ≠ 1 := fun e => g (BitVec.eq_of_toNat_eq e)
  have low := m.isLt
  have d : (m - 1#32).toNat = m.toNat - 1 := by
    rw [BitVec.toNat_sub]
    show (2^32 - 1 + m.toNat) % 2^32 = _
    omega
  refine ⟨e, s, i+1, ?_, by omega, by omega, rfl⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem At.done (h : At y k j 1#32 p) : asif_lgamma_pos_df y = last y k (factor y j p) ∧
    Span.Is (factor y j p).hi [(1, 0xffffffff)] := by
  obtain ⟨e, s, i, rfl, sum, pos, rfl⟩ := h
  have : stepsTo 1#32 k = i+1 := by
    rw [(steps_all s.some).1, ← sum]; rfl
  have g := s.2
  rw [this] at e g
  exact ⟨e, g⟩

theorem At.smaller (h : At y k j m p) : (m - 1#32).toNat < m.toNat := by
  obtain ⟨_, _, _, _, _, pos, _⟩ := h
  have low := m.isLt
  rw [BitVec.toNat_sub]
  show (2^32 - 1 + m.toNat) % 2^32 < _
  omega

/-- AArch64 converts the counter as a number without a sign. -/
theorem At.unsigned (h : At y k j m p) : ofUInt j = ofInt j := by
  obtain ⟨_, ⟨⟨k1, k8⟩, _⟩, i, rfl, sum, pos, _⟩ := h
  have low := k.isLt
  have kn : k.toNat ≤ 8 := by
    rw [BitVec.toInt_eq_toNat_cond] at k1 k8
    split at k8 <;> split at k1 <;> omega
  have jn : (1#32 + BitVec.ofNat 32 i).toNat = 1 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    show (1 + i % 2^32) % 2^32 = _
    omega
  unfold ofUInt ofInt
  rw [BitVec.toInt_eq_toNat_cond,
    ite_eq_left (show 2 * (1#32 + BitVec.ofNat 32 i).toNat < 2^32 by omega)]

/-- x86-64 has the counter `j - k` in place of the number of factors to go. -/
theorem stop (h : (j + (0#32 - k) == 0#32) = true) : k - j + 1#32 = 1#32 := by
  have := eq_of_beq h
  bv_omega

theorem go (h : (j + (0#32 - k) == 0#32) = false) : k - j + 1#32 ≠ 1#32 := fun e => by
  have := ne_of_beq_false h
  bv_omega

theorem one_less : k - (j + 1#32) + 1#32 = k - j + 1#32 - 1#32 := by bv_omega

end AsIf.Machine.Math32.Lgamma
