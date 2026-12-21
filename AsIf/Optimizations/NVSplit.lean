import AsIf.Optimizations.NVBlock

/-!
Two 32-bit accumulators for exact NVFP4 block dots. As in `NVBlock`, the
result counts units of 2⁻²⁰ before tensor-wide scaling, with one zero.
Blocks have 16 paired E2M1 lanes and two finite unsigned E4M3FN scales.

Split each signed block value by Euclidean division. Its low digit uses
a wrapping unsigned left shift and a mask. The high digit uses a small
signed multiply and an arithmetic right shift, including for negatives.
No signed left shift or 64-bit per-block operation is required.
-/

namespace AsIf.NVSplit

open NVBlock

/-- Both high words are signed. The low accumulator is signed for a
23-bit digit and unsigned for a 24-bit digit. -/
inductive Layout where
  | signed23
  | unsigned24

def Layout.width : Layout → Nat
  | .signed23 => 23
  | .unsigned24 => 24

def Layout.base (q : Layout) : Int := 2^q.width

def Layout.limit : Layout → Nat
  | .signed23 => 148
  | .unsigned24 => 256

/-- First and second significand multiplications after the raw 16-lane dot. -/
def first32 (b : Block) :=
  wordDot 32 b.raw * BitVec.ofInt 32 (mant b.weight : Int)

def coeff32 (b : Block) :=
  first32 b * BitVec.ofInt 32 (mant b.activation : Int)

/-- Every raw lane product and sum of disjoint lane products fits. -/
theorem raw_exact {b : Block} {ps : List Pair} (part : Part ps b.raw) :
    (wordDot 32 ps).toInt = dot ps := by
  apply part.word32
  rw [guard_iff]
  have bounds : ∀ p ∈ b.raw, p.1.natAbs ≤ 12 ∧ p.2.natAbs ≤ 12 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    have := FP8MXFP4.mxfp4_int2_bound q.1.val
    have := FP8MXFP4.mxfp4_int2_bound q.2.val
    dsimp
    omega
  apply Nat.lt_of_le_of_lt (budget_bound bounds)
  simp [Block.raw, b.width]

theorem first_exact (b : Block) :
    (first32 b).toInt = dot b.raw * (mant b.weight : Int) := by
  rw [first32, wordDot_mod, ← BitVec.ofInt_mul]
  have cap : (dot b.raw * (mant b.weight : Int)).natAbs ≤ 2304 * 15 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul b.raw_bound (mant_bound _)
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem coeff_exact (b : Block) : (coeff32 b).toInt = b.coeff := by
  have cap := b.coeff_bound
  rw [coeff32, first32, wordDot_mod, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul]
  change (BitVec.ofInt 32 b.coeff).toInt = b.coeff
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

/-- The low path uses a 32-bit unsigned shift, even for a negative coefficient. -/
def low32 (l : Nat) (c : BitVec 32) (s : Nat) : BitVec 32 :=
  (c <<< s) &&& BitVec.ofNat 32 (2^l - 1)

/-- Multipliers are 32 for width 23 and 16 for width 24. -/
def scaled32 (l : Nat) (c : BitVec 32) : BitVec 32 :=
  c * BitVec.ofInt 32 (2^(28-l))

def high32 (l : Nat) (c : BitVec 32) (s : Nat) : BitVec 32 :=
  (scaled32 l c).sshiftRight (28-s)

private theorem shift_mod (c : BitVec 32) (s : Nat) :
    c <<< s = BitVec.ofInt 32 (c.toInt <<< s) := by
  have two : BitVec.twoPow 32 s = BitVec.ofNat 32 (2^s) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]
  rw [BitVec.shiftLeft_eq_mul_twoPow, two, Int.shiftLeft_eq', BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_natCast]

/-- Masking preserves the Euclidean remainder of the unbounded signed term. -/
theorem low32_exact {l : Nat} (hl : l ≤ 32) (c : BitVec 32) (s : Nat) :
    ((low32 l c s).toNat : Int) = (c.toInt <<< s) % 2^l := by
  have cap : 2^l - 1 < (2^32 : Nat) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    omega
  rw [low32, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cap,
    Nat.and_two_pow_sub_one_eq_mod, shift_mod, BitVec.toNat_ofInt, Int.natCast_emod,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
    Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow _ hl)),
    Int.natCast_pow]
  rfl

theorem scaled32_exact (q : Layout) (b : Block) :
    (scaled32 q.width (coeff32 b)).toInt = b.coeff * 2^(28-q.width) := by
  have eq : coeff32 b = BitVec.ofInt 32 b.coeff := by
    rw [← coeff_exact, BitVec.ofInt_toInt]
  rw [scaled32, eq, ← BitVec.ofInt_mul]
  have cap := b.coeff_bound
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> cases q <;> simp only [Layout.width] <;> omega

/-- The common denominator after rescaling both fractions is 2²⁸.
The arithmetic right shift implements floor division for both signs. -/
theorem high32_exact {l s : Nat} (hl : l ≤ 28) (hs : s ≤ 28) (c : BitVec 32)
    (fits : (scaled32 l c).toInt = c.toInt * 2^(28-l)) :
    (high32 l c s).toInt = (c.toInt <<< s) / 2^l := by
  rw [high32, BitVec.toInt_sshiftRight, fits, Int.shiftRight_eq_div_pow,
    Int.natCast_pow, Int.shiftLeft_eq]
  change c.toInt * 2^(28-l) / 2^(28-s) = c.toInt * 2^s / 2^l
  rw [← Int.mul_ediv_mul_of_pos_left _ _ (Int.pow_pos (m := s) (by decide : (0 : Int) < 2)),
    ← Int.mul_ediv_mul_of_pos_left (c.toInt * 2^s) _
      (Int.pow_pos (m := 28-l) (by decide : (0 : Int) < 2)),
    ← Int.pow_add, ← Int.pow_add, Nat.sub_add_cancel hs, Nat.add_sub_of_le hl,
    Int.mul_right_comm]

structure Acc where
  hi : BitVec 32
  lo : BitVec 32

def split (q : Layout) (b : Block) : Acc :=
  let s := shift b.weight + shift b.activation
  let c := coeff32 b
  ⟨high32 q.width c s, low32 q.width c s⟩

/-- The left and right shift counts both lie in [0, 28]. -/
theorem shift_counts (b : Block) :
    let s := shift b.weight + shift b.activation
    s < 32 ∧ 28 - s < 32 ∧ s + (28 - s) = 28 := by
  have := b.shift_bound
  dsimp
  omega

theorem split_exact (q : Layout) (b : Block) :
    (split q b).hi.toInt = b.eval / q.base ∧
    ((split q b).lo.toNat : Int) = b.eval % q.base := by
  have width : q.width ≤ 28 := by cases q <;> decide
  have fits := scaled32_exact q b
  rw [← coeff_exact] at fits
  simp only [split, high32_exact width b.shift_bound _ fits, low32_exact (by omega : q.width ≤ 32),
    coeff_exact, Block.eval, Layout.base, and_self]

def Acc.add (a b : Acc) : Acc := ⟨a.hi + b.hi, a.lo + b.lo⟩

def highSum (q : Layout) (bs : List Block) : Int := (bs.map (·.eval / q.base)).sum

def lowSum (q : Layout) (bs : List Block) : Int := (bs.map (·.eval % q.base)).sum

theorem recompose (q : Layout) (bs : List Block) :
    lowSum q bs + q.base * highSum q bs = dot (decode bs) := by
  rw [← row_exact]
  induction bs with
  | nil => simp [lowSum, highSum]
  | cons b bs ih =>
    change b.eval % q.base + lowSum q bs + q.base * (b.eval / q.base + highSum q bs) =
      b.eval + (bs.map Block.eval).sum
    rw [Int.mul_add]
    have := Int.emod_add_mul_ediv b.eval q.base
    omega

theorem eval_bound (b : Block) : b.eval.natAbs ≤ 121221156962304 := by
  have cap := Nat.le_trans (dot_bound _) (row_budget [b])
  rw [← row_exact] at cap
  simpa using cap

theorem sum_bounds (q : Layout) (bs : List Block) :
    (highSum q bs).natAbs ≤ bs.length * (121221156962304 / 2^q.width) ∧
    0 ≤ lowSum q bs ∧ lowSum q bs ≤ (bs.length : Int) * (q.base - 1) := by
  induction bs with
  | nil => simp [highSum, lowSum]
  | cons b bs ih =>
    have cap := eval_bound b
    have hi : (b.eval / q.base).natAbs ≤ 121221156962304 / 2^q.width := by
      cases q <;> simp only [Layout.base, Layout.width] <;> omega
    have pos : 0 < q.base := Int.pow_pos (by decide)
    have lo := Int.emod_nonneg b.eval (Int.ne_of_gt pos)
    have lt := Int.emod_lt_of_pos b.eval pos
    change (b.eval / q.base + highSum q bs).natAbs ≤
        (bs.length + 1) * (121221156962304 / 2^q.width) ∧
      0 ≤ b.eval % q.base + lowSum q bs ∧
      b.eval % q.base + lowSum q bs ≤ ((bs.length + 1 : Nat) : Int) * (q.base - 1)
    rw [Nat.succ_mul, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    have := Int.natAbs_add_le (b.eval / q.base) (highSum q bs)
    omega

/-! ## Readback and recombination -/

def Layout.readLow : Layout → BitVec 32 → Int
  | .signed23, x => x.toInt
  | .unsigned24, x => x.toNat

def Layout.widenLow : Layout → BitVec 32 → BitVec 64
  | .signed23, x => x.signExtend 64
  | .unsigned24, x => x.zeroExtend 64

def Acc.Exact (a : Acc) (q : Layout) (bs : List Block) : Prop :=
  a.hi.toInt = highSum q bs ∧ q.readLow a.lo = lowSum q bs

/-- Specification of either word even outside the no-overflow range. -/
def encode (q : Layout) (bs : List Block) : Acc :=
  ⟨BitVec.ofInt 32 (highSum q bs), BitVec.ofInt 32 (lowSum q bs)⟩

theorem encode_exact {q : Layout} {bs : List Block} (len : bs.length ≤ q.limit) :
    (encode q bs).Exact q bs := by
  obtain ⟨hi, lo, cap⟩ := sum_bounds q bs
  unfold Acc.Exact encode
  dsimp only
  constructor
  · apply BitVec.toInt_ofInt_eq_self (by decide) <;>
      cases q <;> simp only [Layout.width, Layout.limit] at hi len <;> omega
  · cases q <;> simp only [Layout.base, Layout.width, Layout.limit] at cap len
    · apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
    · rw [Layout.readLow, BitVec.toNat_ofInt, Int.emod_eq_of_lt lo (by omega),
        Int.toNat_of_nonneg lo]

/-- The widened high word is multiplied by a positive power of two. -/
def Acc.weighted (a : Acc) (q : Layout) : BitVec 64 :=
  BitVec.ofInt 64 q.base * a.hi.signExtend 64

def Acc.finish (a : Acc) (q : Layout) : BitVec 64 :=
  q.widenLow a.lo + a.weighted q

theorem Acc.weighted_exact (a : Acc) (q : Layout) :
    (a.weighted q).toInt = q.base * a.hi.toInt := by
  have le := BitVec.le_toInt a.hi
  have lt := BitVec.toInt_lt (x := a.hi)
  rw [Acc.weighted, ← BitVec.ofInt_toInt (x := a.hi.signExtend 64),
    BitVec.toInt_signExtend_of_le (by decide), ← BitVec.ofInt_mul]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;>
    cases q <;> simp only [Layout.base, Layout.width] <;> omega

theorem Layout.widen_exact (q : Layout) (x : BitVec 32) :
    (q.widenLow x).toInt = q.readLow x := by
  cases q
  · exact BitVec.toInt_signExtend_of_le (by decide)
  · rw [widenLow, readLow, BitVec.zeroExtend_eq_setWidth, BitVec.toInt_eq_toNat_of_lt,
      BitVec.toNat_setWidth_of_le (by decide)]
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    have := x.isLt
    omega

/-- Both 64-bit operations are exact even for arbitrary input words. -/
theorem Acc.finish_exact (a : Acc) (q : Layout) :
    (a.finish q).toInt = q.readLow a.lo + q.base * a.hi.toInt := by
  have le := BitVec.le_toInt a.hi
  have lt := BitVec.toInt_lt (x := a.hi)
  have le' := BitVec.le_toInt a.lo
  have lt' := BitVec.toInt_lt (x := a.lo)
  have cap := a.lo.isLt
  rw [Acc.finish, ← BitVec.ofInt_toInt (x := q.widenLow a.lo),
    ← BitVec.ofInt_toInt (x := a.weighted q), Layout.widen_exact, Acc.weighted_exact,
    ← BitVec.ofInt_add]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;>
    cases q <;> simp only [Layout.readLow, Layout.base, Layout.width] <;> omega

theorem Acc.Exact.finish {a : Acc} {q : Layout} {bs : List Block} (h : a.Exact q bs) :
    (a.finish q).toInt = dot (decode bs) := by
  rw [Acc.finish_exact, h.1, h.2, recompose]

/-! ## Independent reduction orders -/

/-- A leaf splits a whole paired block. Empty tiles and arbitrary binary
groupings are allowed. -/
inductive Tree where
  | empty
  | leaf (b : Block)
  | add (left right : Tree)

def Tree.blocks : Tree → List Block
  | .empty => []
  | .leaf b => [b]
  | .add l r => l.blocks ++ r.blocks

def Tree.run (q : Layout) : Tree → Acc
  | .empty => ⟨0, 0⟩
  | .leaf b => split q b
  | .add l r => (l.run q).add (r.run q)

/-- Both digit sums are exact at every leaf and internal operation. -/
def Tree.Safe (q : Layout) : Tree → Prop
  | .empty => True
  | .leaf b => (split q b).Exact q [b]
  | .add l r => l.Safe q ∧ r.Safe q ∧
      ((l.run q).hi + (r.run q).hi).toInt = (l.run q).hi.toInt + (r.run q).hi.toInt ∧
      q.readLow ((l.run q).lo + (r.run q).lo) =
        q.readLow (l.run q).lo + q.readLow (r.run q).lo

theorem Tree.run_mod (q : Layout) (t : Tree) : t.run q = encode q t.blocks := by
  induction t with
  | empty => rfl
  | leaf b =>
    obtain ⟨hi, lo⟩ := split_exact q b
    simp only [run, blocks, encode, highSum, lowSum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.add_zero, ← hi, ← lo, BitVec.ofInt_toInt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | add l r il ir =>
    simp only [run, blocks, il, ir, Acc.add, encode, highSum, lowSum, List.map_append,
      List.sum_append_int, BitVec.ofInt_add]

theorem Tree.exact {q : Layout} {t : Tree} (len : t.blocks.length ≤ q.limit) :
    (t.run q).Exact q t.blocks := by
  rw [run_mod]
  exact encode_exact len

theorem Tree.safe {q : Layout} {t : Tree} (len : t.blocks.length ≤ q.limit) :
    t.Safe q := by
  induction t with
  | empty => trivial
  | leaf b => exact Tree.exact len
  | add l r il ir =>
    have root := Tree.exact len
    rw [blocks, List.length_append] at len
    have hl : l.blocks.length ≤ q.limit := by omega
    have hr : r.blocks.length ≤ q.limit := by omega
    have left := Tree.exact hl
    have right := Tree.exact hr
    refine ⟨il hl, ir hr, ?_⟩
    rw [left.1, right.1, left.2, right.2]
    simpa only [Acc.Exact, run, Acc.add, blocks, highSum, lowSum, List.map_append,
      List.sum_append_int] using root

private theorem perm_sum {xs ys : List Block} (order : xs.Perm ys) (f : Block → Int) :
    (xs.map f).sum = (ys.map f).sum :=
  (order.map f).foldr_eq' (f := Int.add) (fun _ _ _ _ _ => Int.add_left_comm ..) 0

theorem Tree.correct {q : Layout} {t : Tree} {bs : List Block}
    (order : t.blocks.Perm bs) (len : bs.length ≤ q.limit) :
    t.Safe q ∧ (t.run q).Exact q bs ∧ ((t.run q).finish q).toInt = dot (decode bs) := by
  have cap : t.blocks.length ≤ q.limit := by rw [order.length_eq]; exact len
  have h := Tree.exact cap
  have exactRow : (t.run q).Exact q bs :=
    ⟨h.1.trans (perm_sum order _), h.2.trans (perm_sum order _)⟩
  exact ⟨Tree.safe cap, exactRow, exactRow.finish⟩

/-- The high and low sums can even use different orders and groupings.
Each tree must consume the same multiset of whole blocks. -/
theorem independent {q : Layout} {h l : Tree} {bs : List Block}
    (ho : h.blocks.Perm bs) (lo : l.blocks.Perm bs) (len : bs.length ≤ q.limit) :
    h.Safe q ∧ l.Safe q ∧
      ((Acc.mk (h.run q).hi (l.run q).lo).finish q).toInt = dot (decode bs) := by
  obtain ⟨hs, hw, _⟩ := Tree.correct ho len
  obtain ⟨ls, lw, _⟩ := Tree.correct lo len
  exact ⟨hs, ls, Acc.Exact.finish ⟨hw.1, lw.2⟩⟩

/-! ## Sharp universal lengths -/

def chain : List Block → Tree
  | [] => .empty
  | b :: bs => .add (.leaf b) (chain bs)

theorem chain_blocks (bs : List Block) : (chain bs).blocks = bs := by
  induction bs <;> simp [chain, Tree.blocks, *]

/-- At 149 maximal blocks the signed high sum exceeds 2³¹−1. -/
theorem overflow149 :
    let bs := List.replicate 149 maxBlock
    let a := (chain bs).run .signed23
    highSum .signed23 bs = 2153152512 ∧ a.hi.toInt = -2141814784 ∧
    dot (decode bs) = 18061952387383296 ∧
    (a.finish .signed23).toInt = -17966844631580672 := by
  simp only [Tree.run_mod, chain_blocks, encode, highSum, lowSum, ← row_exact,
    List.map_replicate, List.sum_replicate_int]
  decide

/-- One negative product at the least scale, all other lanes zero. -/
def minusOne : Block :=
  ⟨1, 1, (9, 1) :: List.replicate 15 (0, 0), by simp⟩

/-- At 257 copies of −1 the unsigned low sum exceeds 2³²−1. -/
theorem overflow257 :
    let bs := List.replicate 257 minusOne
    let a := (chain bs).run .unsigned24
    lowSum .unsigned24 bs = 4311744255 ∧ a.lo.toNat = 16776959 ∧
    dot (decode bs) = -257 ∧ (a.finish .unsigned24).toInt = -4294967553 := by
  simp only [Tree.run_mod, chain_blocks, encode, highSum, lowSum, ← row_exact,
    List.map_replicate, List.sum_replicate_int]
  decide

/-- Sharpness holds even if we require only the final observable, without
asking for exact intermediates. The two limits apply to these layouts. -/
theorem threshold (q : Layout) (n : Nat) :
    (∀ (bs : List Block) (t : Tree), t.blocks.Perm bs → bs.length ≤ n →
      ((t.run q).finish q).toInt = dot (decode bs)) ↔ n ≤ q.limit := by
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro gt
    have chain_eq (bs : List Block) (le : bs.length ≤ n) :
        (((chain bs).run q).finish q).toInt = dot (decode bs) :=
      all bs (chain bs) (by rw [chain_blocks]) le
    cases q <;> simp only [Layout.limit] at gt
    · have eq := chain_eq (List.replicate 149 maxBlock) (by rw [List.length_replicate]; omega)
      rw [overflow149.2.2.2, overflow149.2.2.1] at eq
      contradiction
    · have eq := chain_eq (List.replicate 257 minusOne) (by rw [List.length_replicate]; omega)
      rw [overflow257.2.2.2, overflow257.2.2.1] at eq
      contradiction
  · intro cap _ _ order len
    exact (Tree.correct order (Nat.le_trans len cap)).2.2

end AsIf.NVSplit
