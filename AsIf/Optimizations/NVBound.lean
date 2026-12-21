import AsIf.Optimizations.NVBlock
import AsIf.Float.EFT

/-!
A sharp binary64 threshold for NVFP4. A signed integer z denotes z · 2⁻²⁰
before global scaling. For every subcollection of at most 75 blocks' lanes,
the exact partial sum has a finite binary64 magnitude code. The key case
is an odd partial sum. At least one participating block then has both
scale shifts zero and its total absolute contribution is small.
-/

namespace AsIf.NVBound

open NVBlock FP8MXFP4 Format Grid

set_option exponentiation.threshold 2048

/-- Finite binary64 representability of z · 2⁻²⁰. Each binary64 grid unit
is 2⁻¹⁰⁷⁴. The magnitude code k has a separate sign bit, negative iff z < 0. -/
def On64 (z : Int) : Prop :=
  ∃ k < binary64.inf, value binary64.n k = z.natAbs * 2^(binary64.q - 20)

private theorem even_scale {s : Scale} (h : 0 < shift s) :
    (2 : Int) ∣ e4m3Int512 s.val := by
  rw [scale_exact, Int.shiftLeft_eq, ← Nat.sub_add_cancel h, Int.pow_succ, ← Int.mul_assoc]
  exact Int.dvd_mul_left ..

private theorem even_products {ps : List Pair} (h : ∀ p ∈ ps, (2 : Int) ∣ p.1 * p.2) :
    (2 : Int) ∣ dot ps := by
  induction ps with
  | nil => exact Int.dvd_zero _
  | cons p ps ih =>
    exact Int.dvd_add (h p List.mem_cons_self)
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem odd_block {bs : List Block} {ps : List Pair} (part : Part ps (decode bs))
    (odd : ¬ 2 ∣ (dot ps).natAbs) :
    ∃ b ∈ bs, shift b.weight = 0 ∧ shift b.activation = 0 := by
  apply Classical.byContradiction
  intro none
  apply odd
  apply Int.ofNat_dvd_left.mp
  apply even_products
  intro p hp
  obtain ⟨rest, perm⟩ := part
  obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp (perm.subset (List.mem_append_left rest hp))
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
  dsimp only
  by_cases w : shift b.weight = 0
  · have x : 0 < shift b.activation :=
      Nat.pos_of_ne_zero (fun e => none ⟨b, hb, w, e⟩)
    exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right (even_scale x))
  · exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right
      (even_scale (Nat.pos_of_ne_zero w)))

private theorem small_elem (n : Nibble) {s : Scale} (e : shift s = 0) :
    (mxfp4Int2 n.val * e4m3Int512 s.val).natAbs ≤ 180 := by
  have nib := mxfp4_int2_bound n.val
  have scaleEq : e4m3Int512 s.val = (mant s : Int) := by
    simp [scale_exact, e]
  rw [scaleEq, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (show (mxfp4Int2 n.val).natAbs ≤ 12 by omega) (mant_bound s)

private theorem small_block {b : Block} (w : shift b.weight = 0)
    (x : shift b.activation = 0) : l1 (products b.decode) ≤ 518400 := by
  have elems : ∀ p ∈ b.decode, p.1.natAbs ≤ 180 ∧ p.2.natAbs ≤ 180 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨small_elem r.1 w, small_elem r.2 x⟩
  have h := Nat.le_trans (products_bound _) (budget_bound elems)
  simpa [Block.decode, scale, Block.raw, b.width] using h

private theorem l1_append (ps qs : List Pair) :
    l1 (products (ps ++ qs)) = l1 (products ps) + l1 (products qs) := by
  simp [l1, products]

/-- The largest 74 blocks plus one unshifted block are below 2⁵³, even
counting absolute values to cover arbitrary subsets and cancellations. -/
theorem odd_bound {bs : List Block} {ps : List Pair} (len : bs.length ≤ 75)
    (part : Part ps (decode bs)) (odd : ¬ 2 ∣ (dot ps).natAbs) :
    (dot ps).natAbs < 2^53 := by
  obtain ⟨b, hb, w, x⟩ := odd_block part odd
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hb
  have cap := part.l1_bound
  have app : decode (before ++ b :: after) = decode before ++ b.decode ++ decode after := by
    simp [decode]
  rw [app, l1_append, l1_append] at cap
  have head := Nat.le_trans (products_bound _) (row_budget before)
  have tail := Nat.le_trans (products_bound _) (row_budget after)
  have tiny := small_block w x
  simp only [List.length_append, List.length_cons] at len
  omega

/-- Every partial sum of any 75-block row or shorter is a finite binary64
number. The selected lanes may cross block boundaries in any order. -/
theorem partial75 {bs : List Block} {ps : List Pair} (len : bs.length ≤ 75)
    (part : Part ps (decode bs)) : On64 (dot ps) := by
  have cap := Nat.le_trans part.bound (row_budget bs)
  have hi : (dot ps).natAbs < 2^54 := by omega
  have room : (dot ps).natAbs * 2^(binary64.q - 20) ≤
      value binary64.n (binary64.inf - 1) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) (by decide)
  unfold On64
  by_cases even : 2 ∣ (dot ps).natAbs
  · obtain ⟨m, eq⟩ := even
    rw [eq, Nat.mul_comm 2 m, Nat.mul_assoc, ← Nat.pow_succ'] at room ⊢
    apply EFT.exists_code_of_mant binary64 _ room
    change m < 2^53
    omega
  · exact EFT.exists_code_of_mant binary64 (odd_bound len part even) room

/-! ## A 76-block counterexample -/

/-- Fifteen products of 12 · 12 plus 1 · 3. The shared scales are 416 and 448. -/
def bridge : Block :=
  ⟨125, 126, (1, 3) :: List.replicate 15 (7, 7), by simp⟩

/-- One product of the least positive elements, contributing one grid unit. -/
def tiny : Block :=
  ⟨1, 1, (1, 1) :: List.replicate 15 (0, 0), by simp⟩

/-- In a right fold, the 74 maximal blocks and the bridge are summed before
the final unit. All proper suffixes therefore fall under `partial75`. -/
def witness := tiny :: bridge :: List.replicate 74 maxBlock

theorem witness_length : witness.length = 76 := by simp [witness]

theorem witness_sum : dot (decode witness) = 9076039527432193 := by
  rw [← row_exact, witness, List.map_cons, List.sum_cons,
    List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate_int]
  decide

/-- Nearest-even magnitude codes. `via64` changes least-subnormal units
when narrowing the decoded binary64 result. -/
def rn64 (z : Int) := round binary64 1 (z.natAbs * 2^(binary64.q - 20))

def rn32 (z : Int) := round binary32 1 (z.natAbs * 2^(binary32.q - 20))

def via64 (z : Int) :=
  round binary32 (2^(binary64.q - binary32.q)) (value binary64.n (rn64 z))

private theorem at_code {f : Format} {d z i : Nat} (hd : 0 < d) (lo : 0 < i)
    (hi : i < f.inf)
    (left : Above (d * value f.n (i-1)) (d * value f.n i) (i-1) z)
    (right : ¬ Above (d * value f.n i) (d * value f.n (i+1)) i z) :
    round f d z = i := by
  obtain ⟨_, cut⟩ := round_correct f hd z
  have low := cut (i-1) (by omega)
  rw [Nat.sub_add_cancel lo] at low
  have := low.mpr left
  have := (not_congr (cut i hi)).mpr right
  omega

theorem witness_rn64 : rn64 (dot (decode witness)) = 0x42001f4e10000000 := by
  rw [witness_sum, rn64]
  apply at_code <;> first | decide | (unfold Above; decide)

theorem witness_inexact : ¬ On64 (dot (decode witness)) := by
  rintro ⟨i, hi, eq⟩
  have correct : rn64 (dot (decode witness)) = i := by
    rw [rn64, ← eq, ← Nat.one_mul (value binary64.n i)]
    exact round_exact _ (by decide) (Nat.le_of_lt hi)
  rw [← correct, witness_rn64, witness_sum] at eq
  exact (by decide : value binary64.n 0x42001f4e10000000 ≠
    (9076039527432193 : Int).natAbs * 2^(binary64.q - 20)) eq

/-- Direct nearest-even rounding goes up. Rounding through binary64
first loses the last unit, leaving a binary32 tie which rounds down. -/
theorem double_round :
    rn32 (dot (decode witness)) = 0x5000fa71 ∧
    via64 (dot (decode witness)) = 0x5000fa70 := by
  constructor
  · rw [witness_sum, rn32]
    apply at_code <;> first | decide | (unfold Above; decide)
  · rw [via64, witness_rn64]
    apply at_code <;> first | decide | (unfold Above; decide)

/-- The universal bound by row length is sharp. -/
theorem threshold (n : Nat) :
    (∀ bs : List Block, bs.length ≤ n →
      ∀ ps, Part ps (decode bs) → On64 (dot ps)) ↔ n ≤ 75 := by
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro gt
    exact witness_inexact
      (all witness (by rw [witness_length]; omega) (decode witness) ⟨[], by simp⟩)
  · intro cap bs len _ part
    exact partial75 (Nat.le_trans len cap) part

/-! ## Signed binary64 addition and final binary32 narrowing -/

open Fused IEEE754

/-- Encode on the 2⁻²⁰ grid using nearest-even and canonical +0. -/
def word64 (z : Int) := binary64.pack (decide (z < 0)) (rn64 z)

theorem On64.code {z : Int} (h : On64 z) :
    rn64 z < binary64.inf ∧ value binary64.n (rn64 z) = z.natAbs * 2^(binary64.q - 20) := by
  obtain ⟨k, hk, eq⟩ := h
  have e : rn64 z = k := by
    rw [rn64, ← eq, ← Nat.one_mul (value binary64.n k)]
    exact round_exact _ (by decide) (Nat.le_of_lt hk)
  rw [e]
  exact ⟨hk, eq⟩

theorem On64.read {z : Int} (h : On64 z) :
    Fused.read binary64 (word64 z) =
      .finite (z * ↑(2^(binary64.q - 20) : Nat)) (decide (z < 0)) := by
  obtain ⟨fin, eq⟩ := h.code
  rw [word64, read_pack _ (Nat.lt_trans fin binary64.room),
    ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt fin)), ite_eq_right (Nat.ne_of_lt fin),
    eq, Int.natCast_mul]
  simp only [decide_eq_true_eq, ← Int.neg_mul]
  split <;> congr 2 <;> omega

private theorem round_ratio (f : Format) {a b d e : Nat} (hd : 0 < d) (he : 0 < e)
    (eq : e*a = d*b) : round f d a = round f e b :=
  Nat.le_antisymm (round_mono f hd he (Nat.le_of_eq eq))
    (round_mono f he hd (Nat.le_of_eq eq.symm))

private theorem neg_scale (v : Int) (s : Bool) (n : Nat) :
    negative (v * ↑(2^n : Nat)) s = negative v s := by
  have pos : (0 : Int) < ↑(2^n : Nat) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have sign := Int.mul_lt_mul_right (b := v) (c := 0) pos
  rw [Int.zero_mul] at sign
  simp only [negative, sign, Int.mul_eq_zero, Int.ne_of_gt pos, or_false]

/-- Precisely one binary64 rounding of the signed sum, including the
case where the sum itself is inexact. -/
theorem add64 {a b : Int} (ha : On64 a) (hb : On64 b) (nan : Nat) :
    fadd binary64 .rn nan (word64 a) (word64 b) = word64 (a + b) := by
  have sign : negative (a + b)
      (negative a (decide (a < 0)) && negative b (decide (b < 0))) = decide (a + b < 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [negative]
    omega
  rw [fadd, ha.read, hb.read]
  simp only [addExact, ite_eq_right (by decide : RMode.rn ≠ RMode.rd), Exact.scale, writeMode,
    ← Int.add_mul, neg_scale, sign, Int.natAbs_mul, Int.natAbs_natCast,
    roundMag_rn, word64, rn64]
  congr 1
  apply round_ratio _ (Nat.two_pow_pos _) (by decide)
  rw [Nat.one_mul, Nat.mul_comm (2^binary64.q)]

/-- Right-to-left accumulation of the exact integer block contributions.
Each add uses IEEE754.fadd in nearest-even mode. -/
def accumulate (nan : Nat) : List Block → Nat
  | [] => word64 0
  | b :: bs => fadd binary64 .rn nan (word64 b.eval) (accumulate nan bs)

/-- At 76 blocks the final add may round, but the proper suffix is exact.
Thus the word still equals the single binary64 rounding of the whole dot. -/
theorem accumulate76 {bs : List Block} (len : bs.length ≤ 76) (nan : Nat) :
    accumulate nan bs = word64 (dot (decode bs)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have tail : bs.length ≤ 75 := by simpa using len
    have one : On64 b.eval := by
      rw [b.exact]
      have h := partial75 (bs := [b]) (ps := decode [b]) (by simp) ⟨[], by simp⟩
      simpa [decode] using h
    have rest := partial75 tail (ps := decode bs) ⟨[], by simp⟩
    rw [accumulate, ih (by omega), add64 one rest]
    change word64 (b.eval + dot (decode bs)) = word64 (dot (b.decode ++ decode bs))
    rw [b.exact, dot_append]

/-- Round a finite binary64 word once to binary32, nearest even. -/
def narrow (w : Nat) :=
  binary32.pack (decide (binary64.sign ≤ w))
    (round binary32 (2^(binary64.q - binary32.q)) (value binary64.n (w % binary64.sign)))

def direct (z : Int) := binary32.pack (decide (z < 0)) (rn32 z)

private theorem narrow_word {z : Int} (fin : rn64 z < binary64.inf) :
    narrow (word64 z) = binary32.pack (decide (z < 0)) (via64 z) := by
  obtain ⟨mag, sign⟩ := packed (decide (z < 0)) (Nat.lt_trans fin binary64.room)
  rw [narrow, word64, mag, sign]
  rfl

theorem On64.narrow_direct {z : Int} (h : On64 z) :
    narrow (word64 z) = direct z := by
  rw [narrow_word h.code.1, direct, via64, h.code.2, rn32]
  congr 1
  apply round_ratio _ (Nat.two_pow_pos _) (by decide)
  rw [Nat.one_mul, Nat.mul_left_comm, ← Nat.pow_add]
  rfl

/-- Exact block conversion, nearest-even binary64 additions and one final
nearest-even narrowing agree with direct binary32 rounding through 75 blocks. -/
theorem narrow75 {bs : List Block} (len : bs.length ≤ 75) (nan : Nat) :
    narrow (accumulate nan bs) = direct (dot (decode bs)) := by
  rw [accumulate76 (by omega)]
  exact (partial75 len (ps := decode bs) ⟨[], by simp⟩).narrow_direct

/-- The extra rounding changes the observable binary32 word at 76 blocks. -/
theorem narrow76 (nan : Nat) :
    direct (dot (decode witness)) = 0x5000fa71 ∧
    narrow (accumulate nan witness) = 0x5000fa70 := by
  have fin : rn64 (dot (decode witness)) < binary64.inf := by rw [witness_rn64]; decide
  rw [accumulate76 (Nat.le_of_eq witness_length), narrow_word fin, direct, double_round.1,
    double_round.2, witness_sum]
  decide

end AsIf.NVBound
