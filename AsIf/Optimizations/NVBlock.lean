import AsIf.Optimizations.FP8MXFP4

/-!
Exact NVFP4 block dots before the two tensor-wide scales. The observable
is a signed integer counting units of 2⁻²⁰. We identify the two zero signs.
No floating-point accumulation, output rounding, packing or ISA is assumed.

Each operand has one unsigned finite E4M3FN scale for each 16 E2M1
nibbles. Scale codes 0..126 include zero and subnormals, excluding NaN
(127). The two operands are paired before any partition or permutation.
-/

namespace AsIf.NVBlock

open FP8MXFP4

abbrev Nibble := Fin 16
abbrev Scale := Fin 127
abbrev Pair := Int × Int

structure Block where
  weight : Scale
  activation : Scale
  lanes : List (Nibble × Nibble)
  width : lanes.length = 16

/-- E4M3FN significand in integer units, including the subnormal case. -/
def mant (s : Scale) : Nat := if s.val < 8 then s.val else 8 + s.val % 8

/-- Left shift relative to the 2⁻⁹ scale grid. -/
def shift (s : Scale) : Nat := s.val / 8 - 1

theorem scale_exact (s : Scale) : e4m3Int512 s.val = (mant s : Int) <<< shift s := by
  have pos : s.val / 128 = 0 := by omega
  have e : (s.val / 8) % 16 = s.val / 8 := Nat.mod_eq_of_lt (by omega)
  have finite : ¬ (s.val / 8 = 15 ∧ s.val % 8 = 7) := by omega
  simp only [e4m3Int512, pos, e, finite, Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte,
    mant, shift, Int.shiftLeft_eq']
  by_cases h : s.val < 8
  · simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, h]
  · simp [h, show s.val / 8 ≠ 0 by omega]

def products (ps : List Pair) := ps.map (fun p => p.1 * p.2)

def dot (ps : List Pair) := (products ps).sum

def scale (w x : Int) (ps : List Pair) : List Pair :=
  ps.map (fun p => (p.1 * w, p.2 * x))

theorem dot_scale (w x : Int) (ps : List Pair) :
    dot (scale w x ps) = dot ps * (w * x) := by
  induction ps with
  | nil => simp [dot, products, scale]
  | cons p ps ih =>
    change p.1 * w * (p.2 * x) + dot (scale w x ps) = (p.1 * p.2 + dot ps) * (w * x)
    rw [ih, Int.add_mul, Int.mul_assoc, Int.mul_left_comm w, ← Int.mul_assoc]

/-- Raw E2M1 operands in half units. -/
def Block.raw (b : Block) : List Pair :=
  b.lanes.map (fun p => (mxfp4Int2 p.1.val, mxfp4Int2 p.2.val))

/-- Each decoded element counts units of 2⁻¹⁰. -/
def Block.decode (b : Block) : List Pair :=
  scale (e4m3Int512 b.weight.val) (e4m3Int512 b.activation.val) b.raw

/-- Compute the unscaled 16-lane dot once, then apply two 4-bit multipliers. -/
def Block.coeff (b : Block) : Int :=
  dot b.raw * (mant b.weight : Int) * (mant b.activation : Int)

def Block.eval (b : Block) := b.coeff <<< (shift b.weight + shift b.activation)

theorem Block.exact (b : Block) : b.eval = dot b.decode := by
  rw [Block.eval, Block.coeff, Block.decode, dot_scale, scale_exact, scale_exact,
    Int.shiftLeft_eq, Int.shiftLeft_eq, Int.shiftLeft_eq, Int.pow_add]
  ac_rfl

/-- Sum of absolute values, zero on an empty list. -/
def l1 (xs : List Int) : Nat := (xs.map Int.natAbs).sum

/-- Maximum absolute value, zero on an empty list. -/
def peak (xs : List Int) : Nat := xs.foldr (fun x m => max x.natAbs m) 0

/-- Separate row statistics. The first factor can be cached per weight row. -/
def budget (ps : List Pair) : Nat := l1 (ps.map Prod.fst) * peak (ps.map Prod.snd)

private theorem sum_bound (xs : List Int) : xs.sum.natAbs ≤ l1 xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

theorem products_bound (ps : List Pair) : l1 (products ps) ≤ budget ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    let w := l1 (ps.map Prod.fst)
    let x := peak (ps.map Prod.snd)
    change l1 (products ps) ≤ w * x at ih
    change (p.1 * p.2).natAbs + l1 (products ps) ≤
      (p.1.natAbs + w) * max p.2.natAbs x
    rw [Int.natAbs_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left ..))
      (Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.le_max_right ..)))

private theorem stats_bound {ps : List Pair} {w x : Nat}
    (h : ∀ p ∈ ps, p.1.natAbs ≤ w ∧ p.2.natAbs ≤ x) :
    l1 (ps.map Prod.fst) ≤ ps.length * w ∧ peak (ps.map Prod.snd) ≤ x := by
  induction ps with
  | nil => simp [l1, peak]
  | cons p ps ih =>
    obtain ⟨hw, hx⟩ := h p List.mem_cons_self
    obtain ⟨tw, tx⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change p.1.natAbs + l1 (ps.map Prod.fst) ≤ (ps.length + 1) * w ∧
      max p.2.natAbs (peak (ps.map Prod.snd)) ≤ x
    rw [Nat.succ_mul]
    omega

theorem budget_bound {ps : List Pair} {w x : Nat}
    (h : ∀ p ∈ ps, p.1.natAbs ≤ w ∧ p.2.natAbs ≤ x) :
    budget ps ≤ ps.length * w * x := by
  exact Nat.mul_le_mul (stats_bound h).1 (stats_bound h).2

theorem dot_bound (ps : List Pair) : (dot ps).natAbs ≤ budget ps :=
  Nat.le_trans (sum_bound _) (products_bound ps)

/-- A subcollection with multiplicities. Permutation allows any summation
order and the complement prevents the reuse of a lane. -/
def Part {α : Type} (ps row : List α) : Prop := ∃ rest, (ps ++ rest).Perm row

theorem Part.l1_bound {ps row : List Pair} (h : Part ps row) :
    (dot ps).natAbs ≤ l1 (products row) := by
  obtain ⟨rest, perm⟩ := h
  apply Nat.le_trans (sum_bound _)
  have eq := ((perm.map (fun p => p.1 * p.2)).map Int.natAbs).sum_nat
  unfold l1 products
  rw [← eq, List.map_append, List.map_append, List.sum_append_nat]
  exact Nat.le_add_right _ _

theorem Part.bound {ps row : List Pair} (h : Part ps row) :
    (dot ps).natAbs ≤ budget row := Nat.le_trans h.l1_bound (products_bound row)

theorem Block.raw_bound (b : Block) : (dot b.raw).natAbs ≤ 2304 := by
  have bounds : ∀ p ∈ b.raw, p.1.natAbs ≤ 12 ∧ p.2.natAbs ≤ 12 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    have := mxfp4_int2_bound q.1.val
    have := mxfp4_int2_bound q.2.val
    dsimp
    omega
  have h := Nat.le_trans (dot_bound _) (budget_bound bounds)
  simpa [Block.raw, b.width] using h

theorem mant_bound (s : Scale) : mant s ≤ 15 := by
  unfold mant
  split <;> omega

/-- This bound includes both significands before applying the joint shift.
19 bits count magnitude only. The sign is separate. -/
theorem Block.coeff_bound (b : Block) :
    b.coeff.natAbs ≤ 518400 ∧ b.coeff.natAbs < 2^19 := by
  have h : b.coeff.natAbs ≤ 518400 := by
    rw [Block.coeff, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.mul_le_mul b.raw_bound (mant_bound _)) (mant_bound _)
  omega

/-- An odd coefficient that genuinely needs 19 significand bits. -/
theorem coeff_odd :
    ∃ b : Block, 2^18 < b.coeff ∧ b.coeff % 2 = 1 := by
  refine ⟨⟨119, 119, (1, 1) :: List.replicate 15 (7, 7), by simp⟩, ?_⟩
  decide

theorem Block.shift_bound (b : Block) : shift b.weight + shift b.activation ≤ 28 := by
  unfold shift
  omega

def decode (bs : List Block) := bs.flatMap Block.decode

theorem dot_append (ps qs : List Pair) : dot (ps ++ qs) = dot ps + dot qs := by
  simp [dot, products]

/-- The once-per-block scale factors produce the exact decoded dot. -/
theorem row_exact (bs : List Block) : (bs.map Block.eval).sum = dot (decode bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change b.eval + (bs.map Block.eval).sum = dot (b.decode ++ decode bs)
    rw [ih, b.exact, dot_append]

theorem decode_length (bs : List Block) : (decode bs).length = bs.length * 16 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (b.decode ++ decode bs).length = (bs.length + 1) * 16
    rw [List.length_append, ih, Nat.succ_mul]
    simp [Block.decode, scale, Block.raw, b.width, Nat.add_comm]

theorem elem_bound (n : Nibble) (s : Scale) :
    (mxfp4Int2 n.val * e4m3Int512 s.val).natAbs ≤ 2752512 := by
  rw [Int.natAbs_mul]
  have := mxfp4_int2_bound n.val
  have := e4m3_int512_bound s.val
  exact Nat.mul_le_mul (show (mxfp4Int2 n.val).natAbs ≤ 12 by omega)
    (show (e4m3Int512 s.val).natAbs ≤ 229376 by omega)

private theorem decode_bound (bs : List Block) :
    ∀ p ∈ decode bs, p.1.natAbs ≤ 2752512 ∧ p.2.natAbs ≤ 2752512 := by
  intro p hp
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
  exact ⟨elem_bound r.1 b.weight, elem_bound r.2 b.activation⟩

theorem row_budget (bs : List Block) :
    budget (decode bs) ≤ bs.length * 16 * 2752512 * 2752512 := by
  rw [← decode_length]
  exact budget_bound (decode_bound bs)

theorem bound_2304 {bs : List Block} (len : bs.length = 144) :
    budget (decode bs) ≤ 17455846602571776 := by
  simpa [len] using row_budget bs

/-- Both nibbles decode to +6 and both scales to 448 in every lane. -/
def maxBlock : Block :=
  ⟨126, 126, List.replicate 16 (7, 7), List.length_replicate⟩

theorem tight_2304 :
    ∃ bs : List Block, bs.length = 144 ∧ dot (decode bs) = 17455846602571776 := by
  refine ⟨List.replicate 144 maxBlock, List.length_replicate, ?_⟩
  rw [← row_exact, List.map_replicate, List.sum_replicate_int]
  decide

/-- One minimal product and 143 maximal blocks. Even removing all common
powers of two from the final answer can require 54 magnitude bits. -/
theorem odd_2304 :
    ∃ bs : List Block, bs.length = 144 ∧
      2^53 < dot (decode bs) ∧ dot (decode bs) % 2 = 1 := by
  let tiny : Block := ⟨1, 1, (1, 1) :: List.replicate 15 (0, 0), by simp⟩
  refine ⟨tiny :: List.replicate 143 maxBlock, by simp, ?_⟩
  rw [← row_exact, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate_int]
  decide +revert

/-- Modular products and additions, including conversion of signed operands. -/
def wordDot (bits : Nat) (ps : List Pair) : BitVec bits :=
  (ps.map (fun p => BitVec.ofInt bits p.1 * BitVec.ofInt bits p.2)).sum

theorem wordDot_mod (bits : Nat) (ps : List Pair) :
    wordDot bits ps = BitVec.ofInt bits (dot ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change BitVec.ofInt bits p.1 * BitVec.ofInt bits p.2 + wordDot bits ps =
      BitVec.ofInt bits (p.1 * p.2 + dot ps)
    rw [ih, BitVec.ofInt_add, BitVec.ofInt_mul]

private theorem read_exact {bits : Nat} {v : Int} (pos : 0 < bits)
    (h : v.natAbs < 2^(bits - 1)) : (BitVec.ofInt bits v).toInt = v := by
  have e : ((2^(bits - 1) : Nat) : Int) = 2^(bits - 1) := by simp
  apply BitVec.toInt_ofInt_eq_self pos <;> omega

theorem Part.word55 {ps : List Pair} {bs : List Block} (h : Part ps (decode bs))
    (len : bs.length = 144) : (wordDot 55 ps).toInt = dot ps := by
  rw [wordDot_mod]
  exact read_exact (by decide) (Nat.lt_of_le_of_lt
    (Nat.le_trans h.bound (bound_2304 len)) (by decide))

/-- Necessary and sufficient total signed width, including the sign. -/
theorem width_2304 (bits : Nat) :
    (∀ bs : List Block, bs.length = 144 →
      (wordDot bits (decode bs)).toInt = dot (decode bs)) ↔ 55 ≤ bits := by
  constructor
  · intro all
    obtain ⟨bs, len, eq⟩ := tight_2304
    have small := BitVec.toInt_lt (x := wordDot bits (decode bs))
    rw [all bs len, eq] at small
    apply Nat.le_of_not_lt
    intro lt
    have hi : 2^(bits - 1) ≤ (2^53 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    have e : ((2^(bits - 1) : Nat) : Int) = 2^(bits - 1) := by simp
    omega
  · intro lo bs len
    rw [wordDot_mod]
    apply read_exact (by omega)
    have hi := Nat.le_trans (dot_bound _) (bound_2304 len)
    have cap : (2^54 : Nat) ≤ 2^(bits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-! ## A reusable signed 32-bit guard -/

/-- Cache the threshold floor((2³¹−1) / weightL1) per nonzero row.
An all-zero weight row always passes. -/
def fits32 (weightL1 activationMax : Nat) : Bool :=
  weightL1 == 0 || decide (activationMax ≤ (2^31 - 1) / weightL1)

theorem fits32_iff (w x : Nat) : fits32 w x = true ↔ w * x < 2^31 := by
  by_cases z : w = 0
  · simp [fits32, z]
  · simp [fits32, z, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z), Nat.mul_comm x w]
    omega

def guard (ps : List Pair) := fits32 (l1 (ps.map Prod.fst)) (peak (ps.map Prod.snd))

theorem guard_iff (ps : List Pair) : guard ps = true ↔ budget ps < 2^31 :=
  fits32_iff _ _

/-- Applies equally to an individual product, a SIMD lane, a loop prefix
or a sum of disjoint tiles in any order. -/
theorem Part.word32 {ps row : List Pair} (part : Part ps row) (ok : guard row = true) :
    (wordDot 32 ps).toInt = dot ps := by
  rw [wordDot_mod]
  exact read_exact (by decide) (Nat.lt_of_le_of_lt part.bound ((guard_iff row).mp ok))

/-- Reduction leaves may hold entire tiles, including empty ones. -/
inductive Tree where
  | tile (ps : List Pair)
  | add (l r : Tree)

def Tree.lanes : Tree → List Pair
  | .tile ps => ps
  | .add l r => l.lanes ++ r.lanes

def Tree.run (bits : Nat) : Tree → BitVec bits
  | .tile ps => wordDot bits ps
  | .add l r => l.run bits + r.run bits

/-- Every tile and every internal addition returns its exact signed value. -/
def Tree.Safe (bits : Nat) : Tree → Prop
  | .tile ps => (wordDot bits ps).toInt = dot ps
  | .add l r => l.Safe bits ∧ r.Safe bits ∧
      (l.run bits + r.run bits).toInt = dot l.lanes + dot r.lanes

theorem Tree.run_mod (bits : Nat) (t : Tree) :
    t.run bits = BitVec.ofInt bits (dot t.lanes) := by
  induction t with
  | tile ps => exact wordDot_mod _ _
  | add l r il ir => rw [run, lanes, dot_append, il, ir, BitVec.ofInt_add]

private theorem Tree.safe_of_l1 {bits : Nat} {t : Tree} (pos : 0 < bits)
    (h : l1 (products t.lanes) < 2^(bits - 1)) : t.Safe bits := by
  induction t with
  | tile ps =>
    rw [Safe, wordDot_mod]
    exact read_exact pos (Nat.lt_of_le_of_lt (sum_bound _) h)
  | add l r il ir =>
    have bound : l1 (products l.lanes) + l1 (products r.lanes) < 2^(bits - 1) := by
      simpa [lanes, l1, products] using h
    refine ⟨il (by omega), ir (by omega), ?_⟩
    rw [run_mod, run_mod, ← BitVec.ofInt_add, ← dot_append]
    exact read_exact pos (Nat.lt_of_le_of_lt (sum_bound _) h)

/-- The same guard certifies an arbitrary partition and binary reduction
tree. A permutation of the paired inputs checks multiplicities and coverage. -/
theorem Tree.correct {bits : Nat} {t : Tree} {ps : List Pair}
    (pos : 0 < bits) (order : t.lanes.Perm ps) (ok : budget ps < 2^(bits - 1)) :
    t.Safe bits ∧ (t.run bits).toInt = dot ps := by
  have perm := order.map (fun p => p.1 * p.2)
  have eq : dot t.lanes = dot ps :=
    perm.foldr_eq' (f := Int.add) (fun _ _ _ _ _ => Int.add_left_comm ..) 0
  constructor
  · apply safe_of_l1 pos
    have norms : l1 (products t.lanes) = l1 (products ps) := (perm.map Int.natAbs).sum_nat
    rw [norms]
    exact Nat.lt_of_le_of_lt (products_bound _) ok
  · rw [run_mod, eq]
    exact read_exact pos (Nat.lt_of_le_of_lt (dot_bound _) ok)

/-! ## Normalize each row independently -/

/-- A normalized weight unit is 2^(d−10), an activation unit 2^(k−10).
Alignment can come from the nibble, the scale significand or the exponent. -/
def Aligned (d k : Nat) (ps : List Pair) : Prop :=
  ∀ p ∈ ps, (2 : Int)^d ∣ p.1 ∧ (2 : Int)^k ∣ p.2

def normalize (d k : Nat) (ps : List Pair) : List Pair :=
  ps.map (fun p => (p.1 / 2^d, p.2 / 2^k))

theorem Aligned.recover {d k : Nat} {ps : List Pair} (h : Aligned d k ps) :
    scale (2^d) (2^k) (normalize d k ps) = ps := by
  rw [scale, normalize, List.map_map]
  refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id ps)
  intro p hp
  obtain ⟨hw, hx⟩ := h p hp
  simp [Int.ediv_mul_cancel hw, Int.ediv_mul_cancel hx]

theorem Aligned.restore {d k : Nat} {ps : List Pair} (h : Aligned d k ps) :
    dot (normalize d k ps) <<< (d + k) = dot ps := by
  rw [Int.shiftLeft_eq, Int.pow_add, ← dot_scale, h.recover]

/-- Sign-extend the narrow result before restoring the original grid. -/
theorem Aligned.word32 {d k : Nat} {ps : List Pair} (h : Aligned d k ps)
    (ok : guard (normalize d k ps) = true) :
    (wordDot 32 (normalize d k ps)).toInt <<< (d + k) = dot ps := by
  have full : Part (normalize d k ps) (normalize d k ps) := ⟨[], by simp⟩
  rw [full.word32 ok, h.restore]

theorem Aligned.partition {d k : Nat} {ps : List Pair} {t : Tree} (h : Aligned d k ps)
    (ok : guard (normalize d k ps) = true) (order : t.lanes.Perm (normalize d k ps)) :
    t.Safe 32 ∧ (t.run 32).toInt <<< (d + k) = dot ps := by
  obtain ⟨safe, eq⟩ := Tree.correct (bits := 32) (by decide) order ((guard_iff _).mp ok)
  exact ⟨safe, by rw [eq, h.restore]⟩

/-- These bounds make the guard usable with either the measured activation
peak or an upper bound derived only from its grid. -/
theorem Aligned.stats {bs : List Block} {d k : Nat} (h : Aligned d k (decode bs)) :
    l1 ((normalize d k (decode bs)).map Prod.fst) ≤ bs.length * 16 * (2752512 / 2^d) ∧
    peak ((normalize d k (decode bs)).map Prod.snd) ≤ 2752512 / 2^k := by
  have len : (normalize d k (decode bs)).length = bs.length * 16 := by
    simp [normalize, decode_length]
  rw [← len]
  apply stats_bound
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hw, hx⟩ := h q hq
  obtain ⟨bw, bx⟩ := decode_bound bs q hq
  dsimp only
  rw [Int.natAbs_ediv_of_dvd hw, Int.natAbs_ediv_of_dvd hx, Int.natAbs_pow, Int.natAbs_pow]
  exact ⟨Nat.div_le_div_right bw, Nat.div_le_div_right bx⟩

/-- At 2304 elements, 23 removable bits across the operands suffice even
at the largest amplitudes. The two grids can differ. -/
theorem Aligned.auto_2304 {bs : List Block} {d k : Nat} (h : Aligned d k (decode bs))
    (len : bs.length = 144) (bits : 23 ≤ d + k) :
    guard (normalize d k (decode bs)) = true := by
  rw [guard_iff]
  have bound := Nat.mul_le_mul h.stats.1 h.stats.2
  apply Nat.lt_of_le_of_lt bound
  apply Nat.lt_of_mul_lt_mul_right (a := 2^(d+k))
  have less : 2^23 ≤ (2^(d+k) : Nat) := Nat.pow_le_pow_right (by decide) bits
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ less)
  have e : bs.length * 16 * (2752512 / 2^d) * (2752512 / 2^k) * 2^(d+k) =
      bs.length * 16 * (2752512 / 2^d * 2^d) * (2752512 / 2^k * 2^k) := by
    rw [Nat.pow_add]
    ac_rfl
  rw [e, len]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
    (Nat.div_mul_le_self ..)) (by decide)

/-- With activation grid 2¹ the peak is at most 1344. A cached normalized
weight L1 of at most 1597830 therefore suffices for every such activation. -/
theorem Aligned.static_guard {bs : List Block} {d : Nat} (h : Aligned d 11 (decode bs))
    (weights : l1 ((normalize d 11 (decode bs)).map Prod.fst) ≤ 1597830) :
    guard (normalize d 11 (decode bs)) = true := by
  rw [guard_iff]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul weights h.stats.2) (by decide)

/-- A universal tile size for the grid-2 case, even on dense extreme inputs. -/
theorem Aligned.tile74 {bs : List Block} (h : Aligned 11 11 (decode bs))
    (len : bs.length ≤ 74) : guard (normalize 11 11 (decode bs)) = true := by
  rw [guard_iff]
  have weights := Nat.le_trans h.stats.1
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ len))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul weights h.stats.2) (by decide)

/-- Sufficient scale-only check for dropping d low bits. No divisibility
tests on the E2M1 payload or E4M3FN significand are needed here. -/
def Permits (s : Scale) (d : Nat) : Prop := s.val = 0 ∨ d ≤ shift s

def Scales (bs : List Block) (d k : Nat) : Prop :=
  ∀ b ∈ bs, Permits b.weight d ∧ Permits b.activation k

theorem Permits.factor {s : Scale} {d : Nat} (h : Permits s d) :
    e4m3Int512 s.val = ((mant s : Int) <<< (shift s - d)) * 2^d := by
  rw [scale_exact, Int.shiftLeft_eq, Int.shiftLeft_eq, Int.mul_assoc, ← Int.pow_add]
  rcases h with z | le
  · simp [mant, z]
  · rw [Nat.sub_add_cancel le]

theorem Scales.aligned {bs : List Block} {d k : Nat} (h : Scales bs d k) :
    Aligned d k (decode bs) := by
  intro p hp
  obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
  obtain ⟨hw, hx⟩ := h b hb
  dsimp only
  rw [hw.factor, hx.factor, ← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨Int.dvd_mul_left .., Int.dvd_mul_left ..⟩

/-- Nonzero exponent fields at least 12 give element grid 2¹.
This alone does not guarantee signed 32-bit range. -/
theorem grid_two {bs : List Block}
    (h : ∀ b ∈ bs, (b.weight.val = 0 ∨ 12 ≤ b.weight.val / 8) ∧
      (b.activation.val = 0 ∨ 12 ≤ b.activation.val / 8)) :
    Scales bs 11 11 := by
  intro b hb
  obtain ⟨hw, hx⟩ := h b hb
  unfold Permits shift
  omega

/-! ## Block implementation with modular arithmetic -/

/-- Dot, two significand multiplies, and a single left shift. Use d = k = 0
for the full grid. The order of operations is the same at any word width. -/
def Block.word (bits d k : Nat) (b : Block) : BitVec bits :=
  (wordDot bits b.raw * BitVec.ofInt bits (mant b.weight : Int) *
    BitVec.ofInt bits (mant b.activation : Int)) <<<
      ((shift b.weight - d) + (shift b.activation - k))

private theorem shift_mod (bits : Nat) (v : Int) (n : Nat) :
    BitVec.ofInt bits v <<< n = BitVec.ofInt bits (v <<< n) := by
  have two : BitVec.twoPow bits n = BitVec.ofNat bits (2^n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]
  rw [BitVec.shiftLeft_eq_mul_twoPow, two, Int.shiftLeft_eq', BitVec.ofInt_mul,
    BitVec.ofInt_natCast]

theorem Block.normalized {b : Block} {d k : Nat}
    (hw : Permits b.weight d) (hx : Permits b.activation k) :
    b.coeff <<< ((shift b.weight - d) + (shift b.activation - k)) =
      dot (normalize d k b.decode) := by
  have eq : normalize d k b.decode =
      scale ((mant b.weight : Int) <<< (shift b.weight - d))
        ((mant b.activation : Int) <<< (shift b.activation - k)) b.raw := by
    rw [normalize, Block.decode, scale, scale, List.map_map, hw.factor, hx.factor]
    apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_def]
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_ediv_cancel _ (Int.pow_ne_zero (by decide)),
      Int.mul_ediv_cancel _ (Int.pow_ne_zero (by decide))]
  rw [eq, dot_scale, Block.coeff, Int.shiftLeft_eq, Int.shiftLeft_eq, Int.shiftLeft_eq,
    Int.pow_add]
  ac_rfl

theorem Block.word_mod (bits : Nat) {b : Block} {d k : Nat}
    (hw : Permits b.weight d) (hx : Permits b.activation k) :
    b.word bits d k = BitVec.ofInt bits (dot (normalize d k b.decode)) := by
  rw [Block.word, wordDot_mod, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, shift_mod,
    ← Block.normalized hw hx]
  rfl

def wordRow (bits d k : Nat) (bs : List Block) : BitVec bits :=
  (bs.map (Block.word bits d k)).sum

theorem Scales.word_mod {bs : List Block} {d k : Nat} (h : Scales bs d k) (bits : Nat) :
    wordRow bits d k bs = BitVec.ofInt bits (dot (normalize d k (decode bs))) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hw, hx⟩ := h b List.mem_cons_self
    have tail : Scales bs d k := fun c hc => h c (List.mem_cons_of_mem b hc)
    change b.word bits d k + wordRow bits d k bs =
      BitVec.ofInt bits (dot (normalize d k (b.decode ++ decode bs)))
    have app : normalize d k (b.decode ++ decode bs) =
        normalize d k b.decode ++ normalize d k (decode bs) := List.map_append
    rw [app, dot_append, BitVec.ofInt_add, Block.word_mod bits hw hx, ih tail]

/-- One pair of row statistics certifies every partial sum of the modular
block kernel. A part may be any multiset-preserving subset in any order. -/
theorem Scales.partial32 {bs row : List Block} {d k : Nat} (h : Scales row d k)
    (ok : guard (normalize d k (decode row)) = true) (part : Part bs row) :
    (wordRow 32 d k bs).toInt = dot (normalize d k (decode bs)) := by
  obtain ⟨rest, perm⟩ := part
  have small : Scales bs d k :=
    fun b hb => h b (perm.subset (List.mem_append_left _ hb))
  have sub : Part (normalize d k (decode bs)) (normalize d k (decode row)) := by
    refine ⟨normalize d k (decode rest), ?_⟩
    have map := (perm.flatMap_right Block.decode).map
      (fun p => (p.1 / 2^d, p.2 / 2^k))
    rw [List.flatMap_append, List.map_append] at map
    exact map
  rw [small.word_mod, ← wordDot_mod]
  exact sub.word32 ok

/-- The narrow block algorithm returns exactly the same sum as full
decoding, with the restoration shift performed after signed readback. -/
theorem Scales.word32 {bs : List Block} {d k : Nat} (h : Scales bs d k)
    (ok : guard (normalize d k (decode bs)) = true) :
    (wordRow 32 d k bs).toInt <<< (d + k) = dot (decode bs) := by
  rw [h.word_mod, ← wordDot_mod]
  exact h.aligned.word32 ok

/-- The unconditional 55-bit path covers all 2304-element inputs. -/
theorem word55_2304 {bs : List Block} (len : bs.length = 144) :
    (wordRow 55 0 0 bs).toInt = dot (decode bs) := by
  have h : Scales bs 0 0 := fun _ _ => ⟨Or.inr (Nat.zero_le _), Or.inr (Nat.zero_le _)⟩
  have eq : normalize 0 0 (decode bs) = decode bs := by
    simp [normalize]
  rw [h.word_mod, eq, ← wordDot_mod]
  exact (width_2304 55).mpr (by decide) bs len

/-- The 75th block can overflow a signed grid-2 accumulation. -/
theorem tile75_overflow :
    ∃ bs : List Block, bs.length = 75 ∧ Scales bs 11 11 ∧
      dot (normalize 11 11 (decode bs)) = 2167603200 ∧
      (wordRow 32 11 11 bs).toInt = -2127364096 := by
  let bs := List.replicate 75 maxBlock
  have h : Scales bs 11 11 := by
    intro b hb
    have e : b = maxBlock := (List.mem_replicate.mp hb).2
    rw [e]
    exact ⟨Or.inr (by decide), Or.inr (by decide)⟩
  have eq : dot (decode bs) = 75 * maxBlock.eval := by
    rw [← row_exact, List.map_replicate, List.sum_replicate_int]
    rfl
  have exactSum : dot (normalize 11 11 (decode bs)) = 2167603200 := by
    have r := h.aligned.restore
    rw [eq, show maxBlock.eval = 121221156962304 by decide, Int.shiftLeft_eq] at r
    omega
  exact ⟨bs, List.length_replicate, h, exactSum, by rw [h.word_mod, exactSum]; decide⟩

/-- Reference dispatch. Given candidate row shifts, check the scale fields
and the two row statistics. Sign-extend a successful narrow result before
restoring the grid. Fall back to 64-bit arithmetic for every rejected input. -/
def checked (d k : Nat) (bs : List Block) : BitVec 64 :=
  let aligned := bs.all (fun b =>
    (b.weight.val == 0 || decide (d ≤ shift b.weight)) &&
    (b.activation.val == 0 || decide (k ≤ shift b.activation)))
  if aligned && guard (normalize d k (decode bs)) then
    (wordRow 32 d k bs).signExtend 64 <<< (d + k)
  else wordRow 64 0 0 bs

theorem checked_2304 (d k : Nat) {bs : List Block} (len : bs.length = 144) :
    (checked d k bs).toInt = dot (decode bs) := by
  have fits : (BitVec.ofInt 64 (dot (decode bs))).toInt = dot (decode bs) :=
    read_exact (by decide) (Nat.lt_of_le_of_lt
      (Nat.le_trans (dot_bound _) (bound_2304 len)) (by decide))
  unfold checked
  dsimp only
  split
  · rename_i pass
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at pass
    have h : Scales bs d k := pass.1
    have extend (x : BitVec 32) : x.signExtend 64 = BitVec.ofInt 64 x.toInt := by
      rw [← BitVec.toInt_signExtend_of_le (v := 64) (x := x) (by decide), BitVec.ofInt_toInt]
    rw [extend, shift_mod, h.word32 pass.2]
    exact fits
  · have h : Scales bs 0 0 := fun _ _ => ⟨Or.inr (Nat.zero_le _), Or.inr (Nat.zero_le _)⟩
    have eq : normalize 0 0 (decode bs) = decode bs := by simp [normalize]
    rw [h.word_mod, eq]
    exact fits

end AsIf.NVBlock
