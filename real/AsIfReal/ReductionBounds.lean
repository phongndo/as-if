import AsIf.MathCore.TrigReduce

/-!
# Safety conditions for the two Payne–Hanek prefixes

The schema in `tests/oracle/reduction_prefix.py` stops before the sign fold.
Assume a binary32 input bitcast, 32-bit signed counters, unsigned 32- and
64-bit data and an initialized table of ten words. The replay alone adds
unsigned 128-bit packing. The loop specializations below reduce to the
corresponding word-model definitions. The typed source comparison and
the check that callers meet the entry guards are separate.
-/

namespace AsIfReal.ReductionBounds

open AsIf.MathCore
open AsIf.BesselJ.Run (mac mant_word or_add)
open AsIf.Trig.Reduce (fraction fraction_spec)

/-- Number of product limbs and biased exponent field. -/
def Entry (n E : Nat) : Prop :=
  ((n = 4 ∧ 142 ≤ E) ∨ (n = 5 ∧ 130 ≤ E)) ∧ E < 255

def index (E : Nat) : W := BitVec.ofNat 32 (E - 120)
def offset (E : Nat) : W := index E &&& 31#32
def forward (k : Nat) : W := BitVec.ofNat 32 k
def fits (i : Int) : Prop := -(2^31) ≤ i ∧ i < 2^31

variable {n E k : Nat}

/-- The intermediate exponent can be negative. Its biased table address
is nonnegative before the signed right shift. Both loop exits, including
the decrement from zero to −1, are representable. -/
theorem signed (h : Entry n E) :
    let e := (E : Int) - 127 - 23
    let b := e + 30
    fits E ∧ fits ((E : Int) - 127) ∧ fits e ∧ fits b ∧
    10 ≤ b ∧ b ≤ 134 ∧ b = ((E - 120 : Nat) : Int) ∧
    fits (b / 32) ∧ fits (b % 32) ∧ fits (32 - b % 32) ∧
    ∀ i : Int, 0 ≤ i → i ≤ n →
      fits i ∧ fits (i+1) ∧ fits (i-1) ∧ fits (b / 32 + i) ∧ 0 ≤ b / 32 + i ∧ b / 32 + i < 10 := by
  unfold Entry at h
  dsimp only [fits]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, ?_⟩
  intro i lo hi
  omega

theorem fields (x : W) (h : Entry n (x.toNat / 2^23 % 256)) :
    (((x >>> 23 &&& 255#32) - 127#32) - 23#32) + 30#32 = index (x.toNat / 2^23 % 256) ∧
    2^23 ≤ ((x &&& 0x7fffff#32) ||| 0x800000#32).toNat ∧
    ((x &&& 0x7fffff#32) ||| 0x800000#32).toNat < 2^24 := by
  unfold Entry at h
  rw [mant_word]
  refine ⟨BitVec.eq_of_toNat_eq ?_, by omega, by omega⟩
  unfold index
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (255#32).toNat = 2^8-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The guard selects a real table word even for the last lookahead load. -/
theorem table_read (h : Entry n E) (hk : k ≤ n) :
    let j := (index E).sshiftRight 5 + forward k
    j.toNat = (E-120)/32 + k ∧ j.toNat < ASIF_TWO_OVER_PI_WORDS.length ∧
      BitVec.slt j 10#32 = true := by
  unfold Entry at h
  have u : (index E).toNat = E-120 := by rw [index, BitVec.toNat_ofNat]; omega
  have sign : (index E).msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  let j := (index E).sshiftRight 5 + forward k
  have eq : j.toNat = (E-120)/32 + k := by
    dsimp only [j, forward]
    rw [BitVec.toNat_add, BitVec.sshiftRight_eq_of_msb_false sign,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, u, BitVec.toNat_ofNat]
    omega
  have small : j.toNat < 10 := by omega
  refine ⟨eq, small, ?_⟩
  change BitVec.slt j 10#32 = true
  unfold BitVec.slt
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), decide_eq_true_eq]
  change (j.toNat : Int) < 10
  omega

/-! ### The two forward loops -/

def eager (s a b : W) : W := (a <<< s.toNat) ||| (b >>> (32#32-s).toNat)
def splice (s a b : W) : W := cond (s == 0#32) a (eager s a b)
def legal (s : W) : Prop := s.toNat < 32 ∧ (32#32-s).toNat < 32

theorem offset_value (E : Nat) : (offset E).toNat = (E-120)%32 := by
  rw [offset, index, BitVec.toNat_and, show (31#32).toNat = 2^5-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

/-- The two shifts only run on the nonzero arm. Their counts are ordinary
positive integers and their sum is exactly the word width. -/
theorem shift_guard {E : Nat} (arm : (offset E == 0#32) = false) :
    legal (offset E) ∧ (32#32 - offset E).toNat = 32 - (offset E).toNat := by
  have z : (offset E).toNat ≠ 0 := fun hz =>
    beq_eq_false_iff_ne.mp arm (BitVec.eq_of_toNat_eq hz)
  have u := offset_value E
  unfold legal
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Exactly four exponent fields would evaluate a 32-bit right shift by 32
if the guard were dropped. Both entry domains include all four. -/
theorem eager_invalid (h : Entry n E) :
    (¬ legal (offset E) ↔ (offset E).toNat = 0 ∧ (32#32 - offset E).toNat = 32) ∧
    (¬ legal (offset E) ↔ E = 152 ∨ E = 184 ∨ E = 216 ∨ E = 248) := by
  have u := offset_value E
  unfold Entry at h
  unfold legal
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, u]
  omega

def load (n : Nat) (idx : W) (table : List W) : List W :=
  loop (fun k w =>
    let i := forward k
    let j := idx.sshiftRight 5 + i
    put w i (cond (BitVec.slt j 10#32) (at1 table j) 0#32))
    (n+1) (List.replicate (n+1) 0)

def pieces (f : W → W → W → W) (n : Nat) (idx : W) (table : List W) : List W :=
  let w := load n idx table
  loop (fun k p =>
    let i := forward k
    put p i (f (idx &&& 31#32) (at1 w i) (at1 w (i+1#32))))
    n (List.replicate n 0)

private theorem loop_length (f : Nat → List W → List W) (count len : Nat)
    (same : ∀ k w, (f k w).length = w.length) :
    (loop f count (List.replicate len 0)).length = len := by
  induction count with
  | zero => exact List.length_replicate
  | succ k ih => rw [loop, same, ih]

theorem array_lengths (n : Nat) (idx : W) (table : List W) :
    (load n idx table).length = n+1 ∧ (pieces splice n idx table).length = n := by
  dsimp only [pieces, load]
  constructor <;> apply loop_length <;> intro k w <;> exact List.length_set

theorem windows (idx : W) :
    pieces splice 4 idx ASIF_TWO_OVER_PI_WORDS = AsIf.Trig.Reduce.window idx ∧
    pieces splice 5 idx ASIF_TWO_OVER_PI_WORDS = AsIf.BesselJ.Run.window idx := ⟨rfl, rfl⟩

/-- Total bit-vector shifts erase the fault. Even the entire list supplied
to multiplication is identical, for every table. -/
theorem eager_same (n : Nat) (idx : W) (table : List W) :
    pieces eager n idx table = pieces splice n idx table := by
  have eq : eager = splice := by
    funext s a b
    by_cases z : s = 0#32
    · subst s
      change (a <<< 0) ||| (b >>> 32) = a
      rw [BitVec.shiftLeft_zero, BitVec.ushiftRight_eq_zero (by decide), BitVec.or_zero]
    · rw [splice, beq_eq_false_iff_ne.mpr z, Bool.cond_false]
  rw [eq]

/-! ### Initialization in loop order

Track the locations actually written, starting with an empty set even
for the four-limb reducer's explicitly initialized first array. The
initial filler words of the translated lists give no credit here.
-/

def source (n k : Nat) : W := BitVec.ofNat 32 (n-1) - forward k
def destination (n k : Nat) : W := source n k + 1#32

def Written (dst : Nat → W) (count : Nat) : Nat → Prop :=
  loop (fun k (done : Nat → Prop) j => j = (dst k).toNat ∨ done j) count (fun _ => False)

/-- After k writes to either w or p, exactly the first k elements are ready. -/
theorem prefix_written (small : k ≤ 6) (j : Nat) : Written forward k j ↔ j < k := by
  induction k with
  | zero =>
    change False ↔ j < 0
    simp
  | succ k ih =>
    change (j = (BitVec.ofNat 32 k).toNat ∨ Written forward k j) ↔ _
    rw [BitVec.toNat_ofNat, ih (by omega)]
    omega

theorem splice_reads (hn : n ≤ 5) (hk : k < n) :
    (forward k).toNat = k ∧ (forward k + 1#32).toNat = k+1 ∧
    Written forward (n+1) (forward k).toNat ∧
    Written forward (n+1) (forward k + 1#32).toNat := by
  simp only [prefix_written (k := n+1) (by omega)]
  simp only [forward, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Each product reads a prepared limb and writes a distinct accumulator
location in the range 1 through n, starting at the high array index. -/
theorem product_indices (hn : n ≤ 5) (hk : k < n) :
    (source n k).toNat = n-1-k ∧ Written forward n (source n k).toNat ∧
    (destination n k).toNat = n-k ∧ (destination n k).toNat < n+1 := by
  rw [prefix_written (k := n) (by omega)]
  simp only [destination, source, forward, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Before the final carry store, precisely a suffix of acc is ready. -/
theorem suffix_written (hn : n ≤ 5) (hk : k ≤ n) (j : Nat) :
    Written (destination n) k j ↔ n-k < j ∧ j ≤ n := by
  induction k with
  | zero =>
    change False ↔ n-0 < j ∧ j ≤ n
    constructor
    · exact False.elim
    · rintro ⟨_, _⟩; omega
  | succ k ih =>
    change (j = (destination n k).toNat ∨ Written (destination n) k j) ↔ _
    rw [(product_indices hn (show k < n by omega)).2.2.1, ih (by omega)]
    omega

theorem initialized (hn : n ≤ 5) (j : Nat) :
    (j = 0 ∨ Written (destination n) n j) ↔ j < n+1 := by
  rw [suffix_written hn (Nat.le_refl n)]
  omega

/-! ### Reverse multiplication -/

def multiply (p m : W) (c : W64) : W64 := BitVec.setWidth 64 p * BitVec.setWidth 64 m + c

/-- The multiplication and addition fit in 56 bits. Narrowing to a word
keeps precisely the low limb. The next carry fits in 24 bits. -/
theorem multiply_bounds (p m : W) (c : W64) (hm : m.toNat < 2^24) (hc : c.toNat < 2^24) :
    let z := p.toNat*m.toNat + c.toNat
    let v := multiply p m c
    z < 2^56 ∧ v.toNat = z ∧ (BitVec.setWidth 32 v).toNat = z % 2^32 ∧
      (v >>> 32).toNat = z / 2^32 ∧ (v >>> 32).toNat < 2^24 := by
  have hp := p.isLt
  have b : p.toNat*m.toNat ≤ (2^32-1)*(2^24-1) := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨sum, carry, _⟩ := mac p m c hm (by omega)
  dsimp only [multiply]
  refine ⟨by omega, sum, ?_, carry, ?_⟩
  · rw [BitVec.toNat_setWidth, sum]
  · rw [carry]
    omega

def step (n : Nat) (p : List W) (m : W) (k : Nat) (s : List W × W64) : List W × W64 :=
  let v := multiply (at1 p (source n k)) m s.2
  (put s.1 (destination n k) (BitVec.setWidth 32 v), v >>> 32)

def state (n : Nat) (p : List W) (m : W) (k : Nat) : List W × W64 :=
  loop (step n p m) k (List.replicate (n+1) 0, 0#64)

def product (n : Nat) (p : List W) (m : W) : List W :=
  let s := state n p m n
  put s.1 0#32 (BitVec.setWidth 32 s.2)

theorem products (p : List W) (m : W) :
    product 4 p m = AsIf.Trig.Reduce.product p m ∧
    product 5 p m = AsIf.BesselJ.Run.product p m := ⟨rfl, rfl⟩

theorem invariant (p : List W) (m : W) (hm : m.toNat < 2^24) (k : Nat) :
    (state n p m k).1.length = n+1 ∧ (state n p m k).2.toNat < 2^24 := by
  induction k with
  | zero => exact ⟨List.length_replicate, show (0#64).toNat < 2^24 by decide⟩
  | succ k ih =>
    rw [show state n p m (k+1) = step n p m k (state n p m k) from rfl]
    dsimp only [step, put]
    rw [List.length_set]
    exact ⟨ih.1, (multiply_bounds (at1 p (source n k)) m _ hm ih.2).2.2.2.2⟩

/-- The result reads acc[1..3] or acc[1..4]. All of these have already
been written before the separate store to acc[0]. -/
theorem output_reads (hn : n ≤ 5) (p : List W) (m : W) (hm : m.toNat < 2^24)
    (j : Nat) (first : 1 ≤ j) (last : j < n) :
    j < (product n p m).length ∧ Written (destination n) n j := by
  dsimp only [product, put]
  rw [List.length_set, (invariant (n := n) p m hm n).1, suffix_written hn (Nat.le_refl n)]
  omega

/-! ### The output fields and the replay's unsigned 128-bit observation -/

/-- All constant shift counts in the prefix and replay, grouped by the
width of the promoted left operand. The variable counts use `shift_guard`. -/
theorem fixed_shifts :
    (∀ s ∈ [31, 23, 5, 30], s < 32) ∧
    (∀ s ∈ [32, 34, 2], s < 64) ∧
    (∀ s ∈ [64, 126, 96, 32], s < 128) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro s hs <;> simp at hs <;> omega

def quadrant (a : W) : W := (a >>> 30) &&& 3#32

theorem quadrant_value (a : W) : (quadrant a).toNat = a.toNat / 2^30 := by
  have := a.isLt
  rw [quadrant, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (3#32).toNat = 2^2-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private def merge (a : W) (s : Nat) (b : BitVec 128) : BitVec 128 :=
  (BitVec.setWidth 128 a <<< s) ||| b

private theorem merge_value (a : W) (s : Nat) (b : BitVec 128)
    (hi : a.toNat*2^s < 2^128) (lo : b.toNat < 2^s) :
    (merge a s b).toNat = a.toNat*2^s + b.toNat := by
  have := a.isLt
  rw [merge, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hi,
    or_add lo (Nat.mul_mod_left _ _)]

/-- Two quadrant bits followed by the 64 fraction bits. -/
theorem output4 (a b c : W) :
    ((BitVec.setWidth 128 (quadrant a) <<< 64) |||
      BitVec.setWidth 128 (fraction a b c)).toNat =
      a.toNat*2^34 + b.toNat*4 + c.toNat/2^30 := by
  have qa := quadrant_value a
  have ha := a.isLt
  have hf := (fraction a b c).isLt
  let f := BitVec.setWidth 128 (fraction a b c)
  have ef : f.toNat = (fraction a b c).toNat := by
    dsimp only [f]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  change (merge (quadrant a) 64 f).toNat = _
  rw [merge_value (quadrant a) 64 f (by omega) (by omega), ef, fraction_spec, qa]
  omega

/-- Two quadrant bits followed by 126 fraction bits reconstruct the first
four words after the carry without loss. -/
theorem output5 (a b c d : W) :
    ((BitVec.setWidth 128 (quadrant a) <<< 126) |||
      (BitVec.setWidth 128 (a &&& 0x3fffffff#32) <<< 96) |||
      (BitVec.setWidth 128 b <<< 64) ||| (BitVec.setWidth 128 c <<< 32) |||
      BitVec.setWidth 128 d).toNat =
      a.toNat*2^96 + b.toNat*2^64 + c.toNat*2^32 + d.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have qa := quadrant_value a
  have fa : (a &&& 0x3fffffff#32).toNat = a.toNat % 2^30 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 30
  let x := BitVec.setWidth 128 d
  let y := merge c 32 x
  let z := merge b 64 y
  let w := merge (a &&& 0x3fffffff#32) 96 z
  have hx : x.toNat = d.toNat := by
    dsimp only [x]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hy : y.toNat = c.toNat*2^32 + x.toNat := merge_value c 32 x (by omega) (by omega)
  have hz : z.toNat = b.toNat*2^64 + y.toNat := merge_value b 64 y (by omega) (by omega)
  have hw : w.toNat = (a &&& 0x3fffffff#32).toNat*2^96 + z.toNat :=
    merge_value (a &&& 0x3fffffff#32) 96 z (by omega) (by omega)
  simp only [BitVec.or_assoc]
  change (merge (quadrant a) 126 w).toNat = _
  rw [merge_value (quadrant a) 126 w (by omega) (by omega), hw, hz, hy, hx, qa, fa]
  omega

end AsIfReal.ReductionBounds
