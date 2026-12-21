import AsIf.Optimizations.NVBlock
import AsIf.X86.ISA.Semantics

/-!
A packed NVFP4 dot for 16 rows sharing one activation block. Each row
occupies one 32-bit lane. Four unsigned-by-signed `dpbusdLane` updates
cover all 16 E2M1 pairs per row. Both zero encodings have integer value
zero. Unsigned E4M3FN block scale codes 0..126 include zero and subnormals.
The activation significand enters each unsigned byte. The weight
significand multiplies the signed result once.

`tile_exact` gives the signed coefficient and `tileShift_exact` gives the
joint shift. `tile_word` connects both to the modular block computation.
This models packed data and vector operations. It omits instruction
decoding, memory, tensor-wide scales, rounding and accumulation across
blocks.
-/

namespace AsIf.NVNibble

open X86 NVBlock FP8MXFP4
open X86.ISA (uByte32 sByte32 dpbusdLane ZVal)

/-- Little-endian byte order within a 32-bit lane. -/
def pack4 (f : Fin 4 → Byte) : DWord :=
  BitVec.ofNat 32 ((f 0).toNat + 256 * (f 1).toNat +
    65536 * (f 2).toNat + 16777216 * (f 3).toNat)

def byteAt (v : DWord) (j : Fin 4) := v.extractLsb' (8 * j.val) 8

private theorem byte_pack4 (f : Fin 4 → Byte) (j : Fin 4) :
    byteAt (pack4 f) j = f j := by
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  apply BitVec.eq_of_toNat_eq
  rw [byteAt, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    pack4, BitVec.toNat_ofNat]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one,
    show (2 : Fin 4).val = 2 by rfl, show (3 : Fin 4).val = 3 by rfl] <;> omega

private theorem uByte_eq (v : DWord) (j : Fin 4) :
    uByte32 v j.val = ((byteAt v j).toNat : Int) := by
  rw [byteAt, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rfl

private theorem sByte_eq (v : DWord) (j : Fin 4) :
    sByte32 v j.val = (byteAt v j).toInt := by
  rw [BitVec.toInt_eq_toNat_cond, byteAt, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  unfold sByte32
  dsimp only
  split <;> split <;> omega

/-- Logical shift by four, independently on each 16-bit half. -/
def psrlw4 (v : DWord) : DWord :=
  (v.extractLsb' 16 16 >>> 4) ++ (v.extractLsb' 0 16 >>> 4)

/-- Masking after the word shift discards any bits from the next byte. -/
theorem psrlw4_mask (v : DWord) (j : Fin 4) :
    (byteAt (psrlw4 v) j &&& (15 : Byte)) = byteAt v j >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (15 : Byte).getLsbD i = decide (i < 4) := by
    have h : ∀ k : Fin 8, (15#8).getLsbD k.val = decide (k.val < 4) := by decide
    exact h ⟨i, hi⟩
  simp only [byteAt, psrlw4, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rw [mask]
  by_cases lo : i < 4
  · have lim : 4 + i < 8 := by omega
    split
    · have h : 8 * j.val + (4 + i) < 16 := by omega
      have eq : 4 + (8 * j.val + i) = 8 * j.val + (4 + i) := by omega
      simp [lo, lim, h, eq]
    · have h : 4 + (8 * j.val + i - 16) < 16 := by omega
      have eq : 16 + (4 + (8 * j.val + i - 16)) = 8 * j.val + (4 + i) := by omega
      simp [lo, lim, h, eq]
  · simp [lo, show ¬ 4 + i < 8 by omega]

/-- Bitwise VPTERNLOGD truth-table indices, with the first input as bit 2. -/
def ternary (imm : Byte) (x y z : DWord) : DWord :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 32 => imm.getLsbD
    (4 * (x.getLsbD i.val).toNat + 2 * (y.getLsbD i.val).toNat +
      (z.getLsbD i.val).toNat))).cast List.length_ofFn

/-- The operand order is raw weight, mask, activation sign. -/
theorem ternary6a (x y z : DWord) : ternary 0x6a x y z = (x &&& y) ^^^ z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ternary, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    BitVec.getLsbD_xor, BitVec.getLsbD_and]
  simp only [List.getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide

/-- One 128-bit table, repeated in every shuffle lane. Least significant
byte first, the entries are 0, 1, 2, 3, 4, 6, 8, 12 and their negatives. -/
def table : BitVec 128 := 0xf4f8fafcfdfeff000c08060403020100

/-- One VPSHUFB output byte, including the zeroing bit. -/
def shuffleByte (ctrl : Byte) : Byte :=
  if ctrl.msb then 0 else table.extractLsb' (8 * (ctrl &&& 15).toNat) 8

def shuffle (ctrl : DWord) : DWord := pack4 fun j => shuffleByte (byteAt ctrl j)

def signByte (a : Nibble) : Byte := BitVec.ofNat 8 a.val &&& 8

def activationByte (s : Scale) (a : Nibble) : Byte :=
  BitVec.ofNat 8 (mxfp4Int2 a.val).natAbs * BitVec.ofNat 8 (mant s)

theorem activation_exact (s : Scale) (a : Nibble) :
    (activationByte s a).toNat = (mxfp4Int2 a.val).natAbs * mant s ∧
    (activationByte s a).toNat ≤ 180 := by
  have bound := mxfp4_int2_bound a.val
  have mag : (mxfp4Int2 a.val).natAbs ≤ 12 := by omega
  have mantissa := mant_bound s
  have prod := Nat.mul_le_mul mag mantissa
  rw [activationByte, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show (mxfp4Int2 a.val).natAbs < 2^8 by omega),
    Nat.mod_eq_of_lt (show mant s < 2^8 by omega)]
  omega

/-- Even when the activation is zero, the selected byte decodes precisely
the modified weight nibble. Control bit 7 is always clear. -/
theorem lookup_exact (w a : Nibble) :
    let ctrl := BitVec.ofNat 8 w.val ^^^ signByte a
    ctrl.toNat < 16 ∧ (shuffleByte ctrl).toInt = mxfp4Int2 ctrl.toNat := by
  decide +revert

/-- All 256 code pairs, including either sign of zero. -/
theorem signed_lookup (w a : Nibble) :
    ((mxfp4Int2 a.val).natAbs : Int) *
      (shuffleByte (BitVec.ofNat 8 w.val ^^^ signByte a)).toInt =
      mxfp4Int2 w.val * mxfp4Int2 a.val := by
  rw [(lookup_exact w a).2]
  decide +revert

/-- Group `g` feeds one dot-product instruction, with four byte positions. -/
def lane (b : Block) (g j : Fin 4) : Nibble × Nibble :=
  b.lanes[4 * g.val + j.val]'(by rw [b.width]; omega)

def packNibbles (lo hi : Nibble) : Byte :=
  BitVec.ofNat 8 lo.val ||| (BitVec.ofNat 8 hi.val <<< 4)

private theorem unpack (lo hi : Nibble) :
    (packNibbles lo hi &&& (15 : Byte)) = BitVec.ofNat 8 lo.val ∧
    (packNibbles lo hi >>> 4) = BitVec.ofNat 8 hi.val := by
  decide +revert

/-- The first word packs weights j and j+4 in byte j. The second packs
j+8 and j+12. The earlier group occupies the low nibble in both words. -/
def packedWeights (b : Block) (half : Fin 2) : DWord :=
  pack4 fun j =>
    packNibbles (lane b ⟨2 * half.val, by omega⟩ j).1
      (lane b ⟨2 * half.val + 1, by omega⟩ j).1

def source (b : Block) (g : Fin 4) : DWord :=
  let w := packedWeights b ⟨g.val / 2, by omega⟩
  if g.val % 2 = 0 then w else psrlw4 w

def magnitudes (b : Block) (g : Fin 4) : DWord :=
  pack4 fun j => activationByte b.activation (lane b g j).2

def signs (b : Block) (g : Fin 4) : DWord :=
  pack4 fun j => signByte (lane b g j).2

def controls (b : Block) (g : Fin 4) : DWord :=
  ternary 0x6a (source b g) 0x0f0f0f0f (signs b g)

theorem source_mask (b : Block) (g j : Fin 4) :
    (byteAt (source b g) j &&& (15 : Byte)) = BitVec.ofNat 8 (lane b g j).1.val := by
  unfold source
  dsimp only
  split
  · rw [packedWeights, byte_pack4, (unpack _ _).1]
    have eq : (⟨2 * (g.val / 2), by omega⟩ : Fin 4) = g := Fin.ext (by dsimp; omega)
    rw [eq]
  · rw [psrlw4_mask, packedWeights, byte_pack4, (unpack _ _).2]
    have eq : (⟨2 * (g.val / 2) + 1, by omega⟩ : Fin 4) = g := Fin.ext (by dsimp; omega)
    rw [eq]

theorem control_byte (b : Block) (g j : Fin 4) :
    byteAt (controls b g) j =
      BitVec.ofNat 8 (lane b g j).1.val ^^^ signByte (lane b g j).2 := by
  have mask : byteAt 0x0f0f0f0f j = 15 := by decide +revert
  rw [controls, ternary6a, byteAt, BitVec.extractLsb'_xor, BitVec.extractLsb'_and]
  change (byteAt (source b g) j &&& byteAt 0x0f0f0f0f j) ^^^ byteAt (signs b g) j = _
  rw [mask, source_mask, signs, byte_pack4]

def rawPair (b : Block) (g j : Fin 4) : Pair :=
  (mxfp4Int2 (lane b g j).1.val, mxfp4Int2 (lane b g j).2.val)

theorem product_exact (b : Block) (g j : Fin 4) :
    uByte32 (magnitudes b g) j.val * sByte32 (shuffle (controls b g)) j.val =
      (rawPair b g j).1 * (rawPair b g j).2 * (mant b.activation : Int) := by
  rw [uByte_eq, sByte_eq, magnitudes, shuffle, byte_pack4, byte_pack4,
    control_byte, (activation_exact _ _).1, Int.natCast_mul, Int.mul_right_comm,
    signed_lookup]
  rfl

/-- Four bytes become one signed 32-bit accumulator update. -/
def update (b : Block) (acc : DWord) (g : Fin 4) : DWord :=
  dpbusdLane acc (magnitudes b g) (shuffle (controls b g))

def groupRaw (b : Block) (g : Fin 4) := List.ofFn (rawPair b g)

theorem update_mod (b : Block) (acc : DWord) (g : Fin 4) :
    update b acc g =
      acc + BitVec.ofInt 32 (dot (groupRaw b g) * (mant b.activation : Int)) := by
  let p (j : Fin 4) :=
    uByte32 (magnitudes b g) j.val * sByte32 (shuffle (controls b g)) j.val
  have eq (j : Fin 4) : p j =
      (rawPair b g j).1 * (rawPair b g j).2 * (mant b.activation : Int) :=
    product_exact b g j
  change acc + BitVec.ofInt 32 (p 0 + p 1 + p 2 + p 3) = _
  rw [eq, eq, eq, eq, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul]
  simp only [groupRaw, dot, products, List.ofFn_succ, List.ofFn_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, Int.add_assoc]
  rfl

/-- The sequence of paired inputs consumed by a list of groups. -/
def pairs (b : Block) (gs : List (Fin 4)) : List Pair := gs.flatMap (groupRaw b)

theorem pairs_all (b : Block) : pairs b [0, 1, 2, 3] = b.raw := by
  let f (i : Fin 16) := b.raw[i.val]'(by simp [Block.raw, b.width])
  have eq : List.ofFn f = b.raw := by
    apply List.ext_getElem (by simp [Block.raw, b.width])
    intro i hi _
    rw [List.getElem_ofFn]
  rw [← eq]
  simp only [pairs, groupRaw, List.flatMap_cons, List.flatMap_nil, List.ofFn_succ,
    List.ofFn_zero, List.cons_append, List.nil_append]
  simp only [f, Block.raw, List.getElem_map, rawPair, lane]
  rfl

def accumulate (b : Block) (gs : List (Fin 4)) : DWord := gs.foldl (update b) 0

theorem accumulate_mod (b : Block) (gs : List (Fin 4)) :
    accumulate b gs = BitVec.ofInt 32 (dot (pairs b gs) * (mant b.activation : Int)) := by
  have aux (acc : DWord) : gs.foldl (update b) acc =
      acc + BitVec.ofInt 32 (dot (pairs b gs) * (mant b.activation : Int)) := by
    induction gs generalizing acc with
    | nil => simp [pairs, dot, products]
    | cons g gs ih =>
      have eq : pairs b (g :: gs) = groupRaw b g ++ pairs b gs := List.flatMap_cons
      rw [List.foldl_cons, ih, update_mod, eq, dot_append,
        Int.add_mul, BitVec.ofInt_add, BitVec.add_assoc]
  rw [accumulate, aux]
  exact BitVec.zero_add _

private theorem rawPair_bound (b : Block) (g j : Fin 4) :
    (rawPair b g j).1.natAbs ≤ 12 ∧ (rawPair b g j).2.natAbs ≤ 12 := by
  have := mxfp4_int2_bound (lane b g j).1.val
  have := mxfp4_int2_bound (lane b g j).2.val
  dsimp only [rawPair]
  omega

theorem product_bound (b : Block) (g j : Fin 4) :
    (uByte32 (magnitudes b g) j.val * sByte32 (shuffle (controls b g)) j.val).natAbs ≤
      2160 := by
  obtain ⟨w, a⟩ := rawPair_bound b g j
  rw [product_exact, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul w a) (mant_bound _)

/-- At most 8640 per instruction, hence 34560 after all four. -/
theorem partial_bound (b : Block) (gs : List (Fin 4)) :
    (dot (pairs b gs) * (mant b.activation : Int)).natAbs ≤ gs.length * 8640 := by
  have len : (pairs b gs).length = gs.length * 4 := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      change (groupRaw b g ++ pairs b gs).length = (gs.length + 1) * 4
      rw [List.length_append, groupRaw, List.length_ofFn, ih]
      omega
  have bounds : ∀ p ∈ pairs b gs, p.1.natAbs ≤ 12 ∧ p.2.natAbs ≤ 12 := by
    intro p hp
    obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
    exact rawPair_bound b g j
  have cap := Nat.le_trans (dot_bound _) (budget_bound bounds)
  rw [len] at cap
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_trans (Nat.mul_le_mul cap (mant_bound _)) (by omega)

/-- No signed overflow at any prefix, in any order of up to four groups. -/
theorem accumulate_exact (b : Block) (gs : List (Fin 4)) (len : gs.length ≤ 4) :
    (accumulate b gs).toInt = dot (pairs b gs) * (mant b.activation : Int) := by
  have cap := partial_bound b gs
  rw [accumulate_mod]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

/-- The final signed multiply uses only the weight significand. -/
def coefficient (b : Block) : DWord :=
  accumulate b [0, 1, 2, 3] * BitVec.ofNat 32 (mant b.weight)

theorem coefficient_mod (b : Block) : coefficient b = BitVec.ofInt 32 b.coeff := by
  rw [coefficient, accumulate_mod, pairs_all, ← BitVec.ofInt_natCast,
    ← BitVec.ofInt_mul, Int.mul_right_comm]
  rfl

theorem coefficient_exact (b : Block) : (coefficient b).toInt = b.coeff := by
  have cap := b.coeff_bound
  rw [coefficient_mod]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

/-- Sign extension and the existing shift give the same modular block word
at every width. The shift can overflow a narrow word. -/
theorem word_eq (bits d k : Nat) (b : Block) :
    (coefficient b).signExtend bits <<< ((shift b.weight - d) + (shift b.activation - k)) =
      b.word bits d k := by
  rw [BitVec.signExtend, coefficient_exact, Block.coeff, Block.word, wordDot_mod,
    BitVec.ofInt_mul, BitVec.ofInt_mul]

/-! ## Sixteen weight rows sharing one activation block -/

/-- A VPSHUFB byte can select only from its own 16-byte quarter. -/
def shuffle512 (lut : BitVec 512) (ctrl : ZVal) : ZVal := fun i =>
  pack4 fun j =>
    let c := byteAt (ctrl i) j
    if c.msb then 0 else
      lut.extractLsb' (8 * (16 * (i.val / 4) + (c &&& 15).toNat)) 8

def table512 : BitVec 512 := table ++ table ++ table ++ table

theorem shuffle512_lane (ctrl : ZVal) (i : Fin 16) :
    shuffle512 table512 ctrl i = shuffle (ctrl i) := by
  have entry (q : Fin 4) (k : Fin 16) :
      table512.extractLsb' (8 * (16 * q.val + k.val)) 8 =
        table.extractLsb' (8 * k.val) 8 := by decide +revert
  have index (c : Byte) : (c &&& 15).toNat < 16 := by
    rw [BitVec.toNat_and]
    change c.toNat &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  apply congrArg pack4
  funext j
  dsimp only [shuffleByte]
  split
  · rfl
  · exact entry ⟨i.val / 4, by omega⟩ ⟨_, index _⟩

/-- The low nibble stores the significand. The high nibble stores the shift
relative to the scale grid, including for zero and subnormal scales. -/
def packScale (s : Scale) : Byte :=
  BitVec.ofNat 8 (mant s) ||| (BitVec.ofNat 8 (shift s) <<< 4)

theorem unpack_scale (s : Scale) :
    ((packScale s).zeroExtend 32 &&& (15 : DWord)) = BitVec.ofNat 32 (mant s) ∧
    ((packScale s).zeroExtend 32 >>> 4).toNat = shift s := by
  decide +revert

/-- One unpaired operand. Each row and the shared activation have their
own 16 codes and one finite scale. -/
structure Codes where
  code : Fin 16 → Nibble
  scale : Scale

def block (w a : Codes) : Block :=
  ⟨w.scale, a.scale, List.ofFn fun i => (w.code i, a.code i), List.length_ofFn⟩

def Codes.get (c : Codes) (g j : Fin 4) : Nibble :=
  c.code ⟨4 * g.val + j.val, by omega⟩

private theorem lane_block (w a : Codes) (g j : Fin 4) :
    lane (block w a) g j = (w.get g j, a.get g j) := by
  simp only [lane, block, List.getElem_ofFn]
  rfl

/-- Two ZMMs and 16 scale bytes. One 32-bit lane per row. -/
structure WeightTile where
  nibbles : Fin 2 → ZVal
  scales : Fin 16 → Byte

def packTile (w : Fin 16 → Codes) : WeightTile where
  nibbles := fun h i => pack4 fun j =>
    packNibbles ((w i).get ⟨2 * h.val, by omega⟩ j)
      ((w i).get ⟨2 * h.val + 1, by omega⟩ j)
  scales := fun i => packScale (w i).scale

structure Activation where
  magnitudes : Fin 4 → DWord
  signs : Fin 4 → DWord
  shiftCount : DWord

def prepare (a : Codes) : Activation where
  magnitudes := fun g => pack4 fun j => activationByte a.scale (a.get g j)
  signs := fun g => pack4 fun j => signByte (a.get g j)
  shiftCount := BitVec.ofNat 32 (shift a.scale)

def tileUpdate (w : WeightTile) (a : Activation) (acc : ZVal) (g : Fin 4) : ZVal :=
  let raw := w.nibbles ⟨g.val / 2, by omega⟩
  let ctrl := fun i => ternary 0x6a
    (if g.val % 2 = 0 then raw i else psrlw4 (raw i))
    0x0f0f0f0f (ZVal.broadcast32 (a.signs g) i)
  let weights := shuffle512 table512 ctrl
  fun i => dpbusdLane (acc i) (ZVal.broadcast32 (a.magnitudes g) i) (weights i)

theorem tileUpdate_lane (w : Fin 16 → Codes) (a : Codes) (acc : ZVal) (g : Fin 4)
    (i : Fin 16) :
    tileUpdate (packTile w) (prepare a) acc g i = update (block (w i) a) (acc i) g := by
  simp only [tileUpdate, shuffle512_lane, update, controls, source, packedWeights,
    magnitudes, signs, lane_block, packTile, prepare, ZVal.broadcast32]
  rfl

def tileAccumulate (w : WeightTile) (a : Activation) (gs : List (Fin 4)) : ZVal :=
  gs.foldl (tileUpdate w a) ZVal.zero

theorem tileAccumulate_lane (w : Fin 16 → Codes) (a : Codes) (gs : List (Fin 4))
    (i : Fin 16) :
    tileAccumulate (packTile w) (prepare a) gs i = accumulate (block (w i) a) gs := by
  have aux (acc : ZVal) : gs.foldl (tileUpdate (packTile w) (prepare a)) acc i =
      gs.foldl (update (block (w i) a)) (acc i) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih => rw [List.foldl_cons, List.foldl_cons, ih, tileUpdate_lane]
  exact aux ZVal.zero

/-- Each vector update from zero through the fourth reads back exactly.
The bound also covers repeated groups and any order. -/
theorem tile_partial (w : Fin 16 → Codes) (a : Codes) (i : Fin 16)
    (gs : List (Fin 4)) (len : gs.length ≤ 4) :
    let z := (tileAccumulate (packTile w) (prepare a) gs i).toInt
    z = dot (pairs (block (w i) a) gs) * (mant a.scale : Int) ∧ z.natAbs ≤ 34560 := by
  dsimp only
  rw [tileAccumulate_lane, accumulate_exact _ _ len]
  exact ⟨rfl, Nat.le_trans (partial_bound _ _) (by omega)⟩

def tileCoefficient (w : WeightTile) (a : Activation) : ZVal :=
  let acc := tileAccumulate w a [0, 1, 2, 3]
  fun i => acc i * ((w.scales i).zeroExtend 32 &&& (15 : DWord))

def tileShift (w : WeightTile) (a : Activation) : ZVal :=
  fun i => ((w.scales i).zeroExtend 32 >>> 4) + a.shiftCount

theorem tileCoefficient_lane (w : Fin 16 → Codes) (a : Codes) (i : Fin 16) :
    tileCoefficient (packTile w) (prepare a) i = coefficient (block (w i) a) := by
  rw [tileCoefficient]
  dsimp only
  rw [tileAccumulate_lane]
  simp only [packTile, (unpack_scale _).1]
  rfl

/-- All 16 signed results are exact before shifting. No relation between
different rows is needed. Only the activation is shared. -/
theorem tile_exact (w : Fin 16 → Codes) (a : Codes) (i : Fin 16) :
    (tileCoefficient (packTile w) (prepare a) i).toInt = (block (w i) a).coeff := by
  rw [tileCoefficient_lane, coefficient_exact]

theorem tileShift_exact (w : Fin 16 → Codes) (a : Codes) (i : Fin 16) :
    (tileShift (packTile w) (prepare a) i).toNat = shift (w i).scale + shift a.scale ∧
    (tileShift (packTile w) (prepare a) i).toNat ≤ 28 := by
  have cap : shift (w i).scale + shift a.scale ≤ 28 := (block (w i) a).shift_bound
  simp only [tileShift, packTile, prepare, BitVec.toNat_add, (unpack_scale _).2, BitVec.toNat_ofNat]
  omega

/-- Composes the packed coefficient and shift with the full-grid block
word. This is a bit-vector equality even when the selected width wraps. -/
theorem tile_word (bits : Nat) (w : Fin 16 → Codes) (a : Codes) (i : Fin 16) :
    (tileCoefficient (packTile w) (prepare a) i).signExtend bits <<<
      (tileShift (packTile w) (prepare a) i).toNat = (block (w i) a).word bits 0 0 := by
  rw [tileCoefficient_lane, (tileShift_exact _ _ _).1]
  exact word_eq bits 0 0 _

end AsIf.NVNibble
