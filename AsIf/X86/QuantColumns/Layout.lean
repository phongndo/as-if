import AsIf.X86.QuantColumns.Arith

/-!
The memory that the tiles of `kernels/x86_64/q4_columns.h` read, as blocks of `QuantDot`, and the
integer sums of one lane.

A packed block has 320 bytes for 16 rows. Four bytes of row `r` are at `64*g + 4*r` for each `g`
below 4, and its scale is at `256 + 4*r`. The low halves of the 16 bytes are the first 16 weights
plus 8, and the high halves are the others. An activation block has 40 bytes: the scale, the sum of
its bytes, and 32 signed bytes.

`parts_dot` and `start_value` say what eight `VPDPBUSD` and the start value `-8 * sum` give: the dot
product of the two blocks, if the stored sum is that of the 32 bytes. That is a hypothesis about the
caller.
-/

namespace AsIf.X86.QuantColumns

open AsIf.X86.ISA QuantDot QuantScale

/-! ## The blocks in memory -/

/-- Weight `k` of row `r` in the packed block at `p`. -/
def weight (m : Memory) (p r k : Nat) : Int :=
  let b := (m (p + 64*(k%16/4) + 4*r + k%4)).toNat
  ((if k < 16 then b % 16 else b / 16 : Nat) : Int) - 8

/-- Block `b` of row `r` in the packed panel at `p`. -/
def rowBlock (m : Memory) (p r b : Nat) : QBlock where
  scale := (readD m (p + 320*b + 256 + 4*r)).toNat
  quants := (List.range 32).map (weight m (p + 320*b) r)

/-- Byte `k` of the activation block at `x`. -/
def activation (m : Memory) (x k : Nat) : Int := (m (x + 8 + k)).toInt

/-- Activation block `b` of the vector at `x`. -/
def xBlock (m : Memory) (x b : Nat) : QBlock where
  scale := (readD m (x + 40*b)).toNat
  quants := (List.range 32).map (activation m (x + 40*b))

/-- The first `n` blocks. -/
def row (m : Memory) (p r n : Nat) : List QBlock := (List.range n).map (rowBlock m p r)
def vector (m : Memory) (x n : Nat) : List QBlock := (List.range n).map (xBlock m x)

/-- The block at `x` stores the sum of its 32 bytes. -/
def SumStored (m : Memory) (x : Nat) : Prop :=
  readD m (x + 4) = BitVec.ofInt 32 (intSum ((List.range 32).map (activation m x)))

/-- A packed weight is between -8 and 7. -/
theorem weight_range (m : Memory) (p r k : Nat) : -8 ≤ weight m p r k ∧ weight m p r k ≤ 7 := by
  unfold weight
  dsimp only
  have := (m (p + 64*(k%16/4) + 4*r + k%4)).isLt
  split <;> omega

theorem activation_range (m : Memory) (x k : Nat) :
    -128 ≤ activation m x k ∧ activation m x k ≤ 127 := by
  unfold activation
  have a := BitVec.le_toInt (m (x + 8 + k))
  have b := BitVec.toInt_lt (x := m (x + 8 + k))
  omega

/-! ## Bytes of a word -/

theorem readD_nat (m : Memory) (a : Nat) : (readD m a).toNat = (m a).toNat +
    256 * (m (a+1)).toNat + 65536 * (m (a+2)).toNat + 16777216 * (m (a+3)).toNat := by
  have h0 := (m a).isLt
  have h1 := (m (a+1)).isLt
  have h2 := (m (a+2)).isLt
  have h3 := (m (a+3)).isLt
  simp only [readD, readLE, BitVec.toNat_ofNat, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Byte `j` of a word in memory. -/
theorem readD_byte (m : Memory) (a : Nat) {j : Nat} (h : j < 4) :
    (readD m a).toNat / 2^(8*j) % 256 = (m (a+j)).toNat := by
  have h0 := (m a).isLt
  have h1 := (m (a+1)).isLt
  have h2 := (m (a+2)).isLt
  have h3 := (m (a+3)).isLt
  rw [readD_nat]
  match j, h with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [Nat.reduceMul, Nat.reducePow, Nat.add_zero, Nat.div_one]
    omega

theorem mask_byte {j : Nat} (h : j < 4) : 0x0f0f0f0f / 2^(8*j) % 256 = 2^4 - 1 := by
  match j, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide

theorem and_byte (x : DWord) {j : Nat} (h : j < 4) :
    uByte32 (x &&& 0x0f0f0f0f#32) j = ((x.toNat / 2^(8*j) % 16 : Nat) : Int) := by
  unfold uByte32
  rw [BitVec.toNat_and, show (0x0f0f0f0f#32).toNat = 0x0f0f0f0f from rfl, Nat.and_div_two_pow,
    show 256 = 2^8 from rfl, Nat.and_mod_two_pow, show 2^8 = 256 from rfl, mask_byte h,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The low half of byte `j`. -/
theorem low_byte (m : Memory) (a : Nat) {j : Nat} (h : j < 4) :
    uByte32 (readD m a &&& 0x0f0f0f0f#32) j = (((m (a+j)).toNat % 16 : Nat) : Int) := by
  rw [and_byte _ h, ← readD_byte m a h]
  omega

/-- The high half of byte `j`. -/
theorem high_byte (m : Memory) (a : Nat) {j : Nat} (h : j < 4) :
    uByte32 (readD m a >>> 4 &&& 0x0f0f0f0f#32) j = (((m (a+j)).toNat / 16 : Nat) : Int) := by
  rw [and_byte _ h, ← readD_byte m a h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  match j, h with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one]
    omega

theorem signed_byte (m : Memory) (a : Nat) {j : Nat} (h : j < 4) :
    sByte32 (readD m a) j = (m (a+j)).toInt := by
  unfold sByte32
  rw [readD_byte m a h, BitVec.toInt_eq_toNat_cond]
  dsimp only
  split <;> split <;> omega

/-! ## The sum of one lane -/

/-- What one `VPDPBUSD` adds for the word of weights `u` and the activations at `x`. -/
def part (u : DWord) (m : Memory) (x : Nat) : Int :=
  uByte32 u 0 * (m x).toInt + uByte32 u 1 * (m (x+1)).toInt + uByte32 u 2 * (m (x+2)).toInt +
    uByte32 u 3 * (m (x+3)).toInt

theorem dp_part (acc u : DWord) (m : Memory) (x : Nat) :
    dpbusdLane acc u (readD m x) = acc + BitVec.ofInt 32 (part u m x) := by
  unfold dpbusdLane part
  rw [signed_byte m x (j := 0) (by decide), signed_byte m x (j := 1) (by decide),
    signed_byte m x (j := 2) (by decide), signed_byte m x (j := 3) (by decide)]
  rfl

/-- The four words of weights of row `r`. -/
abbrev low (m : Memory) (p r g : Nat) : DWord := readD m (p + 64*g + 4*r) &&& 0x0f0f0f0f#32
abbrev high (m : Memory) (p r g : Nat) : DWord := readD m (p + 64*g + 4*r) >>> 4 &&& 0x0f0f0f0f#32

/-- All eight parts and the start value are the dot product. -/
theorem parts_dot (m : Memory) (p r x : Nat) :
    part (low m p r 0) m (x+8) + part (low m p r 1) m (x+12) + part (low m p r 2) m (x+16) +
      part (low m p r 3) m (x+20) + part (high m p r 0) m (x+24) + part (high m p r 1) m (x+28) +
      part (high m p r 2) m (x+32) + part (high m p r 3) m (x+36) -
      8 * intSum ((List.range 32).map (activation m x)) =
    intDot ((List.range 32).map (weight m p r)) ((List.range 32).map (activation m x)) := by
  have l32 : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
        24, 25, 26, 27, 28, 29, 30, 31] := by decide
  unfold part
  simp only [low_byte, high_byte, Nat.reduceLT, l32, List.map_cons, List.map_nil, intSum, intDot,
    weight, activation, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, ↓reduceIte, Nat.add_zero,
    Nat.add_assoc, Nat.reduceAdd, Int.sub_mul, Int.mul_add]
  omega

theorem shl3 (y : DWord) : y <<< 3 = y * 8#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul]
  rfl

/-- The start value `-(sum << 3)`. -/
theorem start_value {m : Memory} {x : Nat} (s : SumStored m x) :
    -(readD m (x+4) <<< 3) =
      BitVec.ofInt 32 (-8 * intSum ((List.range 32).map (activation m x))) := by
  rw [s, shl3, show (8#32 : DWord) = BitVec.ofInt 32 8 from rfl, ← BitVec.ofInt_mul,
    ← BitVec.ofInt_neg]
  congr 1
  omega

end AsIf.X86.QuantColumns
