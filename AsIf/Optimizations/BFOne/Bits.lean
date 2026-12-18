import AsIf.Optimizations.BFOne.Float

/-!
Integer instructions after one ordinary binary32 FMA. `add` is the
widened BF16 addend, so its low 16 bits vanish. The unsigned comparison
uses all 32 bits; a large addend must never wrap into a small one.
-/

namespace AsIf.BFOne
open Grid Fused X86

def small (add x : DWord) : Bool :=
  let c := add &&& 0x7fffffff
  c != 0 && decide (c + 0x08000000 ≤ (x &&& 0x7fffffff))

def bit (add x : DWord) : DWord :=
  if small add x then (BitVec.ofBool (decide ((x ^^^ add) < 0x80000000))).setWidth 32
  else (x >>> 16) &&& 1

def bits (add x : DWord) : Word :=
  let y := if 0x7f800000 < (x &&& 0x7fffffff) then (x >>> 16) ||| 64
           else (x + 32767 + bit add x) >>> 16
  y.setWidth 16

private theorem abs_eq (x : DWord) :
    (x &&& 0x7fffffff).toNat = x.toNat % 0x80000000 :=
  Nat.and_two_pow_sub_one_eq_mod x.toNat 31

theorem small_iff (c : Word) (x : DWord) :
    small (Odd.shiftIn c) x = true ↔ Far (x.toNat % 0x80000000 / 65536) (c.toNat % 32768) := by
  have eq : ((Odd.shiftIn c &&& 0x7fffffff) + 0x08000000).toNat =
      (Odd.shiftIn c &&& 0x7fffffff).toNat + 0x08000000 :=
    BitVec.toNat_add_of_lt (by rw [abs_eq]; change _ + 0x08000000 < 0x100000000; omega)
  simp only [small, Bool.and_eq_true, bne_iff_ne, ne_eq, BitVec.toNat_eq,
    decide_eq_true_eq, BitVec.le_def, eq, abs_eq, Odd.shiftIn_nat, Far]
  change 65536 * c.toNat % 0x80000000 ≠ 0 ∧ _ ↔ _
  omega

private theorem same_sign (c : Word) (x : DWord) :
    decide ((x ^^^ Odd.shiftIn c) < 0x80000000) =
      (decide (0x80000000 ≤ x.toNat) == decide (32768 ≤ c.toNat)) := by
  have cx : c.toNat < 65536 := c.isLt
  have xx : x.toNat < 4294967296 := x.isLt
  have rel : (x ^^^ Odd.shiftIn c).toNat / 0x80000000 =
      x.toNat / 0x80000000 ^^^ c.toNat/32768 := by
    rw [BitVec.toNat_xor, Odd.shiftIn_nat, show 0x80000000 = 2^31 by rfl, Nat.xor_div_two_pow,
      show 65536 * c.toNat / 2^31 = c.toNat/32768 by omega]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, BitVec.lt_def, beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq,
    decide_eq_true_eq]
  change _ < 2147483648 ↔ _
  rcases show x.toNat/0x80000000 = 0 ∨ x.toNat/0x80000000 = 1 by omega with hx|hx <;>
    rcases show c.toNat/32768 = 0 ∨ c.toNat/32768 = 1 by omega with hc|hc <;>
    rw [hx,hc] at rel <;> simp only [Nat.xor_zero, Nat.zero_xor, Nat.xor_self] at rel <;> omega

theorem bit_eq (c : Word) (x : DWord) :
    (bit (Odd.shiftIn c) x).toNat = bump (x.toNat%0x80000000/65536) (c.toNat%32768)
      (decide (0x80000000 ≤ x.toNat) == decide (32768 ≤ c.toNat)) := by
  simp only [bit, small_iff, bump]
  split
  · rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofBool, same_sign]
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change x.toNat / 65536 &&& 1 = _
    rw [Nat.and_one_is_mod]
    omega

theorem bits_eq (c : Word) (x : DWord) :
    (bits (Odd.shiftIn c) x).toNat = narrow c.toNat x.toNat := by
  have hx : x.toNat < 4294967296 := x.isLt
  rw [bits, narrow]
  simp only [BitVec.lt_def, abs_eq, show (0x7f800000 : DWord).toNat = 0x7f800000 by rfl]
  split
  · have bound : x.toNat/65536 ||| 64 < 65536 :=
      Nat.or_lt_two_pow (n := 16) (by omega) (by decide)
    rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt bound
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_add, BitVec.toNat_add, bit_eq]
    have h := bump_bound (x.toNat%0x80000000/65536) (c.toNat%32768)
      (decide (0x80000000 ≤ x.toNat) == decide (32768 ≤ c.toNat))
    simp only [Format.pack, reduce, decide_eq_true_eq,
      show Format.bfloat16.sign = 0x8000 by rfl, show (32767 : DWord).toNat = 32767 by rfl]
    split <;> omega

def lane (n : DWord) (a b c : Word) : Word := bits (Odd.shiftIn c) (rn n a b c)

/-- All BF16 words, gradual underflow, nearest-even, including both
zero signs. For any binary32 NaN output, quiet and keep its top payload. -/
theorem lane_correct {n : DWord} (hn : Odd.wideNaN n) (a b c : Word) :
    0x7fc0 ≤ BF16.spec n % 32768 ∧
    (lane n a b c).toNat =
      fma .bfloat16 .nearest (BF16.spec n) (read .bfloat16 a.toNat)
        (read .bfloat16 b.toNat) (read .bfloat16 c.toNat) := by
  constructor
  · rw [BF16.nan n hn]; omega
  · rw [lane, bits_eq, correct hn]

end AsIf.BFOne
