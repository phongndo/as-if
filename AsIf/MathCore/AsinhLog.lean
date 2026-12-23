import AsIf.MathCore.LogfNear
import AsIf.MathCore.AsinCore

/-!
`asif_log_df`, the logarithm of a pair, for `asinhf`, `acoshf` and `atanhf`. After the reduction it is the
arithmetic of `logf`. Here are its parts, and a form that the kernel evaluates fast.
-/

namespace AsIf.Asinh
open MathCore EFT EFT.Lane Grid Alg
open AsIf.Logf (bodyC tailC)
open AsIf.Log2 (significand cellLo cellHi reciprocals)

set_option maxRecDepth 10000

/-! The parts of the C function. -/

def exponent (h : W) : W := (h >>> 23) - 127#32
def mantissa (h : W) : W := (h &&& 0x7fffff#32) ||| 0x3f800000#32

/-- The low word, divided by the power of two of the high word. -/
def lowOf (y : DF) : W :=
  cond (BitVec.slt 100#32 (exponent y.hi))
    (fmul (fmul y.lo ((127#32 - 100#32) <<< 23)) ((127#32 - (exponent y.hi - 100#32)) <<< 23))
    (cond (BitVec.slt (exponent y.hi) (-100#32))
      (fmul (fmul y.lo ((127#32 + 100#32) <<< 23)) ((127#32 - (exponent y.hi + 100#32)) <<< 23))
      (fmul y.lo ((127#32 - exponent y.hi) <<< 23)))

def cellIndex (h : W) : W := ((mantissa h - 0x3f800000#32) + 0x10000#32) >>> 17

def inverse (i : W) : W := cond (i == 64#32) 0x3f000000#32 (at1 ASIF_LOG2_INVC i)
def tableHi (i : W) : W := cond (i == 64#32) 0x3f800000#32 (at1 ASIF_LOG2_HI i)
def tableLo (i : W) : W := cond (i == 64#32) 0x00000000#32 (at1 ASIF_LOG2_LO i)

/-- The reduced argument `m*c - 1` for a pair `m`. -/
def reduced (m : DF) (c : W) : DF := asif_df_add_f (asif_df_mul_f m c) (fneg 0x3f800000#32)

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f in
theorem log_parts (y : DF) (x : W) : asif_log_df y x =
    tailC (bodyC (reduced ⟨mantissa y.hi, lowOf y⟩ (inverse (cellIndex y.hi))))
      ⟨tableHi (cellIndex y.hi), tableLo (cellIndex y.hi)⟩ (ofInt (exponent y.hi + x)) := by
  unfold asif_log_df lowOf inverse tableHi tableLo cellIndex exponent mantissa
  dsimp only
  generalize (y.hi >>> 23) - 127#32 = e
  generalize (y.hi &&& 0x7fffff#32) ||| 0x3f800000#32 = m
  generalize ((m - 0x3f800000#32) + 0x10000#32) >>> 17 = i
  cases BitVec.slt 100#32 e <;> cases BitVec.slt e (-100#32) <;> cases i == 64#32 <;> rfl

/-- The table with its last entry. -/
theorem entries : ∀ j < 65, inverse (BitVec.ofNat 32 j) = ASIF_LOG2_INVC.getD j 0 ∧
    tableHi (BitVec.ofNat 32 j) = ASIF_LOG2_HI.getD j 0 ∧
    tableLo (BitVec.ofNat 32 j) = ASIF_LOG2_LO.getD j 0 := by decide +kernel

/-- The fields of a normal positive word. -/
theorem fields {h : W} {e m : Nat} (code : h.toNat = (e+127)*2^23 + m) (m23 : m < 2^23) :
    exponent h = BitVec.ofNat 32 e ∧ mantissa h = significand m ∧
      cellIndex h = BitVec.ofNat 32 ((m+2^16)/2^17) := by
  have f : (h &&& 0x7fffff#32).toNat = m := by rw [frac_eq]; omega
  have man : mantissa h = significand m := by
    apply BitVec.eq_of_toNat_eq
    unfold mantissa significand
    rw [BitVec.or_comm, or_eq_add (k := 23) (by rw [f]; exact m23) (by decide), f, toNat_small (by omega)]
    exact (toNat_small (by omega)).symm
  refine ⟨?_, man, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    unfold exponent
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  · apply BitVec.eq_of_toNat_eq
    unfold cellIndex
    rw [man, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_sub,
      show (significand m).toNat = 0x3f800000+m from toNat_small (by omega), toNat_small (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega

/-- The exponent as a number. -/
theorem exponent_val {e k : Nat} (h : e + k ≤ 128) :
    finite (ofInt (BitVec.ofNat 32 e + BitVec.ofNat 32 k)) ∧
      val (ofInt (BitVec.ofNat 32 e + BitVec.ofNat 32 k)) = ((e+k : Nat) : Int)*2^149 := by
  have all : ∀ n < 129, finite (ofInt (BitVec.ofNat 32 n)) ∧ val (ofInt (BitVec.ofNat 32 n)) = (n : Int)*2^149 := by
    unfold finite; decide +kernel
  rw [← BitVec.ofNat_add]
  exact all _ (by omega)

/-- The center of a cell, with room for the low word. -/
theorem centers_room : ∀ j < 65,
    ((((2^23+cellLo j)*reciprocals.getD j 0 : Nat) : Int) - 2^31).natAbs ≤ 77*2^18 - 2^12 ∧
    ((((2^23+cellHi j)*reciprocals.getD j 0 : Nat) : Int) - 2^31).natAbs ≤ 77*2^18 - 2^12 := by decide +kernel

theorem near_center {m : Nat} (m23 : m < 2^23) :
    ((((2^23+m)*reciprocals.getD ((m+2^16)/2^17) 0 : Nat) : Int) - 2^31).natAbs ≤ 77*2^18 - 2^12 := by
  obtain ⟨a, b⟩ := centers_room ((m+2^16)/2^17) (by omega)
  have lo : cellLo ((m+2^16)/2^17) ≤ m := by unfold cellLo; omega
  have hi : m ≤ cellHi ((m+2^16)/2^17) := by unfold cellHi; omega
  generalize reciprocals.getD ((m+2^16)/2^17) 0 = I at *
  have a' := Nat.mul_le_mul_right I (show 2^23+cellLo ((m+2^16)/2^17) ≤ 2^23+m by omega)
  have b' := Nat.mul_le_mul_right I (show 2^23+m ≤ 2^23+cellHi ((m+2^16)/2^17) by omega)
  omega

/-! The fast form. -/

variable {α : Type}

noncomputable def bodyF (z : DF) (k : DF → α) : α :=
  fmaF z.hi 0x3de38e39#32 0xbe000000#32 fun p => fmaF z.hi p 0x3e124925#32 fun p =>
  fmaF z.hi p 0xbe2aaaab#32 fun p => mulF z.hi p fun p =>
  dfAddWordF ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ p fun p =>
  dfMulF p z fun p => dfAddF ⟨0xbe800000#32, 0x00000000#32⟩ p fun p =>
  dfMulF p z fun p => dfAddF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p fun p =>
  dfMulF p z fun p => dfAddF ⟨0xbf000000#32, 0x00000000#32⟩ p fun p =>
  dfMulF z z fun q => dfMulF p q fun p => dfAddF z p k

theorem bodyF_eq (z : DF) (k : DF → α) : bodyF z k = k (bodyC z) := by
  simp only [bodyF, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def tailF (p T : DF) (e : W) (k : DF → α) : α :=
  dfAddWordF T e fun s => dfMulF s ⟨0x3f317218#32, 0xb102e308#32⟩ fun q => dfAddF q p fun q =>
  mulF s.hi 0xa4ca86c4#32 fun c => dfAddWordF q c k

theorem tailF_eq (p T : DF) (e : W) (k : DF → α) : tailF p T e k = k (tailC p T e) := by
  simp only [tailF, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def logF (y : DF) (x : W) (k : DF → α) : α :=
  forceWord (lowOf y) fun l => forceWord (mantissa y.hi) fun h => forceWord (cellIndex y.hi) fun i =>
  forceWord (inverse i) fun c => forceWord (tableHi i) fun T => forceWord (tableLo i) fun U =>
  forceWord (ofInt (exponent y.hi + x)) fun e =>
  dfMulWordF ⟨h, l⟩ c fun z => dfAddWordF z (fneg 0x3f800000#32) fun z => bodyF z fun p => tailF p ⟨T, U⟩ e k

theorem logF_eq (y : DF) (x : W) (k : DF → α) : logF y x k = k (asif_log_df y x) := by
  simp only [logF, forceWord_eq, dfMulWordF_eq, dfAddWordF_eq, bodyF_eq, tailF_eq, log_parts]; rfl

/-- The square root of a pair. -/
noncomputable def rootF (z : DF) (k : DF → α) : α :=
  sqrtF z.hi fun h => negF h fun m => fmaF m h z.hi fun r => addF r z.lo fun r => mulF 0x40000000#32 h fun d =>
  divF r d fun l => twoSumF h l k

theorem rootF_eq (z : DF) (k : DF → α) : rootF z k = k (asif_sqrt_df2 z) := by
  simp only [rootF, sqrtF_eq, negF_eq, fmaF_eq, addF_eq, mulF_eq, divF_eq, twoSumF_eq]; rfl

end AsIf.Asinh
