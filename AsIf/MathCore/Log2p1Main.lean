import AsIf.MathCore.Log2p1Tiny
import AsIf.MathCore.Log2p1Runs
import AsIf.MathCore.Log2p1Input

/-! The branches of the C function `as_if_log2p1f_cr`, and its table of hard cases. -/

namespace AsIf.Log2p1
open MathCore EFT EFT.Lane Grid Alg LogTools Poly
open Erf (inside)
open Arc (lineFrom)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-- The result of an ordinary input: tiny, near 0, or `log2` of the pair `1 + x`. -/
def outcome (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x26000000#32) (tinyOf x) <|
  cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32) (smallRound x) (mainC x)

/-- The function with `o` for the result of an ordinary input. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (x &&& 0x7fffffff#32 == 0#32) x <|
  cond (BitVec.ult 0xbf800000#32 x) 0x7fc00000#32 <|
  cond (x == 0xbf800000#32) 0xff800000#32 <|
  cond (x == 0x7f800000#32) x <|
  cond ((((ASIF_BLOOM1_LOG2P1 >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_LOG2P1 >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG2P1 (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_LOG2P1 (BitVec.ofNat 32 k)) 1#32)) none) 41 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_log2p1f_cr x = body x (outcome x) := by
  unfold as_if_log2p1f_cr body outcome tinyOf Sincos.splitOf smallRound smallC mainC pairOf huge log2eDF
  rfl

theorem tests (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) ∧
    (x &&& 0x7fffffff#32 == 0#32) = decide (x.toNat % 2^31 = 0) ∧
    BitVec.ult 0xbf800000#32 x = decide (0xbf800000 < x.toNat) ∧
    (x == 0xbf800000#32) = decide (x.toNat = 0xbf800000) ∧
    (x == 0x7f800000#32) = decide (x.toNat = 0x7f800000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.ult, mag_eq]; rfl
  · rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← mag_eq]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  · rw [BitVec.ult]; rfl
  · rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  · rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_log2p1f_cr x = fadd x x := by
  rw [unfolded, body, (tests x).1, decide_eq_true h, cond_t]

/-- `±0` give themselves. -/
theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_log2p1f_cr x = x := by
  obtain ⟨c1, c2, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h, cond_t]

/-- `x < -1`, `-inf` included: the NaN `0x7fc00000`. -/
theorem of_below {x : W} (h1 : 0xbf800000 < x.toNat) (h2 : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_log2p1f_cr x = 0x7fc00000#32 := by
  obtain ⟨c1, c2, c3, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_true h1, cond_t]

theorem of_minus_one : as_if_log2p1f_cr 0xbf800000#32 = 0xff800000#32 := by decide +kernel

theorem of_infinity : as_if_log2p1f_cr 0x7f800000#32 = 0x7f800000#32 := by decide +kernel

/-- The branch for ordinary inputs, the table excluded. -/
theorem ordinary {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 < 0x7f800000) (h2 : x.toNat < 0xbf800000)
    (soft : x ∉ hardWords) : as_if_log2p1f_cr x = outcome x := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tests x
  have none := Alg.table_none (t := ASIF_HARD_LOG2P1) 41 soft (by decide +kernel)
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false h0, cond_f, c3,
    decide_eq_false (by omega), cond_f, c4, decide_eq_false (by omega), cond_f, c5, decide_eq_false (by omega), cond_f,
    none]
  exact Bool.cond_self _ (outcome x)

theorem outcome_tiny {x : W} (h : x.toNat % 2^31 < 0x26000000) : outcome x = tinyOf x := by
  unfold outcome; rw [BitVec.ult, mag_eq, decide_eq_true (by exact h), cond_t]

theorem outcome_small {x : W} (h1 : 0x26000000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 ≤ 0x3e000000) :
    outcome x = smallRound x := by
  unfold outcome
  rw [BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x26000000; omega), cond_f, BitVec.ule, mag_eq,
    decide_eq_true (by change _ ≤ 0x3e000000; omega), cond_t]

theorem outcome_main {x : W} (h : 0x3e000000 < x.toNat % 2^31) : outcome x = mainC x := by
  unfold outcome
  rw [BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x26000000; omega), cond_f, BitVec.ule, mag_eq,
    decide_eq_false (by change ¬ _ ≤ 0x3e000000; omega), cond_f]

/-! The table. -/

/-- The polynomial of the main branch for `x`, in units of `2^-448`. -/
noncomputable def mainTarget (x : W) : Int :=
  target (((hiOf x).toNat % 2^23 + 2^16)/2^17) ((hiOf x).toNat % 2^23)
    (val (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : Nat) : Int) - 127))))
    ((((hiOf x).toNat/2^23 : Nat) : Int) - 127)

/-- `±m/2^g` for a word with `2^-51 ≤ |x| < 1/8`: the scale `g`, the significand `m` and the sign. -/
def smallParts (x : W) : Nat × Nat × Bool :=
  (150 - x.toNat % 2^31 / 2^23, 2^23 + x.toNat % 2^23, decide (2^31 ≤ x.toNat))

/-- The result `y` has the sign `neg` and lies between the midpoints next to the polynomial, which is within
`2^(T-39-g)/2^T` of the function. -/
noncomputable def smallSide (g m : Nat) (neg : Bool) (y : W) : Bool :=
  (decide (2^31 ≤ y.toNat) == neg) &&
    inside (100+20*g) (eval (lineFrom g 20 (coeffs neg)) m) ((2^(100+20*g-39-g) : Nat) : Int) (y.toNat % 2^31)

/-- A table entry of the main branch passes the comparisons with its two midpoints; one near 0 lies between
the midpoints next to the polynomial. -/
noncomputable def entryOk (x : W) : Bool :=
  cond (inMainB x) (sideOk (mainTarget x) (as_if_log2p1f_cr x))
    (decide (0x26000000 ≤ x.toNat % 2^31 ∧ x.toNat % 2^31 < 0x3e000000) &&
      smallSide (smallParts x).1 (smallParts x).2.1 (smallParts x).2.2 (as_if_log2p1f_cr x))

theorem entries_ok : hardWords.all entryOk = true := by decide +kernel

end AsIf.Log2p1
