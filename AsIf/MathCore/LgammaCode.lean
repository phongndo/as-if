import AsIf.MathCore.LgammaRun
import AsIf.MathCore.Expm1Eval

/-! The branches of `as_if_lgammaf_cr`. -/

namespace AsIf.Lgamma
open MathCore EFT EFT.Lane Alg Grid

set_option Elab.async false
set_option maxRecDepth 100000

def hardWords : List W := ASIF_HARD_LGAMMA.map fun l => at1 l 0#32

noncomputable def isHard (x : W) : Bool := hardWords.any fun h => Nat.beq h.toNat x.toNat

theorem isHard_mem {x : W} (h : isHard x = true) : x ∈ hardWords := by
  obtain ⟨y, m, e⟩ := List.any_eq_true.mp h
  rw [← BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true e)]; exact m

def sum (r : DF) : W := fadd r.hi r.lo

/-- The function without the table and the special inputs. -/
def next (x : W) : W :=
  cond (decide (x.toNat < 2^31))
    (cond (BitVec.ule 0x7c44af8e#32 x) 0x7f800000#32
      <|
    cond ((x == 0x3f800000#32) || (x == 0x40000000#32)) 0x00000000#32 (sum (asif_lgamma_pos_df ⟨x, 0x00000000#32⟩)))
    <|
  cond (BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32)) 0x7f800000#32
    <|
  cond (BitVec.ule 0x3f800000#32 (x &&& 0x7fffffff#32) && feq (floorf x) x) 0x7f800000#32
    <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3f000000#32) (sum (small ⟨x, 0x00000000#32⟩ ⟨fneg x, 0x00000000#32⟩)) (sum (left x))

theorem top_test (x : W) : (x >>> 31 != 0) = decide (2^31 ≤ x.toNat) := by
  have := x.isLt
  have e : (x >>> 31).toNat = x.toNat/2^31 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : 2^31 ≤ x.toNat
  · rw [decide_eq_true h, bne_iff_ne]; intro z; rw [z] at e; simp at e; omega
  · rw [decide_eq_false h, bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [e]; simp; omega

theorem next_eq {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 < 0x7f800000) (soft : x ∉ hardWords) :
    as_if_lgammaf_cr x = next x := by
  have none := table_none 105 soft (by decide +kernel)
  unfold as_if_lgammaf_cr
  dsimp only
  rw [ule_mag_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f, none]
  refine (Bool.cond_self _ _).trans ?_
  have s : (!(x >>> 31 != 0)) = decide (x.toNat < 2^31) := by
    rw [top_test, ← decide_not]; exact decide_eq_decide.mpr (by omega)
  rw [s]
  unfold next left frac small sum minus
  dsimp only
  cases decide (x.toNat < 2^31)
  · cases BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) <;> cases BitVec.ule 0x3f800000#32 (x &&& 0x7fffffff#32) <;>
      cases feq (floorf x) x <;> simp only [Bool.cond_true, Bool.cond_false, Bool.and_false, Bool.and_true]
  · simp only [Bool.cond_true]

/-! The other inputs. -/

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_lgammaf_cr x = 0x7fc00000#32 := by
  unfold as_if_lgammaf_cr
  dsimp only
  rw [ule_mag_t (by simp; omega), cond_t, ult_mag_t (by simp; omega), cond_t]

theorem of_infinity {x : W} (h : x.toNat % 2^31 = 0x7f800000) : as_if_lgammaf_cr x = 0x7f800000#32 := by
  unfold as_if_lgammaf_cr
  dsimp only
  rw [ule_mag_t (by simp; omega), cond_t, ult_mag_f (by simp; omega), cond_f]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_lgammaf_cr x = 0x7f800000#32 := by
  unfold as_if_lgammaf_cr
  dsimp only
  rw [ule_mag_f (by simp; omega), cond_f, mag_beq_t (by simpa using h), cond_t]

theorem of_one : as_if_lgammaf_cr 0x3f800000#32 = 0x00000000#32 ∧ as_if_lgammaf_cr 0x40000000#32 = 0x00000000#32 := by decide +kernel

end AsIf.Lgamma
