import AsIf.MathCore.Elu

/-!
Wrong versions of `eluf`. Each has one branch changed and gives another word at an input of that
branch. At a finite input that is not a zero, only one word satisfies `eluf_correct`
(`AsIfReal.eluf_unique`), so the statement rejects a version that differs there.
-/

namespace AsIf.Elu
open MathCore Real32 EFT EFT.Lane

set_option maxRecDepth 100000

/-- The function with a parameter for each choice that the branches make. -/
def variant (nan : W) (keep : Bool → Bool) (below : W → W) (x : W) : W :=
  cond (BitVec.ult nan (x &&& 0x7fffffff#32)) (fadd x x)
    (cond (keep (x &&& 0x80000000#32 != 0)) x (below x))

theorem variant_accepts (x : W) : variant 0x7f800000#32 (!·) as_if_expm1f_cr x = as_if_eluf_cr x := rfl

/-- The branches the other way around: `e - 1` at 1 and `-1` at `-1`. -/
theorem sign_is_needed : as_if_eluf_cr 0x3f800000#32 = 0x3f800000#32 ∧
    variant 0x7f800000#32 id as_if_expm1f_cr 0x3f800000#32 = 0x3fdbf0a9#32 ∧
    as_if_eluf_cr 0xbf800000#32 = 0xbf21d2a7#32 ∧
    variant 0x7f800000#32 id as_if_expm1f_cr 0xbf800000#32 = 0xbf800000#32 := by decide +kernel

/-- Without the NaN test, a signaling NaN would come back unchanged instead of quiet. The result is
a NaN in both cases, and `eluf_special` claims no more than that. -/
theorem nan_test_quiets : as_if_eluf_cr 0x7f800001#32 = 0x7fc00000#32 ∧
    variant 0x7fffffff#32 (!·) as_if_expm1f_cr 0x7f800001#32 = 0x7f800001#32 := by decide +kernel

/-- One unit in the last place below zero. -/
theorem unit_is_noticed : as_if_eluf_cr 0xbf800000#32 ≠
    variant 0x7f800000#32 (!·) (fun x => as_if_expm1f_cr x + 1#32) 0xbf800000#32 := by decide +kernel

end AsIf.Elu
