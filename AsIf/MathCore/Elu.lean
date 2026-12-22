import AsIf.MathCore.AlgTools
import AsIf.MathCore.Compare

/-! The three branches of `as_if_eluf_cr`. -/

namespace AsIf.Elu
open MathCore Real32 EFT EFT.Lane

theorem unfolded (x : W) : as_if_eluf_cr x =
    cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
      (cond (!(x &&& 0x80000000#32 != 0)) x (as_if_expm1f_cr x)) := rfl

theorem nan_test (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) := by
  rw [BitVec.ult, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_eluf_cr x = fadd x x := by
  rw [unfolded, nan_test, decide_eq_true h, cond_t]

/-- No sign bit: the input itself. -/
theorem of_pos {x : W} (h : x.toNat ≤ 0x7f800000) : as_if_eluf_cr x = x := by
  rw [unfolded, nan_test, decide_eq_false (by omega), cond_f, Alg.sign_test, decide_eq_false (by omega),
    Bool.not_false, cond_t]

/-- A sign bit: `expm1f`. -/
theorem of_neg {x : W} (h1 : 2^31 ≤ x.toNat) (h2 : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_eluf_cr x = as_if_expm1f_cr x := by
  rw [unfolded, nan_test, decide_eq_false (by omega), cond_f, Alg.sign_test, decide_eq_true h1,
    Bool.not_true, cond_f]

end AsIf.Elu
