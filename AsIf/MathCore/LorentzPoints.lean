import AsIf.MathCore.Lorentz

/-!
The branches of `as_if_lorentz_gammaf_cr`, and the entries of its table. The inputs that the sweeps
skip follow in separate modules.
-/

namespace AsIf.Lorentz
open Alg Grid EFT EFT.Lane MathCore

set_option Elab.async false

def hardWords : List W := ASIF_HARD_LORENTZ_GAMMA.map fun l => at1 l 0#32

/-- `1-a^2` as a product of two exact sums, and its inverse root before the last rounding. -/
def square (a : W) : DF :=
  asif_df_mul (asif_df_2sum 0x3f800000#32 (fneg a)) (asif_df_2sum 0x3f800000#32 a)
def main (x : W) : DF := asif_rsqrt_df_pos (square (x &&& 0x7fffffff#32))

theorem ordinary {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000)
    (soft : x ∉ hardWords) : as_if_lorentz_gammaf_cr x = fadd (main x).hi (main x).lo := by
  have none := table_none 8 soft (by decide +kernel)
  unfold as_if_lorentz_gammaf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, ult_mag_f (by simp; omega), cond_f,
    mag_beq_f (by simp; omega), cond_f, mag_ult_f (by simp; omega), cond_f, none]
  exact Bool.cond_self _ (fadd (main x).hi (main x).lo)

/-! The other branches. -/

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_lorentz_gammaf_cr x = fadd x x := by
  unfold as_if_lorentz_gammaf_cr
  dsimp only
  rw [ult_mag_t (by simp; omega), cond_t]

theorem of_above {x : W} (h : 0x3f800000 < x.toNat % 2^31) (n : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_lorentz_gammaf_cr x = 0x7fc00000#32 := by
  unfold as_if_lorentz_gammaf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, ult_mag_t (by simp; omega), cond_t]

theorem of_one : as_if_lorentz_gammaf_cr 0x3f800000#32 = 0x7f800000#32 ∧
    as_if_lorentz_gammaf_cr 0xbf800000#32 = 0x7f800000#32 := by decide +kernel

/-- Inputs so small that the result is 1. -/
theorem of_tiny {x : W} (hi : x.toNat % 2^31 < 0x39000000) :
    as_if_lorentz_gammaf_cr x = 0x3f800000#32 := by
  unfold as_if_lorentz_gammaf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, ult_mag_f (by simp; omega), cond_f,
    mag_beq_f (by simp; omega), cond_f, mag_ult_t (by simp; omega), cond_t]

/-! The same function, for the kernel. -/

noncomputable def mainF (x : W) : W :=
  forceWord (x &&& 0x7fffffff#32) fun a => negF a fun n => twoSumF 0x3f800000#32 n fun p =>
  twoSumF 0x3f800000#32 a fun q => dfMulF p q fun d => dfRsqrtF d fun r => addF r.hi r.lo fun w => w
noncomputable def fast (x : W) : W :=
  cond (hardWords.contains x) (as_if_lorentz_gammaf_cr x) (mainF x)

theorem fast_eq {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000) :
    fast x = as_if_lorentz_gammaf_cr x := by
  simp only [fast, mainF, forceWord_eq, addF_eq, twoSumF_eq, negF_eq, dfMulF_eq, dfRsqrtF_eq]
  cases c : hardWords.contains x with
  | true => rfl
  | false =>
    rw [cond_f, ordinary lo hi fun mem => by rw [List.contains_iff_mem.mpr mem] at c; cases c]
    rfl

/-- The table entries. -/
theorem entries_ok : hardWords.all (fun x => pointOk curve fast (decide (2^31 ≤ x.toNat)) false
    (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23)) = true := by decide +kernel

end AsIf.Lorentz
