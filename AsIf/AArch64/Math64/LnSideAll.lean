import AsIf.AArch64.Math64.Add
import AsIf.AArch64.Math64.Copy
import AsIf.AArch64.Math64.DivLimb
import AsIf.AArch64.Math64.Free
import AsIf.AArch64.Math64.Limbs
import AsIf.AArch64.Math64.LnSide
import AsIf.AArch64.Math64.LnSideAtanh
import AsIf.AArch64.Math64.LnSideSearch
import AsIf.AArch64.Math64.LnSideTry
import AsIf.AArch64.Math64.Mul
import AsIf.AArch64.Math64.MulLimb
import AsIf.AArch64.Math64.Shr
import AsIf.AArch64.Math64.Sub

/-!
The bytes of `asif_m64_ln_side` and of the functions behind it in the Mach-O image for Apple
silicon, put together: no theorem here has a hypothesis on another function of the image. `calloc`,
`free` and `abort` do what `Library` says, which is part of `HFn` and `Fn`.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

variable {E : Env} {Ab : State → Prop}

/-- **The machine code of `asif_m64_two_atanh` is right**, for a denominator that is not 0 and at
least 3 limbs. -/
theorem two_atanh : A64.HFn E Ab (TwoAtanh.callee Calls64.asif_m64_two_atanh) :=
  TwoAtanh.right fun d m => by
    simp only [TwoAtanh.callees, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact free
    · exact copy E Ab
    · exact mul_limb E Ab
    · exact div_limb
    · exact A64.HFn₀.fn (Add.transforms E Ab)
    · exact mul

/-- **The machine code of `asif_m64_ln_ratio` is right**, for `c` from 32 to 64. -/
theorem ln_ratio : A64.HFn E Ab (LnRatio.callee Calls64.asif_m64_ln_ratio) :=
  LnRatio.right two_atanh

/-- **The machine code of `asif_m64_ln_mantissa` is right**, for a mantissa of 58 bits. -/
theorem ln_mantissa : A64.HFn E Ab (LnMantissa.callee Calls64.asif_m64_ln_mantissa) :=
  LnMantissa.right fun d m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact ln_ratio
    · exact two_atanh

/-- **The machine code of `asif_m64_ln_term` is right**, for two totals that do not overlap. -/
theorem ln_term : A64.HFn E Ab (LnTerm.callee Calls64.asif_m64_ln_term) :=
  LnTerm.right fun d m => by
    simp only [LnTerm.callees, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact free
    · exact copy E Ab
    · exact mul_limb E Ab
    · exact shr E Ab
    · exact A64.HFn₀.fn (Add.transforms E Ab)

/-- **The machine code of `asif_m64_ln_try` is right**, for mantissas of 58 bits, or 0 for the
base, and from 7 limbs to `2^55`. -/
theorem ln_try : A64.HFn E Ab (LnTry.callee Calls64.asif_m64_ln_try) :=
  LnTry.right fun d m => by
    simp only [LnTry.callees, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact free
    · exact sub E Ab
    · exact ln_ratio
    · exact ln_mantissa
    · exact ln_term

/-- **The machine code of `asif_m64_ln_side` is right**: `ln_side` with its hypothesis proved. -/
theorem ln_search : A64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side) := ln_side ln_try

end AsIf.AArch64.Machine64
