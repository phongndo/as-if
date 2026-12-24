import AsIf.AArch64.Math64.ExpLimbs
import AsIf.AArch64.Math64.Free
import AsIf.AArch64.Math64.HyperAbove
import AsIf.AArch64.Math64.HyperAll
import AsIf.AArch64.Math64.HyperSide
import AsIf.AArch64.Math64.Mul
import AsIf.AArch64.Math64.MulLimb
import AsIf.AArch64.Math64.Order
import AsIf.AArch64.Math64.Part
import AsIf.AArch64.Math64.Shr
import AsIf.AArch64.Math64.Whole

/-!
`asif_m64_hyper_side` and `asif_m64_hyper_above` in the AArch64 image with everything that they call,
and with them the slow path of `expm1`, `cosh`, `sinh` and `tanh`.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine

variable {E : Env} {Ab : State → Prop}

/-- **The machine code of `asif_m64_hyper_side` is right**, with everything that it calls. -/
theorem hyper_side_all : A64.HFn E Ab (HyperSide.callee Calls64.asif_m64_hyper_side) := by
  refine hyper_side fun d m => ?_
  simp only [HyperSide.callees, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact limbs
  · exact free
  · exact whole E Ab
  · exact shr E Ab
  · exact mul_limb E Ab
  · exact ln_split
  · exact exp_limbs
  · exact mul
  · exact part E Ab
  · exact LnTwoSum.add
  · exact order

theorem hyper_above_all : A64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above) :=
  hyper_above hyper_side_all

/-! The public functions. `Places` has the facts about the Lean sources that need the error bounds of
`real/`, here that the results of `cosh_dd`, `sinh_dd` and `tanh_dd` are finite. It is proved there
as `AsIfReal.Machine.places`. -/

theorem expm1_all : A64.Fn E Ab (Math64.unary as_if_expm1_cr Calls64.as_if_expm1_cr) :=
  expm1_cr hyper_above_all

theorem cosh_all (pl : Places) :
    A64.Fn E Ab (Math64.unary as_if_cosh_cr Calls64.as_if_cosh_cr) :=
  cosh_cr pl hyper_above_all

theorem sinh_all (pl : Places) :
    A64.Fn E Ab (Math64.unary as_if_sinh_cr Calls64.as_if_sinh_cr) :=
  sinh_cr pl hyper_above_all

theorem tanh_all (pl : Places) :
    A64.Fn E Ab (Math64.unary as_if_tanh_cr Calls64.as_if_tanh_cr) :=
  tanh_cr pl hyper_above_all

end AsIf.AArch64.Machine64
