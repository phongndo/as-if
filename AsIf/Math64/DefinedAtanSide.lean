import AsIf.Math64.DefinedTrigSide
import AsIf.Math64.Defined.AtanSide

/-! C defines every operation of `kernels/math64/atan_side.h`, for all arguments. -/

namespace AsIf.Math64.Defined

theorem atanpi_side_defined {n : Nat} (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W)
    (h1 : 1 ≤ n) (hn : n < 2^56) : asif_m64_atanpi_side_defined b kb a ka ym yk n = true := by
  unfold asif_m64_atanpi_side_defined
  defined

/-- **`asif_m64_atanpi_above` executes no undefined operation**, for all arguments. -/
theorem atanpi_above_defined (fuel : Nat) (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64)
    (yk : W) : asif_m64_atanpi_above_defined fuel b kb a ka ym yk = true :=
  doubling_defined fuel yk fun _ h1 hn => atanpi_side_defined b kb a ka ym yk h1 hn

end AsIf.Math64.Defined
