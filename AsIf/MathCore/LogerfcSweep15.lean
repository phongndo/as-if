import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 15. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span286_clear_0 : span286.part (tinyAt true kappa 34 span286.n) 0 2 = true := by decide +kernel
theorem span286_clear_1 : span286.part (tinyAt true kappa 34 span286.n) 2 1 = true := by decide +kernel
theorem span286_clear : span286.part (tinyAt true kappa 34 span286.n) 0 span286.count = true :=
  Span.join span286_clear_0 span286_clear_1 rfl rfl
theorem span287_clear : span287.part (tinyAt true kappa 34 span287.n) 0 span287.count = true := by decide +kernel
theorem span288_clear : span288.part (tinyAt true kappa 34 span288.n) 0 span288.count = true := by decide +kernel
theorem span289_clear : span289.part (tinyAt true kappa 34 span289.n) 0 span289.count = true := by decide +kernel
theorem span290_clear_0 : span290.part (tinyAt true kappa 33 span290.n) 0 2 = true := by decide +kernel
theorem span290_clear_1 : span290.part (tinyAt true kappa 33 span290.n) 2 2 = true := by decide +kernel
theorem span290_clear : span290.part (tinyAt true kappa 33 span290.n) 0 span290.count = true :=
  Span.join span290_clear_0 span290_clear_1 rfl rfl
theorem span291_clear_0 : span291.part (tinyAt true kappa 32 span291.n) 0 2 = true := by decide +kernel
theorem span291_clear_1 : span291.part (tinyAt true kappa 32 span291.n) 2 1 = true := by decide +kernel
theorem span291_clear : span291.part (tinyAt true kappa 32 span291.n) 0 span291.count = true :=
  Span.join span291_clear_0 span291_clear_1 rfl rfl
theorem span292_clear : span292.part (tinyAt true kappa 32 span292.n) 0 span292.count = true := by decide +kernel
theorem span293_clear_0 : span293.part (tinyAt true kappa 31 span293.n) 0 2 = true := by decide +kernel
theorem span293_clear_1 : span293.part (tinyAt true kappa 31 span293.n) 2 1 = true := by decide +kernel
theorem span293_clear : span293.part (tinyAt true kappa 31 span293.n) 0 span293.count = true :=
  Span.join span293_clear_0 span293_clear_1 rfl rfl
theorem span294_clear : span294.part (tinyAt true kappa 31 span294.n) 0 span294.count = true := by decide +kernel
theorem span295_clear_0 : span295.part (tinyAt true kappa 30 span295.n) 0 2 = true := by decide +kernel
theorem span295_clear_1 : span295.part (tinyAt true kappa 30 span295.n) 2 1 = true := by decide +kernel
theorem span295_clear : span295.part (tinyAt true kappa 30 span295.n) 0 span295.count = true :=
  Span.join span295_clear_0 span295_clear_1 rfl rfl
theorem span296_clear : span296.part (tinyAt true kappa 30 span296.n) 0 span296.count = true := by decide +kernel
theorem span297_clear_0 : span297.part (tinyAt true kappa 29 span297.n) 0 2 = true := by decide +kernel
theorem span297_clear_1 : span297.part (tinyAt true kappa 29 span297.n) 2 1 = true := by decide +kernel
theorem span297_clear : span297.part (tinyAt true kappa 29 span297.n) 0 span297.count = true :=
  Span.join span297_clear_0 span297_clear_1 rfl rfl
theorem span298_clear : span298.part (tinyAt true kappa 29 span298.n) 0 span298.count = true := by decide +kernel
theorem span299_clear_0 : span299.part (tinyAt true kappa 28 span299.n) 0 2 = true := by decide +kernel
theorem span299_clear_1 : span299.part (tinyAt true kappa 28 span299.n) 2 1 = true := by decide +kernel
theorem span299_clear : span299.part (tinyAt true kappa 28 span299.n) 0 span299.count = true :=
  Span.join span299_clear_0 span299_clear_1 rfl rfl
theorem span300_clear : span300.part (tinyAt true kappa 28 span300.n) 0 span300.count = true := by decide +kernel
theorem span301_clear : span301.part (tinyAt true kappa 28 span301.n) 0 span301.count = true := by decide +kernel
theorem span302_clear : span302.part (tinyAt true kappa 28 span302.n) 0 span302.count = true := by decide +kernel
theorem span303_clear_0 : span303.part (tinyAt true kappa 27 span303.n) 0 2 = true := by decide +kernel
theorem span303_clear_1 : span303.part (tinyAt true kappa 27 span303.n) 2 1 = true := by decide +kernel
theorem span303_clear : span303.part (tinyAt true kappa 27 span303.n) 0 span303.count = true :=
  Span.join span303_clear_0 span303_clear_1 rfl rfl
theorem span304_clear : span304.part (tinyAt true kappa 27 span304.n) 0 span304.count = true := by decide +kernel
theorem span305_clear : span305.part (tinyAt true kappa 27 span305.n) 0 span305.count = true := by decide +kernel
theorem span306_clear : span306.part (tinyAt true kappa 27 span306.n) 0 span306.count = true := by decide +kernel
theorem span307_clear : span307.part (riseAt kappa span307.n 13) 0 span307.count = true := by decide +kernel
theorem span308_clear : span308.part (riseAt kappa span308.n 13) 0 span308.count = true := by decide +kernel
theorem span309_clear : span309.part (riseAt kappa span309.n 13) 0 span309.count = true := by decide +kernel
theorem span310_clear : span310.part (riseAt kappa span310.n 13) 0 span310.count = true := by decide +kernel
theorem span311_clear : span311.part (riseAt kappa span311.n 13) 0 span311.count = true := by decide +kernel
theorem span312_clear : span312.part (riseAt kappa span312.n 13) 0 span312.count = true := by decide +kernel
theorem span313_clear : span313.part (riseAt kappa span313.n 13) 0 span313.count = true := by decide +kernel
theorem span314_clear : span314.part (riseAt kappa span314.n 13) 0 span314.count = true := by decide +kernel
theorem span315_clear : span315.part (riseAt kappa span315.n 13) 0 span315.count = true := by decide +kernel
theorem span316_clear : span316.part (riseAt kappa span316.n 13) 0 span316.count = true := by decide +kernel
theorem span317_clear : span317.part (riseAt kappa span317.n 13) 0 span317.count = true := by decide +kernel

end AsIf.Logerfc
