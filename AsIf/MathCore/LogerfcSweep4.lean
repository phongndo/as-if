import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 4. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span53_clear_0 : span53.part (tinyAt false kappa 30 span53.n) 0 2 = true := by decide +kernel
theorem span53_clear_1 : span53.part (tinyAt false kappa 30 span53.n) 2 1 = true := by decide +kernel
theorem span53_clear : span53.part (tinyAt false kappa 30 span53.n) 0 span53.count = true :=
  Span.join span53_clear_0 span53_clear_1 rfl rfl
theorem span54_clear : span54.part (tinyAt false kappa 30 span54.n) 0 span54.count = true := by decide +kernel
theorem span55_clear : span55.part (tinyAt false kappa 30 span55.n) 0 span55.count = true := by decide +kernel
theorem span56_clear_0 : span56.part (tinyAt false kappa 29 span56.n) 0 2 = true := by decide +kernel
theorem span56_clear_1 : span56.part (tinyAt false kappa 29 span56.n) 2 2 = true := by decide +kernel
theorem span56_clear : span56.part (tinyAt false kappa 29 span56.n) 0 span56.count = true :=
  Span.join span56_clear_0 span56_clear_1 rfl rfl
theorem span57_clear_0 : span57.part (tinyAt false kappa 28 span57.n) 0 2 = true := by decide +kernel
theorem span57_clear_1 : span57.part (tinyAt false kappa 28 span57.n) 2 1 = true := by decide +kernel
theorem span57_clear : span57.part (tinyAt false kappa 28 span57.n) 0 span57.count = true :=
  Span.join span57_clear_0 span57_clear_1 rfl rfl
theorem span58_clear : span58.part (tinyAt false kappa 28 span58.n) 0 span58.count = true := by decide +kernel
theorem span59_clear_0 : span59.part (tinyAt false kappa 27 span59.n) 0 2 = true := by decide +kernel
theorem span59_clear_1 : span59.part (tinyAt false kappa 27 span59.n) 2 1 = true := by decide +kernel
theorem span59_clear : span59.part (tinyAt false kappa 27 span59.n) 0 span59.count = true :=
  Span.join span59_clear_0 span59_clear_1 rfl rfl
theorem span60_clear : span60.part (tinyAt false kappa 27 span60.n) 0 span60.count = true := by decide +kernel
theorem span61_clear : span61.part (tinyAt false kappa 27 span61.n) 0 span61.count = true := by decide +kernel
theorem span62_clear : span62.part (tinyAt false kappa 27 span62.n) 0 span62.count = true := by decide +kernel
theorem span63_clear : span63.part (tinyAt false kappa 27 span63.n) 0 span63.count = true := by decide +kernel
theorem span64_clear : span64.part (tinyAt false kappa 27 span64.n) 0 span64.count = true := by decide +kernel
theorem span65_clear : span65.part (fallAt 2 kappa span65.n 8) 0 span65.count = true := by decide +kernel
theorem span66_clear : span66.part (fallAt 2 kappa span66.n 8) 0 span66.count = true := by decide +kernel
theorem span67_clear : span67.part (fallAt 2 kappa span67.n 8) 0 span67.count = true := by decide +kernel
theorem span68_clear : span68.part (fallAt 2 kappa span68.n 8) 0 span68.count = true := by decide +kernel
theorem span69_clear : span69.part (fallAt 2 kappa span69.n 8) 0 span69.count = true := by decide +kernel
theorem span70_clear : span70.part (fallAt 2 kappa span70.n 8) 0 span70.count = true := by decide +kernel
theorem span71_clear : span71.part (fallAt 2 kappa span71.n 8) 0 span71.count = true := by decide +kernel
theorem span72_clear : span72.part (fallAt 2 kappa span72.n 8) 0 span72.count = true := by decide +kernel
theorem span73_clear : span73.part (fallAt 2 kappa span73.n 8) 0 span73.count = true := by decide +kernel
theorem span74_clear : span74.part (fallAt 2 kappa span74.n 8) 0 span74.count = true := by decide +kernel
theorem span75_clear : span75.part (fallAt 2 kappa span75.n 8) 0 span75.count = true := by decide +kernel
theorem span76_clear : span76.part (fallAt 2 kappa span76.n 8) 0 span76.count = true := by decide +kernel
theorem span77_clear : span77.part (fallAt 2 kappa span77.n 8) 0 span77.count = true := by decide +kernel
theorem span78_clear : span78.part (fallAt 2 kappa span78.n 8) 0 span78.count = true := by decide +kernel
theorem span79_clear : span79.part (fallAt 2 kappa span79.n 8) 0 span79.count = true := by decide +kernel
theorem span80_clear : span80.part (fallAt 2 kappa span80.n 8) 0 span80.count = true := by decide +kernel
theorem span81_clear : span81.part (fallAt 2 kappa span81.n 8) 0 span81.count = true := by decide +kernel
theorem span82_clear : span82.part (fallAt 2 kappa span82.n 8) 0 span82.count = true := by decide +kernel
theorem span83_clear : span83.part (fallAt 2 kappa span83.n 8) 0 span83.count = true := by decide +kernel
theorem span84_clear : span84.part (fallAt 2 kappa span84.n 8) 0 span84.count = true := by decide +kernel
theorem span85_clear : span85.part (fallAt 2 kappa span85.n 8) 0 span85.count = true := by decide +kernel
theorem span86_clear : span86.part (fallAt 2 kappa span86.n 8) 0 span86.count = true := by decide +kernel
theorem span87_clear : span87.part (fallAt 2 kappa span87.n 8) 0 span87.count = true := by decide +kernel
theorem span88_clear : span88.part (fallAt 2 kappa span88.n 8) 0 span88.count = true := by decide +kernel
theorem span89_clear : span89.part (fallAt 2 kappa span89.n 8) 0 span89.count = true := by decide +kernel
theorem span90_clear : span90.part (fallAt 2 kappa span90.n 8) 0 span90.count = true := by decide +kernel
theorem span91_clear : span91.part (fallAt 2 kappa span91.n 8) 0 span91.count = true := by decide +kernel
theorem span92_clear : span92.part (fallAt 2 kappa span92.n 8) 0 span92.count = true := by decide +kernel

end AsIf.Logerfc
