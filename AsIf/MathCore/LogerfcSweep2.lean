import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 2. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span11_clear_0 : span11.part (tinyAt false kappa 52 span11.n) 0 2 = true := by decide +kernel
theorem span11_clear_1 : span11.part (tinyAt false kappa 52 span11.n) 2 2 = true := by decide +kernel
theorem span11_clear : span11.part (tinyAt false kappa 52 span11.n) 0 span11.count = true :=
  Span.join span11_clear_0 span11_clear_1 rfl rfl
theorem span12_clear_0 : span12.part (tinyAt false kappa 51 span12.n) 0 2 = true := by decide +kernel
theorem span12_clear_1 : span12.part (tinyAt false kappa 51 span12.n) 2 2 = true := by decide +kernel
theorem span12_clear : span12.part (tinyAt false kappa 51 span12.n) 0 span12.count = true :=
  Span.join span12_clear_0 span12_clear_1 rfl rfl
theorem span13_clear_0 : span13.part (tinyAt false kappa 50 span13.n) 0 2 = true := by decide +kernel
theorem span13_clear_1 : span13.part (tinyAt false kappa 50 span13.n) 2 2 = true := by decide +kernel
theorem span13_clear : span13.part (tinyAt false kappa 50 span13.n) 0 span13.count = true :=
  Span.join span13_clear_0 span13_clear_1 rfl rfl
theorem span14_clear_0 : span14.part (tinyAt false kappa 49 span14.n) 0 2 = true := by decide +kernel
theorem span14_clear_1 : span14.part (tinyAt false kappa 49 span14.n) 2 2 = true := by decide +kernel
theorem span14_clear : span14.part (tinyAt false kappa 49 span14.n) 0 span14.count = true :=
  Span.join span14_clear_0 span14_clear_1 rfl rfl
theorem span15_clear_0 : span15.part (tinyAt false kappa 48 span15.n) 0 2 = true := by decide +kernel
theorem span15_clear_1 : span15.part (tinyAt false kappa 48 span15.n) 2 2 = true := by decide +kernel
theorem span15_clear : span15.part (tinyAt false kappa 48 span15.n) 0 span15.count = true :=
  Span.join span15_clear_0 span15_clear_1 rfl rfl
theorem span16_clear_0 : span16.part (tinyAt false kappa 47 span16.n) 0 2 = true := by decide +kernel
theorem span16_clear_1 : span16.part (tinyAt false kappa 47 span16.n) 2 2 = true := by decide +kernel
theorem span16_clear : span16.part (tinyAt false kappa 47 span16.n) 0 span16.count = true :=
  Span.join span16_clear_0 span16_clear_1 rfl rfl
theorem span17_clear_0 : span17.part (tinyAt false kappa 46 span17.n) 0 2 = true := by decide +kernel
theorem span17_clear_1 : span17.part (tinyAt false kappa 46 span17.n) 2 2 = true := by decide +kernel
theorem span17_clear : span17.part (tinyAt false kappa 46 span17.n) 0 span17.count = true :=
  Span.join span17_clear_0 span17_clear_1 rfl rfl
theorem span18_clear_0 : span18.part (tinyAt false kappa 45 span18.n) 0 2 = true := by decide +kernel
theorem span18_clear_1 : span18.part (tinyAt false kappa 45 span18.n) 2 2 = true := by decide +kernel
theorem span18_clear : span18.part (tinyAt false kappa 45 span18.n) 0 span18.count = true :=
  Span.join span18_clear_0 span18_clear_1 rfl rfl
theorem span19_clear_0 : span19.part (tinyAt false kappa 44 span19.n) 0 2 = true := by decide +kernel
theorem span19_clear_1 : span19.part (tinyAt false kappa 44 span19.n) 2 1 = true := by decide +kernel
theorem span19_clear : span19.part (tinyAt false kappa 44 span19.n) 0 span19.count = true :=
  Span.join span19_clear_0 span19_clear_1 rfl rfl
theorem span20_clear : span20.part (tinyAt false kappa 44 span20.n) 0 span20.count = true := by decide +kernel
theorem span21_clear : span21.part (tinyAt false kappa 44 span21.n) 0 span21.count = true := by decide +kernel
theorem span22_clear : span22.part (tinyAt false kappa 44 span22.n) 0 span22.count = true := by decide +kernel
theorem span23_clear_0 : span23.part (tinyAt false kappa 43 span23.n) 0 2 = true := by decide +kernel
theorem span23_clear_1 : span23.part (tinyAt false kappa 43 span23.n) 2 2 = true := by decide +kernel
theorem span23_clear : span23.part (tinyAt false kappa 43 span23.n) 0 span23.count = true :=
  Span.join span23_clear_0 span23_clear_1 rfl rfl
theorem span24_clear_0 : span24.part (tinyAt false kappa 42 span24.n) 0 2 = true := by decide +kernel
theorem span24_clear_1 : span24.part (tinyAt false kappa 42 span24.n) 2 1 = true := by decide +kernel
theorem span24_clear : span24.part (tinyAt false kappa 42 span24.n) 0 span24.count = true :=
  Span.join span24_clear_0 span24_clear_1 rfl rfl
theorem span25_clear : span25.part (tinyAt false kappa 42 span25.n) 0 span25.count = true := by decide +kernel

end AsIf.Logerfc
