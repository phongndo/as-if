import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 3. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span16_clear : span16.part (softplusAt span16.n 6 8) 0 span16.count = true := by decide +kernel
theorem span17_clear_0 : span17.part (softplusAt span17.n 6 8) 0 6 = true := by decide +kernel
theorem span17_clear_1 : span17.part (softplusAt span17.n 6 8) 6 6 = true := by decide +kernel
theorem span17_clear : span17.part (softplusAt span17.n 6 8) 0 span17.count = true :=
  Span.join span17_clear_0 span17_clear_1 rfl rfl
theorem span18_clear_0 : span18.part (softplusAt span18.n 6 8) 0 9 = true := by decide +kernel
theorem span18_clear_1 : span18.part (softplusAt span18.n 6 8) 9 8 = true := by decide +kernel
theorem span18_clear : span18.part (softplusAt span18.n 6 8) 0 span18.count = true :=
  Span.join span18_clear_0 span18_clear_1 rfl rfl
theorem span19_clear_0 : span19.part (softplusAt span19.n 6 8) 0 9 = true := by decide +kernel
theorem span19_clear_1 : span19.part (softplusAt span19.n 6 8) 9 8 = true := by decide +kernel
theorem span19_clear : span19.part (softplusAt span19.n 6 8) 0 span19.count = true :=
  Span.join span19_clear_0 span19_clear_1 rfl rfl
theorem span20_clear_0 : span20.part (softplusAt span20.n 6 8) 0 9 = true := by decide +kernel
theorem span20_clear_1 : span20.part (softplusAt span20.n 6 8) 9 8 = true := by decide +kernel
theorem span20_clear : span20.part (softplusAt span20.n 6 8) 0 span20.count = true :=
  Span.join span20_clear_0 span20_clear_1 rfl rfl
theorem span21_clear_0 : span21.part (softplusAt span21.n 6 8) 0 9 = true := by decide +kernel
theorem span21_clear_1 : span21.part (softplusAt span21.n 6 8) 9 8 = true := by decide +kernel
theorem span21_clear : span21.part (softplusAt span21.n 6 8) 0 span21.count = true :=
  Span.join span21_clear_0 span21_clear_1 rfl rfl
theorem span22_clear_0 : span22.part (softplusAt span22.n 6 8) 0 9 = true := by decide +kernel
theorem span22_clear_1 : span22.part (softplusAt span22.n 6 8) 9 8 = true := by decide +kernel
theorem span22_clear : span22.part (softplusAt span22.n 6 8) 0 span22.count = true :=
  Span.join span22_clear_0 span22_clear_1 rfl rfl
theorem span23_clear_0 : span23.part (softplusAt span23.n 6 8) 0 9 = true := by decide +kernel
theorem span23_clear_1 : span23.part (softplusAt span23.n 6 8) 9 8 = true := by decide +kernel
theorem span23_clear : span23.part (softplusAt span23.n 6 8) 0 span23.count = true :=
  Span.join span23_clear_0 span23_clear_1 rfl rfl
theorem span24_clear_0 : span24.part (softplusAt span24.n 6 8) 0 9 = true := by decide +kernel
theorem span24_clear_1 : span24.part (softplusAt span24.n 6 8) 9 8 = true := by decide +kernel
theorem span24_clear : span24.part (softplusAt span24.n 6 8) 0 span24.count = true :=
  Span.join span24_clear_0 span24_clear_1 rfl rfl
theorem span25_clear_0 : span25.part (softplusAt span25.n 6 8) 0 9 = true := by decide +kernel
theorem span25_clear_1 : span25.part (softplusAt span25.n 6 8) 9 8 = true := by decide +kernel
theorem span25_clear : span25.part (softplusAt span25.n 6 8) 0 span25.count = true :=
  Span.join span25_clear_0 span25_clear_1 rfl rfl
theorem span26_clear_0 : span26.part (softplusAt span26.n 6 8) 0 9 = true := by decide +kernel
theorem span26_clear_1 : span26.part (softplusAt span26.n 6 8) 9 8 = true := by decide +kernel
theorem span26_clear : span26.part (softplusAt span26.n 6 8) 0 span26.count = true :=
  Span.join span26_clear_0 span26_clear_1 rfl rfl
theorem span27_clear_0 : span27.part (softplusAt span27.n 6 8) 0 9 = true := by decide +kernel
theorem span27_clear_1 : span27.part (softplusAt span27.n 6 8) 9 8 = true := by decide +kernel
theorem span27_clear : span27.part (softplusAt span27.n 6 8) 0 span27.count = true :=
  Span.join span27_clear_0 span27_clear_1 rfl rfl

end AsIf.Softplus
