import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 6. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span15_clear_0 : span15.part (cloglogAt span15.n span15.n 8) 0 171 = true := by decide +kernel
theorem span15_clear_1 : span15.part (cloglogAt span15.n span15.n 8) 171 171 = true := by decide +kernel
theorem span15_clear_2 : span15.part (cloglogAt span15.n span15.n 8) 342 171 = true := by decide +kernel
theorem span15_clear_01 : span15.part (cloglogAt span15.n span15.n 8) 0 342 = true :=
  Span.join span15_clear_0 span15_clear_1 rfl rfl
theorem span15_clear : span15.part (cloglogAt span15.n span15.n 8) 0 span15.count = true :=
  Span.join span15_clear_01 span15_clear_2 rfl rfl
theorem span16_clear_0 : span16.part (cloglogAt span16.n span16.n 8) 0 129 = true := by decide +kernel
theorem span16_clear_1 : span16.part (cloglogAt span16.n span16.n 8) 129 128 = true := by decide +kernel
theorem span16_clear : span16.part (cloglogAt span16.n span16.n 8) 0 span16.count = true :=
  Span.join span16_clear_0 span16_clear_1 rfl rfl
theorem span17_clear_0 : span17.part (cloglogAt span17.n span17.n 8) 0 129 = true := by decide +kernel
theorem span17_clear_1 : span17.part (cloglogAt span17.n span17.n 8) 129 128 = true := by decide +kernel
theorem span17_clear : span17.part (cloglogAt span17.n span17.n 8) 0 span17.count = true :=
  Span.join span17_clear_0 span17_clear_1 rfl rfl
theorem span18_clear_0 : span18.part (cloglogAt span18.n span18.n 8) 0 129 = true := by decide +kernel
theorem span18_clear_1 : span18.part (cloglogAt span18.n span18.n 8) 129 128 = true := by decide +kernel
theorem span18_clear : span18.part (cloglogAt span18.n span18.n 8) 0 span18.count = true :=
  Span.join span18_clear_0 span18_clear_1 rfl rfl
theorem span19_clear_0 : span19.part (cloglogAt span19.n span19.n 8) 0 129 = true := by decide +kernel
theorem span19_clear_1 : span19.part (cloglogAt span19.n span19.n 8) 129 128 = true := by decide +kernel
theorem span19_clear : span19.part (cloglogAt span19.n span19.n 8) 0 span19.count = true :=
  Span.join span19_clear_0 span19_clear_1 rfl rfl
theorem span20_clear_0 : span20.part (cloglogAt span20.n span20.n 8) 0 202 = true := by decide +kernel
theorem span20_clear_1 : span20.part (cloglogAt span20.n span20.n 8) 202 202 = true := by decide +kernel
theorem span20_clear_2 : span20.part (cloglogAt span20.n span20.n 8) 404 202 = true := by decide +kernel
theorem span20_clear_3 : span20.part (cloglogAt span20.n span20.n 8) 606 200 = true := by decide +kernel
theorem span20_clear_01 : span20.part (cloglogAt span20.n span20.n 8) 0 404 = true :=
  Span.join span20_clear_0 span20_clear_1 rfl rfl
theorem span20_clear_02 : span20.part (cloglogAt span20.n span20.n 8) 0 606 = true :=
  Span.join span20_clear_01 span20_clear_2 rfl rfl
theorem span20_clear : span20.part (cloglogAt span20.n span20.n 8) 0 span20.count = true :=
  Span.join span20_clear_02 span20_clear_3 rfl rfl
theorem span21_clear : span21.part (cloglogAt span21.n span21.n 8) 0 span21.count = true := by decide +kernel
theorem span22_clear : span22.part (cloglogAt span22.n span22.n 8) 0 span22.count = true := by decide +kernel
theorem span23_clear_0 : span23.part (cloglogAt span23.n span23.n 8) 0 137 = true := by decide +kernel
theorem span23_clear_1 : span23.part (cloglogAt span23.n span23.n 8) 137 137 = true := by decide +kernel
theorem span23_clear : span23.part (cloglogAt span23.n span23.n 8) 0 span23.count = true :=
  Span.join span23_clear_0 span23_clear_1 rfl rfl
theorem span24_clear : span24.part (cloglogAt span24.n span24.n 8) 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part (cloglogAt span25.n span25.n 8) 0 span25.count = true := by decide +kernel

end AsIf.Invcloglog
