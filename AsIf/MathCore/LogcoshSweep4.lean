import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 4. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span9_clear_0 : span9.part (makeAt span9.g span9.n 6 8) 0 22 = true := by decide +kernel
theorem span9_clear_1 : span9.part (makeAt span9.g span9.n 6 8) 22 22 = true := by decide +kernel
theorem span9_clear_2 : span9.part (makeAt span9.g span9.n 6 8) 44 20 = true := by decide +kernel
theorem span9_clear_01 : span9.part (makeAt span9.g span9.n 6 8) 0 44 = true :=
  Span.join span9_clear_0 span9_clear_1 rfl rfl
theorem span9_clear : span9.part (makeAt span9.g span9.n 6 8) 0 span9.count = true :=
  Span.join span9_clear_01 span9_clear_2 rfl rfl
theorem span10_clear : span10.part (makeAt span10.g span10.n 6 8) 0 span10.count = true := by decide +kernel
theorem span11_clear_0 : span11.part (makeAt span11.g span11.n 6 8) 0 16 = true := by decide +kernel
theorem span11_clear_1 : span11.part (makeAt span11.g span11.n 6 8) 16 15 = true := by decide +kernel
theorem span11_clear : span11.part (makeAt span11.g span11.n 6 8) 0 span11.count = true :=
  Span.join span11_clear_0 span11_clear_1 rfl rfl
theorem span12_clear : span12.part (makeAt span12.g span12.n 6 8) 0 span12.count = true := by decide +kernel
theorem span13_clear : span13.part (makeAt span13.g span13.n 6 8) 0 span13.count = true := by decide +kernel
theorem span14_clear : span14.part (makeAt span14.g span14.n 6 8) 0 span14.count = true := by decide +kernel
theorem span15_clear : span15.part (makeAt span15.g span15.n 6 8) 0 span15.count = true := by decide +kernel
theorem span16_clear : span16.part (makeAt span16.g span16.n 6 8) 0 span16.count = true := by decide +kernel
theorem span17_clear : span17.part (makeAt span17.g span17.n 6 8) 0 span17.count = true := by decide +kernel
theorem span18_clear_0 : span18.part (makeAt span18.g span18.n 6 8) 0 9 = true := by decide +kernel
theorem span18_clear_1 : span18.part (makeAt span18.g span18.n 6 8) 9 9 = true := by decide +kernel
theorem span18_clear : span18.part (makeAt span18.g span18.n 6 8) 0 span18.count = true :=
  Span.join span18_clear_0 span18_clear_1 rfl rfl
theorem span19_clear : span19.part (makeAt span19.g span19.n 6 8) 0 span19.count = true := by decide +kernel
theorem span20_clear : span20.part (makeAt span20.g span20.n 6 8) 0 span20.count = true := by decide +kernel
theorem span21_clear : span21.part (makeAt span21.g span21.n 6 8) 0 span21.count = true := by decide +kernel
theorem span22_clear : span22.part (makeAt span22.g span22.n 6 8) 0 span22.count = true := by decide +kernel

end AsIf.Logcosh
