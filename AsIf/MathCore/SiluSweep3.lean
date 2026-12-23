import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 3. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span10_clear_0 : span10.part (siluAt true span10.n span10.n) 0 232 = true := by decide +kernel
theorem span10_clear_1 : span10.part (siluAt true span10.n span10.n) 232 232 = true := by decide +kernel
theorem span10_clear_2 : span10.part (siluAt true span10.n span10.n) 464 231 = true := by decide +kernel
theorem span10_clear_01 : span10.part (siluAt true span10.n span10.n) 0 464 = true :=
  Span.join span10_clear_0 span10_clear_1 rfl rfl
theorem span10_clear : span10.part (siluAt true span10.n span10.n) 0 span10.count = true :=
  Span.join span10_clear_01 span10_clear_2 rfl rfl
theorem span11_clear_0 : span11.part (siluAt true span11.n span11.n) 0 147 = true := by decide +kernel
theorem span11_clear_1 : span11.part (siluAt true span11.n span11.n) 147 146 = true := by decide +kernel
theorem span11_clear : span11.part (siluAt true span11.n span11.n) 0 span11.count = true :=
  Span.join span11_clear_0 span11_clear_1 rfl rfl
theorem span12_clear : span12.part (siluAt true span12.n span12.n) 0 span12.count = true := by decide +kernel
theorem span13_clear : span13.part (siluAt true span13.n span13.n) 0 span13.count = true := by decide +kernel
theorem span14_clear : span14.part (siluAt true span14.n span14.n) 0 span14.count = true := by decide +kernel
theorem span15_clear : span15.part (siluAt true span15.n span15.n) 0 span15.count = true := by decide +kernel
theorem span16_clear_0 : span16.part (siluAt true span16.n span16.n) 0 244 = true := by decide +kernel
theorem span16_clear_1 : span16.part (siluAt true span16.n span16.n) 244 244 = true := by decide +kernel
theorem span16_clear_2 : span16.part (siluAt true span16.n span16.n) 488 243 = true := by decide +kernel
theorem span16_clear_01 : span16.part (siluAt true span16.n span16.n) 0 488 = true :=
  Span.join span16_clear_0 span16_clear_1 rfl rfl
theorem span16_clear : span16.part (siluAt true span16.n span16.n) 0 span16.count = true :=
  Span.join span16_clear_01 span16_clear_2 rfl rfl
theorem span17_clear_0 : span17.part (siluAt true span17.n span17.n) 0 158 = true := by decide +kernel
theorem span17_clear_1 : span17.part (siluAt true span17.n span17.n) 158 158 = true := by decide +kernel
theorem span17_clear : span17.part (siluAt true span17.n span17.n) 0 span17.count = true :=
  Span.join span17_clear_0 span17_clear_1 rfl rfl
theorem span18_clear : span18.part (siluAt true span18.n span18.n) 0 span18.count = true := by decide +kernel
theorem span19_clear_0 : span19.part (siluAt true span19.n span19.n) 0 236 = true := by decide +kernel
theorem span19_clear_1 : span19.part (siluAt true span19.n span19.n) 236 236 = true := by decide +kernel
theorem span19_clear_2 : span19.part (siluAt true span19.n span19.n) 472 236 = true := by decide +kernel
theorem span19_clear_01 : span19.part (siluAt true span19.n span19.n) 0 472 = true :=
  Span.join span19_clear_0 span19_clear_1 rfl rfl
theorem span19_clear : span19.part (siluAt true span19.n span19.n) 0 span19.count = true :=
  Span.join span19_clear_01 span19_clear_2 rfl rfl

end AsIf.Silu
