import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 4. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span20_clear_0 : span20.part (siluAt true span20.n span20.n) 0 205 = true := by decide +kernel
theorem span20_clear_1 : span20.part (siluAt true span20.n span20.n) 205 205 = true := by decide +kernel
theorem span20_clear_2 : span20.part (siluAt true span20.n span20.n) 410 205 = true := by decide +kernel
theorem span20_clear_3 : span20.part (siluAt true span20.n span20.n) 615 205 = true := by decide +kernel
theorem span20_clear_4 : span20.part (siluAt true span20.n span20.n) 820 205 = true := by decide +kernel
theorem span20_clear_01 : span20.part (siluAt true span20.n span20.n) 0 410 = true :=
  Span.join span20_clear_0 span20_clear_1 rfl rfl
theorem span20_clear_02 : span20.part (siluAt true span20.n span20.n) 0 615 = true :=
  Span.join span20_clear_01 span20_clear_2 rfl rfl
theorem span20_clear_03 : span20.part (siluAt true span20.n span20.n) 0 820 = true :=
  Span.join span20_clear_02 span20_clear_3 rfl rfl
theorem span20_clear : span20.part (siluAt true span20.n span20.n) 0 span20.count = true :=
  Span.join span20_clear_03 span20_clear_4 rfl rfl
theorem span21_clear_0 : span21.part (siluAt true span21.n span21.n) 0 205 = true := by decide +kernel
theorem span21_clear_1 : span21.part (siluAt true span21.n span21.n) 205 205 = true := by decide +kernel
theorem span21_clear_2 : span21.part (siluAt true span21.n span21.n) 410 205 = true := by decide +kernel
theorem span21_clear_3 : span21.part (siluAt true span21.n span21.n) 615 205 = true := by decide +kernel
theorem span21_clear_4 : span21.part (siluAt true span21.n span21.n) 820 205 = true := by decide +kernel
theorem span21_clear_01 : span21.part (siluAt true span21.n span21.n) 0 410 = true :=
  Span.join span21_clear_0 span21_clear_1 rfl rfl
theorem span21_clear_02 : span21.part (siluAt true span21.n span21.n) 0 615 = true :=
  Span.join span21_clear_01 span21_clear_2 rfl rfl
theorem span21_clear_03 : span21.part (siluAt true span21.n span21.n) 0 820 = true :=
  Span.join span21_clear_02 span21_clear_3 rfl rfl
theorem span21_clear : span21.part (siluAt true span21.n span21.n) 0 span21.count = true :=
  Span.join span21_clear_03 span21_clear_4 rfl rfl

end AsIf.Silu
