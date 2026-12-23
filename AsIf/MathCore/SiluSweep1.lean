import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 1. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part (siluAt true span0.n span0.n) 0 251 = true := by decide +kernel
theorem span0_clear_1 : span0.part (siluAt true span0.n span0.n) 251 251 = true := by decide +kernel
theorem span0_clear_2 : span0.part (siluAt true span0.n span0.n) 502 251 = true := by decide +kernel
theorem span0_clear_3 : span0.part (siluAt true span0.n span0.n) 753 251 = true := by decide +kernel
theorem span0_clear_4 : span0.part (siluAt true span0.n span0.n) 1004 251 = true := by decide +kernel
theorem span0_clear_5 : span0.part (siluAt true span0.n span0.n) 1255 251 = true := by decide +kernel
theorem span0_clear_6 : span0.part (siluAt true span0.n span0.n) 1506 251 = true := by decide +kernel
theorem span0_clear_7 : span0.part (siluAt true span0.n span0.n) 1757 251 = true := by decide +kernel
theorem span0_clear_8 : span0.part (siluAt true span0.n span0.n) 2008 251 = true := by decide +kernel
theorem span0_clear_9 : span0.part (siluAt true span0.n span0.n) 2259 251 = true := by decide +kernel
theorem span0_clear_10 : span0.part (siluAt true span0.n span0.n) 2510 251 = true := by decide +kernel
theorem span0_clear_11 : span0.part (siluAt true span0.n span0.n) 2761 248 = true := by decide +kernel
theorem span0_clear_01 : span0.part (siluAt true span0.n span0.n) 0 502 = true :=
  Span.join span0_clear_0 span0_clear_1 rfl rfl
theorem span0_clear_02 : span0.part (siluAt true span0.n span0.n) 0 753 = true :=
  Span.join span0_clear_01 span0_clear_2 rfl rfl
theorem span0_clear_03 : span0.part (siluAt true span0.n span0.n) 0 1004 = true :=
  Span.join span0_clear_02 span0_clear_3 rfl rfl
theorem span0_clear_04 : span0.part (siluAt true span0.n span0.n) 0 1255 = true :=
  Span.join span0_clear_03 span0_clear_4 rfl rfl
theorem span0_clear_05 : span0.part (siluAt true span0.n span0.n) 0 1506 = true :=
  Span.join span0_clear_04 span0_clear_5 rfl rfl
theorem span0_clear_06 : span0.part (siluAt true span0.n span0.n) 0 1757 = true :=
  Span.join span0_clear_05 span0_clear_6 rfl rfl
theorem span0_clear_07 : span0.part (siluAt true span0.n span0.n) 0 2008 = true :=
  Span.join span0_clear_06 span0_clear_7 rfl rfl
theorem span0_clear_08 : span0.part (siluAt true span0.n span0.n) 0 2259 = true :=
  Span.join span0_clear_07 span0_clear_8 rfl rfl
theorem span0_clear_09 : span0.part (siluAt true span0.n span0.n) 0 2510 = true :=
  Span.join span0_clear_08 span0_clear_9 rfl rfl
theorem span0_clear_010 : span0.part (siluAt true span0.n span0.n) 0 2761 = true :=
  Span.join span0_clear_09 span0_clear_10 rfl rfl
theorem span0_clear : span0.part (siluAt true span0.n span0.n) 0 span0.count = true :=
  Span.join span0_clear_010 span0_clear_11 rfl rfl

end AsIf.Silu
