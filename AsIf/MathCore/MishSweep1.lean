import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 1. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part (mishAt true span0.n span0.n) 0 251 = true := by decide +kernel
theorem span0_clear_1 : span0.part (mishAt true span0.n span0.n) 251 251 = true := by decide +kernel
theorem span0_clear_2 : span0.part (mishAt true span0.n span0.n) 502 251 = true := by decide +kernel
theorem span0_clear_3 : span0.part (mishAt true span0.n span0.n) 753 251 = true := by decide +kernel
theorem span0_clear_4 : span0.part (mishAt true span0.n span0.n) 1004 251 = true := by decide +kernel
theorem span0_clear_5 : span0.part (mishAt true span0.n span0.n) 1255 251 = true := by decide +kernel
theorem span0_clear_6 : span0.part (mishAt true span0.n span0.n) 1506 251 = true := by decide +kernel
theorem span0_clear_7 : span0.part (mishAt true span0.n span0.n) 1757 251 = true := by decide +kernel
theorem span0_clear_8 : span0.part (mishAt true span0.n span0.n) 2008 251 = true := by decide +kernel
theorem span0_clear_9 : span0.part (mishAt true span0.n span0.n) 2259 251 = true := by decide +kernel
theorem span0_clear_10 : span0.part (mishAt true span0.n span0.n) 2510 251 = true := by decide +kernel
theorem span0_clear_11 : span0.part (mishAt true span0.n span0.n) 2761 251 = true := by decide +kernel
theorem span0_clear_12 : span0.part (mishAt true span0.n span0.n) 3012 251 = true := by decide +kernel
theorem span0_clear_13 : span0.part (mishAt true span0.n span0.n) 3263 251 = true := by decide +kernel
theorem span0_clear_14 : span0.part (mishAt true span0.n span0.n) 3514 251 = true := by decide +kernel
theorem span0_clear_15 : span0.part (mishAt true span0.n span0.n) 3765 251 = true := by decide +kernel
theorem span0_clear_16 : span0.part (mishAt true span0.n span0.n) 4016 251 = true := by decide +kernel
theorem span0_clear_17 : span0.part (mishAt true span0.n span0.n) 4267 251 = true := by decide +kernel
theorem span0_clear_18 : span0.part (mishAt true span0.n span0.n) 4518 251 = true := by decide +kernel
theorem span0_clear_19 : span0.part (mishAt true span0.n span0.n) 4769 251 = true := by decide +kernel
theorem span0_clear_20 : span0.part (mishAt true span0.n span0.n) 5020 251 = true := by decide +kernel
theorem span0_clear_21 : span0.part (mishAt true span0.n span0.n) 5271 251 = true := by decide +kernel
theorem span0_clear_22 : span0.part (mishAt true span0.n span0.n) 5522 251 = true := by decide +kernel
theorem span0_clear_23 : span0.part (mishAt true span0.n span0.n) 5773 244 = true := by decide +kernel
theorem span0_clear_01 : span0.part (mishAt true span0.n span0.n) 0 502 = true :=
  Span.join span0_clear_0 span0_clear_1 rfl rfl
theorem span0_clear_02 : span0.part (mishAt true span0.n span0.n) 0 753 = true :=
  Span.join span0_clear_01 span0_clear_2 rfl rfl
theorem span0_clear_03 : span0.part (mishAt true span0.n span0.n) 0 1004 = true :=
  Span.join span0_clear_02 span0_clear_3 rfl rfl
theorem span0_clear_04 : span0.part (mishAt true span0.n span0.n) 0 1255 = true :=
  Span.join span0_clear_03 span0_clear_4 rfl rfl
theorem span0_clear_05 : span0.part (mishAt true span0.n span0.n) 0 1506 = true :=
  Span.join span0_clear_04 span0_clear_5 rfl rfl
theorem span0_clear_06 : span0.part (mishAt true span0.n span0.n) 0 1757 = true :=
  Span.join span0_clear_05 span0_clear_6 rfl rfl
theorem span0_clear_07 : span0.part (mishAt true span0.n span0.n) 0 2008 = true :=
  Span.join span0_clear_06 span0_clear_7 rfl rfl
theorem span0_clear_08 : span0.part (mishAt true span0.n span0.n) 0 2259 = true :=
  Span.join span0_clear_07 span0_clear_8 rfl rfl
theorem span0_clear_09 : span0.part (mishAt true span0.n span0.n) 0 2510 = true :=
  Span.join span0_clear_08 span0_clear_9 rfl rfl
theorem span0_clear_010 : span0.part (mishAt true span0.n span0.n) 0 2761 = true :=
  Span.join span0_clear_09 span0_clear_10 rfl rfl
theorem span0_clear_011 : span0.part (mishAt true span0.n span0.n) 0 3012 = true :=
  Span.join span0_clear_010 span0_clear_11 rfl rfl
theorem span0_clear_012 : span0.part (mishAt true span0.n span0.n) 0 3263 = true :=
  Span.join span0_clear_011 span0_clear_12 rfl rfl
theorem span0_clear_013 : span0.part (mishAt true span0.n span0.n) 0 3514 = true :=
  Span.join span0_clear_012 span0_clear_13 rfl rfl
theorem span0_clear_014 : span0.part (mishAt true span0.n span0.n) 0 3765 = true :=
  Span.join span0_clear_013 span0_clear_14 rfl rfl
theorem span0_clear_015 : span0.part (mishAt true span0.n span0.n) 0 4016 = true :=
  Span.join span0_clear_014 span0_clear_15 rfl rfl
theorem span0_clear_016 : span0.part (mishAt true span0.n span0.n) 0 4267 = true :=
  Span.join span0_clear_015 span0_clear_16 rfl rfl
theorem span0_clear_017 : span0.part (mishAt true span0.n span0.n) 0 4518 = true :=
  Span.join span0_clear_016 span0_clear_17 rfl rfl
theorem span0_clear_018 : span0.part (mishAt true span0.n span0.n) 0 4769 = true :=
  Span.join span0_clear_017 span0_clear_18 rfl rfl
theorem span0_clear_019 : span0.part (mishAt true span0.n span0.n) 0 5020 = true :=
  Span.join span0_clear_018 span0_clear_19 rfl rfl
theorem span0_clear_020 : span0.part (mishAt true span0.n span0.n) 0 5271 = true :=
  Span.join span0_clear_019 span0_clear_20 rfl rfl
theorem span0_clear_021 : span0.part (mishAt true span0.n span0.n) 0 5522 = true :=
  Span.join span0_clear_020 span0_clear_21 rfl rfl
theorem span0_clear_022 : span0.part (mishAt true span0.n span0.n) 0 5773 = true :=
  Span.join span0_clear_021 span0_clear_22 rfl rfl
theorem span0_clear : span0.part (mishAt true span0.n span0.n) 0 span0.count = true :=
  Span.join span0_clear_022 span0_clear_23 rfl rfl

end AsIf.Mish
