import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 25. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span477_clear_0 : span477.part (riseAt kappa span477.n 13) 0 64 = true := by decide +kernel
theorem span477_clear_1 : span477.part (riseAt kappa span477.n 13) 64 64 = true := by decide +kernel
theorem span477_clear_2 : span477.part (riseAt kappa span477.n 13) 128 64 = true := by decide +kernel
theorem span477_clear_3 : span477.part (riseAt kappa span477.n 13) 192 64 = true := by decide +kernel
theorem span477_clear_4 : span477.part (riseAt kappa span477.n 13) 256 64 = true := by decide +kernel
theorem span477_clear_5 : span477.part (riseAt kappa span477.n 13) 320 64 = true := by decide +kernel
theorem span477_clear_6 : span477.part (riseAt kappa span477.n 13) 384 64 = true := by decide +kernel
theorem span477_clear_7 : span477.part (riseAt kappa span477.n 13) 448 64 = true := by decide +kernel
theorem span477_clear_8 : span477.part (riseAt kappa span477.n 13) 512 64 = true := by decide +kernel
theorem span477_clear_9 : span477.part (riseAt kappa span477.n 13) 576 64 = true := by decide +kernel
theorem span477_clear_10 : span477.part (riseAt kappa span477.n 13) 640 64 = true := by decide +kernel
theorem span477_clear_11 : span477.part (riseAt kappa span477.n 13) 704 64 = true := by decide +kernel
theorem span477_clear_12 : span477.part (riseAt kappa span477.n 13) 768 64 = true := by decide +kernel
theorem span477_clear_13 : span477.part (riseAt kappa span477.n 13) 832 64 = true := by decide +kernel
theorem span477_clear_14 : span477.part (riseAt kappa span477.n 13) 896 64 = true := by decide +kernel
theorem span477_clear_15 : span477.part (riseAt kappa span477.n 13) 960 64 = true := by decide +kernel
theorem span477_upto_1 : span477.part (riseAt kappa span477.n 13) 0 128 = true :=
  Span.join span477_clear_0 span477_clear_1 rfl rfl
theorem span477_upto_2 : span477.part (riseAt kappa span477.n 13) 0 192 = true :=
  Span.join span477_upto_1 span477_clear_2 rfl rfl
theorem span477_upto_3 : span477.part (riseAt kappa span477.n 13) 0 256 = true :=
  Span.join span477_upto_2 span477_clear_3 rfl rfl
theorem span477_upto_4 : span477.part (riseAt kappa span477.n 13) 0 320 = true :=
  Span.join span477_upto_3 span477_clear_4 rfl rfl
theorem span477_upto_5 : span477.part (riseAt kappa span477.n 13) 0 384 = true :=
  Span.join span477_upto_4 span477_clear_5 rfl rfl
theorem span477_upto_6 : span477.part (riseAt kappa span477.n 13) 0 448 = true :=
  Span.join span477_upto_5 span477_clear_6 rfl rfl
theorem span477_upto_7 : span477.part (riseAt kappa span477.n 13) 0 512 = true :=
  Span.join span477_upto_6 span477_clear_7 rfl rfl
theorem span477_upto_8 : span477.part (riseAt kappa span477.n 13) 0 576 = true :=
  Span.join span477_upto_7 span477_clear_8 rfl rfl
theorem span477_upto_9 : span477.part (riseAt kappa span477.n 13) 0 640 = true :=
  Span.join span477_upto_8 span477_clear_9 rfl rfl
theorem span477_upto_10 : span477.part (riseAt kappa span477.n 13) 0 704 = true :=
  Span.join span477_upto_9 span477_clear_10 rfl rfl
theorem span477_upto_11 : span477.part (riseAt kappa span477.n 13) 0 768 = true :=
  Span.join span477_upto_10 span477_clear_11 rfl rfl
theorem span477_upto_12 : span477.part (riseAt kappa span477.n 13) 0 832 = true :=
  Span.join span477_upto_11 span477_clear_12 rfl rfl
theorem span477_upto_13 : span477.part (riseAt kappa span477.n 13) 0 896 = true :=
  Span.join span477_upto_12 span477_clear_13 rfl rfl
theorem span477_upto_14 : span477.part (riseAt kappa span477.n 13) 0 960 = true :=
  Span.join span477_upto_13 span477_clear_14 rfl rfl
theorem span477_clear : span477.part (riseAt kappa span477.n 13) 0 span477.count = true :=
  Span.join span477_upto_14 span477_clear_15 rfl rfl

end AsIf.Logerfc
