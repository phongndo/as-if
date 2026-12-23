import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 22. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span224_clear_0 : span224.part (fallAt 2 kappa span224.n 8) 0 64 = true := by decide +kernel
theorem span224_clear_1 : span224.part (fallAt 2 kappa span224.n 8) 64 64 = true := by decide +kernel
theorem span224_clear_2 : span224.part (fallAt 2 kappa span224.n 8) 128 64 = true := by decide +kernel
theorem span224_clear_3 : span224.part (fallAt 2 kappa span224.n 8) 192 64 = true := by decide +kernel
theorem span224_clear_4 : span224.part (fallAt 2 kappa span224.n 8) 256 64 = true := by decide +kernel
theorem span224_clear_5 : span224.part (fallAt 2 kappa span224.n 8) 320 64 = true := by decide +kernel
theorem span224_clear_6 : span224.part (fallAt 2 kappa span224.n 8) 384 64 = true := by decide +kernel
theorem span224_clear_7 : span224.part (fallAt 2 kappa span224.n 8) 448 64 = true := by decide +kernel
theorem span224_clear_8 : span224.part (fallAt 2 kappa span224.n 8) 512 64 = true := by decide +kernel
theorem span224_clear_9 : span224.part (fallAt 2 kappa span224.n 8) 576 64 = true := by decide +kernel
theorem span224_clear_10 : span224.part (fallAt 2 kappa span224.n 8) 640 64 = true := by decide +kernel
theorem span224_clear_11 : span224.part (fallAt 2 kappa span224.n 8) 704 64 = true := by decide +kernel
theorem span224_clear_12 : span224.part (fallAt 2 kappa span224.n 8) 768 64 = true := by decide +kernel
theorem span224_clear_13 : span224.part (fallAt 2 kappa span224.n 8) 832 64 = true := by decide +kernel
theorem span224_clear_14 : span224.part (fallAt 2 kappa span224.n 8) 896 64 = true := by decide +kernel
theorem span224_clear_15 : span224.part (fallAt 2 kappa span224.n 8) 960 64 = true := by decide +kernel
theorem span224_upto_1 : span224.part (fallAt 2 kappa span224.n 8) 0 128 = true :=
  Span.join span224_clear_0 span224_clear_1 rfl rfl
theorem span224_upto_2 : span224.part (fallAt 2 kappa span224.n 8) 0 192 = true :=
  Span.join span224_upto_1 span224_clear_2 rfl rfl
theorem span224_upto_3 : span224.part (fallAt 2 kappa span224.n 8) 0 256 = true :=
  Span.join span224_upto_2 span224_clear_3 rfl rfl
theorem span224_upto_4 : span224.part (fallAt 2 kappa span224.n 8) 0 320 = true :=
  Span.join span224_upto_3 span224_clear_4 rfl rfl
theorem span224_upto_5 : span224.part (fallAt 2 kappa span224.n 8) 0 384 = true :=
  Span.join span224_upto_4 span224_clear_5 rfl rfl
theorem span224_upto_6 : span224.part (fallAt 2 kappa span224.n 8) 0 448 = true :=
  Span.join span224_upto_5 span224_clear_6 rfl rfl
theorem span224_upto_7 : span224.part (fallAt 2 kappa span224.n 8) 0 512 = true :=
  Span.join span224_upto_6 span224_clear_7 rfl rfl
theorem span224_upto_8 : span224.part (fallAt 2 kappa span224.n 8) 0 576 = true :=
  Span.join span224_upto_7 span224_clear_8 rfl rfl
theorem span224_upto_9 : span224.part (fallAt 2 kappa span224.n 8) 0 640 = true :=
  Span.join span224_upto_8 span224_clear_9 rfl rfl
theorem span224_upto_10 : span224.part (fallAt 2 kappa span224.n 8) 0 704 = true :=
  Span.join span224_upto_9 span224_clear_10 rfl rfl
theorem span224_upto_11 : span224.part (fallAt 2 kappa span224.n 8) 0 768 = true :=
  Span.join span224_upto_10 span224_clear_11 rfl rfl
theorem span224_upto_12 : span224.part (fallAt 2 kappa span224.n 8) 0 832 = true :=
  Span.join span224_upto_11 span224_clear_12 rfl rfl
theorem span224_upto_13 : span224.part (fallAt 2 kappa span224.n 8) 0 896 = true :=
  Span.join span224_upto_12 span224_clear_13 rfl rfl
theorem span224_upto_14 : span224.part (fallAt 2 kappa span224.n 8) 0 960 = true :=
  Span.join span224_upto_13 span224_clear_14 rfl rfl
theorem span224_clear : span224.part (fallAt 2 kappa span224.n 8) 0 span224.count = true :=
  Span.join span224_upto_14 span224_clear_15 rfl rfl

end AsIf.Logerfc
