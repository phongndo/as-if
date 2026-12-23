import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 23. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span225_clear_0 : span225.part (fallAt 2 kappa span225.n 8) 0 64 = true := by decide +kernel
theorem span225_clear_1 : span225.part (fallAt 2 kappa span225.n 8) 64 64 = true := by decide +kernel
theorem span225_clear_2 : span225.part (fallAt 2 kappa span225.n 8) 128 64 = true := by decide +kernel
theorem span225_clear_3 : span225.part (fallAt 2 kappa span225.n 8) 192 64 = true := by decide +kernel
theorem span225_clear_4 : span225.part (fallAt 2 kappa span225.n 8) 256 64 = true := by decide +kernel
theorem span225_clear_5 : span225.part (fallAt 2 kappa span225.n 8) 320 64 = true := by decide +kernel
theorem span225_clear_6 : span225.part (fallAt 2 kappa span225.n 8) 384 64 = true := by decide +kernel
theorem span225_clear_7 : span225.part (fallAt 2 kappa span225.n 8) 448 64 = true := by decide +kernel
theorem span225_clear_8 : span225.part (fallAt 2 kappa span225.n 8) 512 64 = true := by decide +kernel
theorem span225_clear_9 : span225.part (fallAt 2 kappa span225.n 8) 576 64 = true := by decide +kernel
theorem span225_clear_10 : span225.part (fallAt 2 kappa span225.n 8) 640 64 = true := by decide +kernel
theorem span225_clear_11 : span225.part (fallAt 2 kappa span225.n 8) 704 64 = true := by decide +kernel
theorem span225_clear_12 : span225.part (fallAt 2 kappa span225.n 8) 768 64 = true := by decide +kernel
theorem span225_clear_13 : span225.part (fallAt 2 kappa span225.n 8) 832 64 = true := by decide +kernel
theorem span225_clear_14 : span225.part (fallAt 2 kappa span225.n 8) 896 64 = true := by decide +kernel
theorem span225_clear_15 : span225.part (fallAt 2 kappa span225.n 8) 960 64 = true := by decide +kernel
theorem span225_upto_1 : span225.part (fallAt 2 kappa span225.n 8) 0 128 = true :=
  Span.join span225_clear_0 span225_clear_1 rfl rfl
theorem span225_upto_2 : span225.part (fallAt 2 kappa span225.n 8) 0 192 = true :=
  Span.join span225_upto_1 span225_clear_2 rfl rfl
theorem span225_upto_3 : span225.part (fallAt 2 kappa span225.n 8) 0 256 = true :=
  Span.join span225_upto_2 span225_clear_3 rfl rfl
theorem span225_upto_4 : span225.part (fallAt 2 kappa span225.n 8) 0 320 = true :=
  Span.join span225_upto_3 span225_clear_4 rfl rfl
theorem span225_upto_5 : span225.part (fallAt 2 kappa span225.n 8) 0 384 = true :=
  Span.join span225_upto_4 span225_clear_5 rfl rfl
theorem span225_upto_6 : span225.part (fallAt 2 kappa span225.n 8) 0 448 = true :=
  Span.join span225_upto_5 span225_clear_6 rfl rfl
theorem span225_upto_7 : span225.part (fallAt 2 kappa span225.n 8) 0 512 = true :=
  Span.join span225_upto_6 span225_clear_7 rfl rfl
theorem span225_upto_8 : span225.part (fallAt 2 kappa span225.n 8) 0 576 = true :=
  Span.join span225_upto_7 span225_clear_8 rfl rfl
theorem span225_upto_9 : span225.part (fallAt 2 kappa span225.n 8) 0 640 = true :=
  Span.join span225_upto_8 span225_clear_9 rfl rfl
theorem span225_upto_10 : span225.part (fallAt 2 kappa span225.n 8) 0 704 = true :=
  Span.join span225_upto_9 span225_clear_10 rfl rfl
theorem span225_upto_11 : span225.part (fallAt 2 kappa span225.n 8) 0 768 = true :=
  Span.join span225_upto_10 span225_clear_11 rfl rfl
theorem span225_upto_12 : span225.part (fallAt 2 kappa span225.n 8) 0 832 = true :=
  Span.join span225_upto_11 span225_clear_12 rfl rfl
theorem span225_upto_13 : span225.part (fallAt 2 kappa span225.n 8) 0 896 = true :=
  Span.join span225_upto_12 span225_clear_13 rfl rfl
theorem span225_upto_14 : span225.part (fallAt 2 kappa span225.n 8) 0 960 = true :=
  Span.join span225_upto_13 span225_clear_14 rfl rfl
theorem span225_clear : span225.part (fallAt 2 kappa span225.n 8) 0 span225.count = true :=
  Span.join span225_upto_14 span225_clear_15 rfl rfl

end AsIf.Logerfc
