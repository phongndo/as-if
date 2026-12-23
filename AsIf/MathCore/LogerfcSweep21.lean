import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 21. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span222_clear_0 : span222.part (fallAt 2 kappa span222.n 8) 0 64 = true := by decide +kernel
theorem span222_clear_1 : span222.part (fallAt 2 kappa span222.n 8) 64 64 = true := by decide +kernel
theorem span222_clear_2 : span222.part (fallAt 2 kappa span222.n 8) 128 64 = true := by decide +kernel
theorem span222_clear_3 : span222.part (fallAt 2 kappa span222.n 8) 192 64 = true := by decide +kernel
theorem span222_clear_4 : span222.part (fallAt 2 kappa span222.n 8) 256 64 = true := by decide +kernel
theorem span222_clear_5 : span222.part (fallAt 2 kappa span222.n 8) 320 64 = true := by decide +kernel
theorem span222_clear_6 : span222.part (fallAt 2 kappa span222.n 8) 384 64 = true := by decide +kernel
theorem span222_clear_7 : span222.part (fallAt 2 kappa span222.n 8) 448 64 = true := by decide +kernel
theorem span222_upto_1 : span222.part (fallAt 2 kappa span222.n 8) 0 128 = true :=
  Span.join span222_clear_0 span222_clear_1 rfl rfl
theorem span222_upto_2 : span222.part (fallAt 2 kappa span222.n 8) 0 192 = true :=
  Span.join span222_upto_1 span222_clear_2 rfl rfl
theorem span222_upto_3 : span222.part (fallAt 2 kappa span222.n 8) 0 256 = true :=
  Span.join span222_upto_2 span222_clear_3 rfl rfl
theorem span222_upto_4 : span222.part (fallAt 2 kappa span222.n 8) 0 320 = true :=
  Span.join span222_upto_3 span222_clear_4 rfl rfl
theorem span222_upto_5 : span222.part (fallAt 2 kappa span222.n 8) 0 384 = true :=
  Span.join span222_upto_4 span222_clear_5 rfl rfl
theorem span222_upto_6 : span222.part (fallAt 2 kappa span222.n 8) 0 448 = true :=
  Span.join span222_upto_5 span222_clear_6 rfl rfl
theorem span222_clear : span222.part (fallAt 2 kappa span222.n 8) 0 span222.count = true :=
  Span.join span222_upto_6 span222_clear_7 rfl rfl
theorem span223_clear_0 : span223.part (fallAt 2 kappa span223.n 8) 0 64 = true := by decide +kernel
theorem span223_clear_1 : span223.part (fallAt 2 kappa span223.n 8) 64 64 = true := by decide +kernel
theorem span223_clear_2 : span223.part (fallAt 2 kappa span223.n 8) 128 64 = true := by decide +kernel
theorem span223_clear_3 : span223.part (fallAt 2 kappa span223.n 8) 192 64 = true := by decide +kernel
theorem span223_clear_4 : span223.part (fallAt 2 kappa span223.n 8) 256 64 = true := by decide +kernel
theorem span223_clear_5 : span223.part (fallAt 2 kappa span223.n 8) 320 64 = true := by decide +kernel
theorem span223_clear_6 : span223.part (fallAt 2 kappa span223.n 8) 384 64 = true := by decide +kernel
theorem span223_clear_7 : span223.part (fallAt 2 kappa span223.n 8) 448 64 = true := by decide +kernel
theorem span223_upto_1 : span223.part (fallAt 2 kappa span223.n 8) 0 128 = true :=
  Span.join span223_clear_0 span223_clear_1 rfl rfl
theorem span223_upto_2 : span223.part (fallAt 2 kappa span223.n 8) 0 192 = true :=
  Span.join span223_upto_1 span223_clear_2 rfl rfl
theorem span223_upto_3 : span223.part (fallAt 2 kappa span223.n 8) 0 256 = true :=
  Span.join span223_upto_2 span223_clear_3 rfl rfl
theorem span223_upto_4 : span223.part (fallAt 2 kappa span223.n 8) 0 320 = true :=
  Span.join span223_upto_3 span223_clear_4 rfl rfl
theorem span223_upto_5 : span223.part (fallAt 2 kappa span223.n 8) 0 384 = true :=
  Span.join span223_upto_4 span223_clear_5 rfl rfl
theorem span223_upto_6 : span223.part (fallAt 2 kappa span223.n 8) 0 448 = true :=
  Span.join span223_upto_5 span223_clear_6 rfl rfl
theorem span223_clear : span223.part (fallAt 2 kappa span223.n 8) 0 span223.count = true :=
  Span.join span223_upto_6 span223_clear_7 rfl rfl

end AsIf.Logerfc
