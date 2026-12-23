import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 8. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span213_clear : span213.part (fallAt 2 kappa span213.n 8) 0 span213.count = true := by decide +kernel
theorem span214_clear : span214.part (fallAt 2 kappa span214.n 8) 0 span214.count = true := by decide +kernel
theorem span215_clear : span215.part (fallAt 2 kappa span215.n 8) 0 span215.count = true := by decide +kernel
theorem span216_clear : span216.part (fallAt 2 kappa span216.n 8) 0 span216.count = true := by decide +kernel
theorem span217_clear : span217.part (fallAt 2 kappa span217.n 8) 0 span217.count = true := by decide +kernel
theorem span218_clear : span218.part (fallAt 2 kappa span218.n 8) 0 span218.count = true := by decide +kernel
theorem span219_clear_0 : span219.part (fallAt 2 kappa span219.n 8) 0 22 = true := by decide +kernel
theorem span219_clear_1 : span219.part (fallAt 2 kappa span219.n 8) 22 22 = true := by decide +kernel
theorem span219_clear_2 : span219.part (fallAt 2 kappa span219.n 8) 44 20 = true := by decide +kernel
theorem span219_clear_01 : span219.part (fallAt 2 kappa span219.n 8) 0 44 = true :=
  Span.join span219_clear_0 span219_clear_1 rfl rfl
theorem span219_clear : span219.part (fallAt 2 kappa span219.n 8) 0 span219.count = true :=
  Span.join span219_clear_01 span219_clear_2 rfl rfl
theorem span220_clear_0 : span220.part (fallAt 2 kappa span220.n 8) 0 64 = true := by decide +kernel
theorem span220_clear_1 : span220.part (fallAt 2 kappa span220.n 8) 64 64 = true := by decide +kernel
theorem span220_clear_2 : span220.part (fallAt 2 kappa span220.n 8) 128 64 = true := by decide +kernel
theorem span220_clear_3 : span220.part (fallAt 2 kappa span220.n 8) 192 64 = true := by decide +kernel
theorem span220_upto_1 : span220.part (fallAt 2 kappa span220.n 8) 0 128 = true :=
  Span.join span220_clear_0 span220_clear_1 rfl rfl
theorem span220_upto_2 : span220.part (fallAt 2 kappa span220.n 8) 0 192 = true :=
  Span.join span220_upto_1 span220_clear_2 rfl rfl
theorem span220_clear : span220.part (fallAt 2 kappa span220.n 8) 0 span220.count = true :=
  Span.join span220_upto_2 span220_clear_3 rfl rfl
theorem span221_clear_0 : span221.part (fallAt 2 kappa span221.n 8) 0 64 = true := by decide +kernel
theorem span221_clear_1 : span221.part (fallAt 2 kappa span221.n 8) 64 64 = true := by decide +kernel
theorem span221_clear_2 : span221.part (fallAt 2 kappa span221.n 8) 128 64 = true := by decide +kernel
theorem span221_clear_3 : span221.part (fallAt 2 kappa span221.n 8) 192 64 = true := by decide +kernel
theorem span221_upto_1 : span221.part (fallAt 2 kappa span221.n 8) 0 128 = true :=
  Span.join span221_clear_0 span221_clear_1 rfl rfl
theorem span221_upto_2 : span221.part (fallAt 2 kappa span221.n 8) 0 192 = true :=
  Span.join span221_upto_1 span221_clear_2 rfl rfl
theorem span221_clear : span221.part (fallAt 2 kappa span221.n 8) 0 span221.count = true :=
  Span.join span221_upto_2 span221_clear_3 rfl rfl

end AsIf.Logerfc
