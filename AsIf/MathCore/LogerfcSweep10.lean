import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 10. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span227_clear_0 : span227.part (farAt 2 invKappa (2^48) 4 span227.n 8) 0 16 = true := by decide +kernel
theorem span227_clear_1 : span227.part (farAt 2 invKappa (2^48) 4 span227.n 8) 16 16 = true := by decide +kernel
theorem span227_clear_2 : span227.part (farAt 2 invKappa (2^48) 4 span227.n 8) 32 16 = true := by decide +kernel
theorem span227_clear_3 : span227.part (farAt 2 invKappa (2^48) 4 span227.n 8) 48 16 = true := by decide +kernel
theorem span227_clear_01 : span227.part (farAt 2 invKappa (2^48) 4 span227.n 8) 0 32 = true :=
  Span.join span227_clear_0 span227_clear_1 rfl rfl
theorem span227_clear_02 : span227.part (farAt 2 invKappa (2^48) 4 span227.n 8) 0 48 = true :=
  Span.join span227_clear_01 span227_clear_2 rfl rfl
theorem span227_clear : span227.part (farAt 2 invKappa (2^48) 4 span227.n 8) 0 span227.count = true :=
  Span.join span227_clear_02 span227_clear_3 rfl rfl
theorem span228_clear_0 : span228.part (farAt 2 invKappa (2^48) 5 span228.n 8) 0 16 = true := by decide +kernel
theorem span228_clear_1 : span228.part (farAt 2 invKappa (2^48) 5 span228.n 8) 16 16 = true := by decide +kernel
theorem span228_clear_2 : span228.part (farAt 2 invKappa (2^48) 5 span228.n 8) 32 16 = true := by decide +kernel
theorem span228_clear_3 : span228.part (farAt 2 invKappa (2^48) 5 span228.n 8) 48 16 = true := by decide +kernel
theorem span228_clear_01 : span228.part (farAt 2 invKappa (2^48) 5 span228.n 8) 0 32 = true :=
  Span.join span228_clear_0 span228_clear_1 rfl rfl
theorem span228_clear_02 : span228.part (farAt 2 invKappa (2^48) 5 span228.n 8) 0 48 = true :=
  Span.join span228_clear_01 span228_clear_2 rfl rfl
theorem span228_clear : span228.part (farAt 2 invKappa (2^48) 5 span228.n 8) 0 span228.count = true :=
  Span.join span228_clear_02 span228_clear_3 rfl rfl
theorem span229_clear_0 : span229.part (farAt 2 invKappa (2^48) 6 span229.n 8) 0 22 = true := by decide +kernel
theorem span229_clear_1 : span229.part (farAt 2 invKappa (2^48) 6 span229.n 8) 22 22 = true := by decide +kernel
theorem span229_clear_2 : span229.part (farAt 2 invKappa (2^48) 6 span229.n 8) 44 20 = true := by decide +kernel
theorem span229_clear_01 : span229.part (farAt 2 invKappa (2^48) 6 span229.n 8) 0 44 = true :=
  Span.join span229_clear_0 span229_clear_1 rfl rfl
theorem span229_clear : span229.part (farAt 2 invKappa (2^48) 6 span229.n 8) 0 span229.count = true :=
  Span.join span229_clear_01 span229_clear_2 rfl rfl
theorem span230_clear_0 : span230.part (farAt 2 invKappa (2^48) 7 span230.n 8) 0 22 = true := by decide +kernel
theorem span230_clear_1 : span230.part (farAt 2 invKappa (2^48) 7 span230.n 8) 22 22 = true := by decide +kernel
theorem span230_clear_2 : span230.part (farAt 2 invKappa (2^48) 7 span230.n 8) 44 20 = true := by decide +kernel
theorem span230_clear_01 : span230.part (farAt 2 invKappa (2^48) 7 span230.n 8) 0 44 = true :=
  Span.join span230_clear_0 span230_clear_1 rfl rfl
theorem span230_clear : span230.part (farAt 2 invKappa (2^48) 7 span230.n 8) 0 span230.count = true :=
  Span.join span230_clear_01 span230_clear_2 rfl rfl
theorem span231_clear_0 : span231.part (farAt 2 invKappa (2^48) 8 span231.n 8) 0 22 = true := by decide +kernel
theorem span231_clear_1 : span231.part (farAt 2 invKappa (2^48) 8 span231.n 8) 22 22 = true := by decide +kernel
theorem span231_clear_2 : span231.part (farAt 2 invKappa (2^48) 8 span231.n 8) 44 20 = true := by decide +kernel
theorem span231_clear_01 : span231.part (farAt 2 invKappa (2^48) 8 span231.n 8) 0 44 = true :=
  Span.join span231_clear_0 span231_clear_1 rfl rfl
theorem span231_clear : span231.part (farAt 2 invKappa (2^48) 8 span231.n 8) 0 span231.count = true :=
  Span.join span231_clear_01 span231_clear_2 rfl rfl
theorem span232_clear_0 : span232.part (farAt 2 invKappa (2^48) 9 span232.n 8) 0 22 = true := by decide +kernel
theorem span232_clear_1 : span232.part (farAt 2 invKappa (2^48) 9 span232.n 8) 22 22 = true := by decide +kernel
theorem span232_clear_2 : span232.part (farAt 2 invKappa (2^48) 9 span232.n 8) 44 20 = true := by decide +kernel
theorem span232_clear_01 : span232.part (farAt 2 invKappa (2^48) 9 span232.n 8) 0 44 = true :=
  Span.join span232_clear_0 span232_clear_1 rfl rfl
theorem span232_clear : span232.part (farAt 2 invKappa (2^48) 9 span232.n 8) 0 span232.count = true :=
  Span.join span232_clear_01 span232_clear_2 rfl rfl
theorem span233_clear_0 : span233.part (farAt 2 invKappa (2^48) 10 span233.n 8) 0 22 = true := by decide +kernel
theorem span233_clear_1 : span233.part (farAt 2 invKappa (2^48) 10 span233.n 8) 22 22 = true := by decide +kernel
theorem span233_clear_2 : span233.part (farAt 2 invKappa (2^48) 10 span233.n 8) 44 20 = true := by decide +kernel
theorem span233_clear_01 : span233.part (farAt 2 invKappa (2^48) 10 span233.n 8) 0 44 = true :=
  Span.join span233_clear_0 span233_clear_1 rfl rfl
theorem span233_clear : span233.part (farAt 2 invKappa (2^48) 10 span233.n 8) 0 span233.count = true :=
  Span.join span233_clear_01 span233_clear_2 rfl rfl

end AsIf.Logerfc
