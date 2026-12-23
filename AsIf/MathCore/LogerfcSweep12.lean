import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 12. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span243_clear_0 : span243.part (farAt 2 invKappa (2^48) 20 span243.n 8) 0 22 = true := by decide +kernel
theorem span243_clear_1 : span243.part (farAt 2 invKappa (2^48) 20 span243.n 8) 22 22 = true := by decide +kernel
theorem span243_clear_2 : span243.part (farAt 2 invKappa (2^48) 20 span243.n 8) 44 20 = true := by decide +kernel
theorem span243_clear_01 : span243.part (farAt 2 invKappa (2^48) 20 span243.n 8) 0 44 = true :=
  Span.join span243_clear_0 span243_clear_1 rfl rfl
theorem span243_clear : span243.part (farAt 2 invKappa (2^48) 20 span243.n 8) 0 span243.count = true :=
  Span.join span243_clear_01 span243_clear_2 rfl rfl
theorem span244_clear_0 : span244.part (farAt 2 invKappa (2^48) 21 span244.n 8) 0 22 = true := by decide +kernel
theorem span244_clear_1 : span244.part (farAt 2 invKappa (2^48) 21 span244.n 8) 22 22 = true := by decide +kernel
theorem span244_clear_2 : span244.part (farAt 2 invKappa (2^48) 21 span244.n 8) 44 20 = true := by decide +kernel
theorem span244_clear_01 : span244.part (farAt 2 invKappa (2^48) 21 span244.n 8) 0 44 = true :=
  Span.join span244_clear_0 span244_clear_1 rfl rfl
theorem span244_clear : span244.part (farAt 2 invKappa (2^48) 21 span244.n 8) 0 span244.count = true :=
  Span.join span244_clear_01 span244_clear_2 rfl rfl
theorem span245_clear_0 : span245.part (farAt 2 invKappa (2^48) 22 span245.n 8) 0 22 = true := by decide +kernel
theorem span245_clear_1 : span245.part (farAt 2 invKappa (2^48) 22 span245.n 8) 22 22 = true := by decide +kernel
theorem span245_clear_2 : span245.part (farAt 2 invKappa (2^48) 22 span245.n 8) 44 20 = true := by decide +kernel
theorem span245_clear_01 : span245.part (farAt 2 invKappa (2^48) 22 span245.n 8) 0 44 = true :=
  Span.join span245_clear_0 span245_clear_1 rfl rfl
theorem span245_clear : span245.part (farAt 2 invKappa (2^48) 22 span245.n 8) 0 span245.count = true :=
  Span.join span245_clear_01 span245_clear_2 rfl rfl
theorem span246_clear_0 : span246.part (tinyAt true kappa 63 span246.n) 0 2 = true := by decide +kernel
theorem span246_clear_1 : span246.part (tinyAt true kappa 63 span246.n) 2 2 = true := by decide +kernel
theorem span246_clear : span246.part (tinyAt true kappa 63 span246.n) 0 span246.count = true :=
  Span.join span246_clear_0 span246_clear_1 rfl rfl
theorem span247_clear_0 : span247.part (tinyAt true kappa 62 span247.n) 0 2 = true := by decide +kernel
theorem span247_clear_1 : span247.part (tinyAt true kappa 62 span247.n) 2 2 = true := by decide +kernel
theorem span247_clear : span247.part (tinyAt true kappa 62 span247.n) 0 span247.count = true :=
  Span.join span247_clear_0 span247_clear_1 rfl rfl
theorem span248_clear_0 : span248.part (tinyAt true kappa 61 span248.n) 0 2 = true := by decide +kernel
theorem span248_clear_1 : span248.part (tinyAt true kappa 61 span248.n) 2 2 = true := by decide +kernel
theorem span248_clear : span248.part (tinyAt true kappa 61 span248.n) 0 span248.count = true :=
  Span.join span248_clear_0 span248_clear_1 rfl rfl
theorem span249_clear_0 : span249.part (tinyAt true kappa 60 span249.n) 0 2 = true := by decide +kernel
theorem span249_clear_1 : span249.part (tinyAt true kappa 60 span249.n) 2 2 = true := by decide +kernel
theorem span249_clear : span249.part (tinyAt true kappa 60 span249.n) 0 span249.count = true :=
  Span.join span249_clear_0 span249_clear_1 rfl rfl
theorem span250_clear_0 : span250.part (tinyAt true kappa 59 span250.n) 0 2 = true := by decide +kernel
theorem span250_clear_1 : span250.part (tinyAt true kappa 59 span250.n) 2 2 = true := by decide +kernel
theorem span250_clear : span250.part (tinyAt true kappa 59 span250.n) 0 span250.count = true :=
  Span.join span250_clear_0 span250_clear_1 rfl rfl
theorem span251_clear_0 : span251.part (tinyAt true kappa 58 span251.n) 0 2 = true := by decide +kernel
theorem span251_clear_1 : span251.part (tinyAt true kappa 58 span251.n) 2 2 = true := by decide +kernel
theorem span251_clear : span251.part (tinyAt true kappa 58 span251.n) 0 span251.count = true :=
  Span.join span251_clear_0 span251_clear_1 rfl rfl
theorem span252_clear_0 : span252.part (tinyAt true kappa 57 span252.n) 0 2 = true := by decide +kernel
theorem span252_clear_1 : span252.part (tinyAt true kappa 57 span252.n) 2 2 = true := by decide +kernel
theorem span252_clear : span252.part (tinyAt true kappa 57 span252.n) 0 span252.count = true :=
  Span.join span252_clear_0 span252_clear_1 rfl rfl

end AsIf.Logerfc
