import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 11. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span234_clear_0 : span234.part (farAt 2 invKappa (2^48) 11 span234.n 8) 0 22 = true := by decide +kernel
theorem span234_clear_1 : span234.part (farAt 2 invKappa (2^48) 11 span234.n 8) 22 22 = true := by decide +kernel
theorem span234_clear_2 : span234.part (farAt 2 invKappa (2^48) 11 span234.n 8) 44 20 = true := by decide +kernel
theorem span234_clear_01 : span234.part (farAt 2 invKappa (2^48) 11 span234.n 8) 0 44 = true :=
  Span.join span234_clear_0 span234_clear_1 rfl rfl
theorem span234_clear : span234.part (farAt 2 invKappa (2^48) 11 span234.n 8) 0 span234.count = true :=
  Span.join span234_clear_01 span234_clear_2 rfl rfl
theorem span235_clear_0 : span235.part (farAt 2 invKappa (2^48) 12 span235.n 8) 0 22 = true := by decide +kernel
theorem span235_clear_1 : span235.part (farAt 2 invKappa (2^48) 12 span235.n 8) 22 22 = true := by decide +kernel
theorem span235_clear_2 : span235.part (farAt 2 invKappa (2^48) 12 span235.n 8) 44 20 = true := by decide +kernel
theorem span235_clear_01 : span235.part (farAt 2 invKappa (2^48) 12 span235.n 8) 0 44 = true :=
  Span.join span235_clear_0 span235_clear_1 rfl rfl
theorem span235_clear : span235.part (farAt 2 invKappa (2^48) 12 span235.n 8) 0 span235.count = true :=
  Span.join span235_clear_01 span235_clear_2 rfl rfl
theorem span236_clear_0 : span236.part (farAt 2 invKappa (2^48) 13 span236.n 8) 0 22 = true := by decide +kernel
theorem span236_clear_1 : span236.part (farAt 2 invKappa (2^48) 13 span236.n 8) 22 22 = true := by decide +kernel
theorem span236_clear_2 : span236.part (farAt 2 invKappa (2^48) 13 span236.n 8) 44 20 = true := by decide +kernel
theorem span236_clear_01 : span236.part (farAt 2 invKappa (2^48) 13 span236.n 8) 0 44 = true :=
  Span.join span236_clear_0 span236_clear_1 rfl rfl
theorem span236_clear : span236.part (farAt 2 invKappa (2^48) 13 span236.n 8) 0 span236.count = true :=
  Span.join span236_clear_01 span236_clear_2 rfl rfl
theorem span237_clear_0 : span237.part (farAt 2 invKappa (2^48) 14 span237.n 8) 0 22 = true := by decide +kernel
theorem span237_clear_1 : span237.part (farAt 2 invKappa (2^48) 14 span237.n 8) 22 22 = true := by decide +kernel
theorem span237_clear_2 : span237.part (farAt 2 invKappa (2^48) 14 span237.n 8) 44 20 = true := by decide +kernel
theorem span237_clear_01 : span237.part (farAt 2 invKappa (2^48) 14 span237.n 8) 0 44 = true :=
  Span.join span237_clear_0 span237_clear_1 rfl rfl
theorem span237_clear : span237.part (farAt 2 invKappa (2^48) 14 span237.n 8) 0 span237.count = true :=
  Span.join span237_clear_01 span237_clear_2 rfl rfl
theorem span238_clear_0 : span238.part (farAt 2 invKappa (2^48) 15 span238.n 8) 0 22 = true := by decide +kernel
theorem span238_clear_1 : span238.part (farAt 2 invKappa (2^48) 15 span238.n 8) 22 22 = true := by decide +kernel
theorem span238_clear_2 : span238.part (farAt 2 invKappa (2^48) 15 span238.n 8) 44 20 = true := by decide +kernel
theorem span238_clear_01 : span238.part (farAt 2 invKappa (2^48) 15 span238.n 8) 0 44 = true :=
  Span.join span238_clear_0 span238_clear_1 rfl rfl
theorem span238_clear : span238.part (farAt 2 invKappa (2^48) 15 span238.n 8) 0 span238.count = true :=
  Span.join span238_clear_01 span238_clear_2 rfl rfl
theorem span239_clear_0 : span239.part (farAt 2 invKappa (2^48) 16 span239.n 8) 0 22 = true := by decide +kernel
theorem span239_clear_1 : span239.part (farAt 2 invKappa (2^48) 16 span239.n 8) 22 22 = true := by decide +kernel
theorem span239_clear_2 : span239.part (farAt 2 invKappa (2^48) 16 span239.n 8) 44 20 = true := by decide +kernel
theorem span239_clear_01 : span239.part (farAt 2 invKappa (2^48) 16 span239.n 8) 0 44 = true :=
  Span.join span239_clear_0 span239_clear_1 rfl rfl
theorem span239_clear : span239.part (farAt 2 invKappa (2^48) 16 span239.n 8) 0 span239.count = true :=
  Span.join span239_clear_01 span239_clear_2 rfl rfl
theorem span240_clear_0 : span240.part (farAt 2 invKappa (2^48) 17 span240.n 8) 0 22 = true := by decide +kernel
theorem span240_clear_1 : span240.part (farAt 2 invKappa (2^48) 17 span240.n 8) 22 22 = true := by decide +kernel
theorem span240_clear_2 : span240.part (farAt 2 invKappa (2^48) 17 span240.n 8) 44 20 = true := by decide +kernel
theorem span240_clear_01 : span240.part (farAt 2 invKappa (2^48) 17 span240.n 8) 0 44 = true :=
  Span.join span240_clear_0 span240_clear_1 rfl rfl
theorem span240_clear : span240.part (farAt 2 invKappa (2^48) 17 span240.n 8) 0 span240.count = true :=
  Span.join span240_clear_01 span240_clear_2 rfl rfl
theorem span241_clear_0 : span241.part (farAt 2 invKappa (2^48) 18 span241.n 8) 0 22 = true := by decide +kernel
theorem span241_clear_1 : span241.part (farAt 2 invKappa (2^48) 18 span241.n 8) 22 22 = true := by decide +kernel
theorem span241_clear_2 : span241.part (farAt 2 invKappa (2^48) 18 span241.n 8) 44 20 = true := by decide +kernel
theorem span241_clear_01 : span241.part (farAt 2 invKappa (2^48) 18 span241.n 8) 0 44 = true :=
  Span.join span241_clear_0 span241_clear_1 rfl rfl
theorem span241_clear : span241.part (farAt 2 invKappa (2^48) 18 span241.n 8) 0 span241.count = true :=
  Span.join span241_clear_01 span241_clear_2 rfl rfl
theorem span242_clear_0 : span242.part (farAt 2 invKappa (2^48) 19 span242.n 8) 0 22 = true := by decide +kernel
theorem span242_clear_1 : span242.part (farAt 2 invKappa (2^48) 19 span242.n 8) 22 22 = true := by decide +kernel
theorem span242_clear_2 : span242.part (farAt 2 invKappa (2^48) 19 span242.n 8) 44 20 = true := by decide +kernel
theorem span242_clear_01 : span242.part (farAt 2 invKappa (2^48) 19 span242.n 8) 0 44 = true :=
  Span.join span242_clear_0 span242_clear_1 rfl rfl
theorem span242_clear : span242.part (farAt 2 invKappa (2^48) 19 span242.n 8) 0 span242.count = true :=
  Span.join span242_clear_01 span242_clear_2 rfl rfl

end AsIf.Logerfc
