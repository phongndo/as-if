import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 24. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span471_clear_0 : span471.part (riseAt kappa span471.n 13) 0 64 = true := by decide +kernel
theorem span471_clear_1 : span471.part (riseAt kappa span471.n 13) 64 64 = true := by decide +kernel
theorem span471_clear : span471.part (riseAt kappa span471.n 13) 0 span471.count = true :=
  Span.join span471_clear_0 span471_clear_1 rfl rfl
theorem span472_clear_0 : span472.part (riseAt kappa span472.n 13) 0 64 = true := by decide +kernel
theorem span472_clear_1 : span472.part (riseAt kappa span472.n 13) 64 64 = true := by decide +kernel
theorem span472_clear : span472.part (riseAt kappa span472.n 13) 0 span472.count = true :=
  Span.join span472_clear_0 span472_clear_1 rfl rfl
theorem span473_clear_0 : span473.part (riseAt kappa span473.n 13) 0 64 = true := by decide +kernel
theorem span473_clear_1 : span473.part (riseAt kappa span473.n 13) 64 64 = true := by decide +kernel
theorem span473_clear : span473.part (riseAt kappa span473.n 13) 0 span473.count = true :=
  Span.join span473_clear_0 span473_clear_1 rfl rfl
theorem span474_clear_0 : span474.part (riseAt kappa span474.n 13) 0 64 = true := by decide +kernel
theorem span474_clear_1 : span474.part (riseAt kappa span474.n 13) 64 64 = true := by decide +kernel
theorem span474_clear : span474.part (riseAt kappa span474.n 13) 0 span474.count = true :=
  Span.join span474_clear_0 span474_clear_1 rfl rfl
theorem span475_clear : span475.part (riseAt kappa span475.n 13) 0 span475.count = true := by decide +kernel
theorem span476_clear_0 : span476.part (riseAt kappa span476.n 13) 0 64 = true := by decide +kernel
theorem span476_clear_1 : span476.part (riseAt kappa span476.n 13) 64 64 = true := by decide +kernel
theorem span476_clear_2 : span476.part (riseAt kappa span476.n 13) 128 64 = true := by decide +kernel
theorem span476_clear_3 : span476.part (riseAt kappa span476.n 13) 192 64 = true := by decide +kernel
theorem span476_clear_4 : span476.part (riseAt kappa span476.n 13) 256 64 = true := by decide +kernel
theorem span476_clear_5 : span476.part (riseAt kappa span476.n 13) 320 64 = true := by decide +kernel
theorem span476_clear_6 : span476.part (riseAt kappa span476.n 13) 384 64 = true := by decide +kernel
theorem span476_clear_7 : span476.part (riseAt kappa span476.n 13) 448 32 = true := by decide +kernel
theorem span476_upto_1 : span476.part (riseAt kappa span476.n 13) 0 128 = true :=
  Span.join span476_clear_0 span476_clear_1 rfl rfl
theorem span476_upto_2 : span476.part (riseAt kappa span476.n 13) 0 192 = true :=
  Span.join span476_upto_1 span476_clear_2 rfl rfl
theorem span476_upto_3 : span476.part (riseAt kappa span476.n 13) 0 256 = true :=
  Span.join span476_upto_2 span476_clear_3 rfl rfl
theorem span476_upto_4 : span476.part (riseAt kappa span476.n 13) 0 320 = true :=
  Span.join span476_upto_3 span476_clear_4 rfl rfl
theorem span476_upto_5 : span476.part (riseAt kappa span476.n 13) 0 384 = true :=
  Span.join span476_upto_4 span476_clear_5 rfl rfl
theorem span476_upto_6 : span476.part (riseAt kappa span476.n 13) 0 448 = true :=
  Span.join span476_upto_5 span476_clear_6 rfl rfl
theorem span476_clear : span476.part (riseAt kappa span476.n 13) 0 span476.count = true :=
  Span.join span476_upto_6 span476_clear_7 rfl rfl

end AsIf.Logerfc
