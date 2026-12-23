import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 19. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span438_clear : span438.part (riseAt kappa span438.n 13) 0 span438.count = true := by decide +kernel
theorem span439_clear : span439.part (riseAt kappa span439.n 13) 0 span439.count = true := by decide +kernel
theorem span440_clear : span440.part (riseAt kappa span440.n 13) 0 span440.count = true := by decide +kernel
theorem span441_clear : span441.part (riseAt kappa span441.n 13) 0 span441.count = true := by decide +kernel
theorem span442_clear : span442.part (riseAt kappa span442.n 13) 0 span442.count = true := by decide +kernel
theorem span443_clear : span443.part (riseAt kappa span443.n 13) 0 span443.count = true := by decide +kernel
theorem span444_clear : span444.part (riseAt kappa span444.n 13) 0 span444.count = true := by decide +kernel
theorem span445_clear : span445.part (riseAt kappa span445.n 13) 0 span445.count = true := by decide +kernel
theorem span446_clear : span446.part (riseAt kappa span446.n 13) 0 span446.count = true := by decide +kernel
theorem span447_clear : span447.part (riseAt kappa span447.n 13) 0 span447.count = true := by decide +kernel
theorem span448_clear : span448.part (riseAt kappa span448.n 13) 0 span448.count = true := by decide +kernel
theorem span449_clear : span449.part (riseAt kappa span449.n 13) 0 span449.count = true := by decide +kernel
theorem span450_clear : span450.part (riseAt kappa span450.n 13) 0 span450.count = true := by decide +kernel
theorem span451_clear : span451.part (riseAt kappa span451.n 13) 0 span451.count = true := by decide +kernel
theorem span452_clear : span452.part (riseAt kappa span452.n 13) 0 span452.count = true := by decide +kernel
theorem span453_clear : span453.part (riseAt kappa span453.n 13) 0 span453.count = true := by decide +kernel
theorem span454_clear : span454.part (riseAt kappa span454.n 13) 0 span454.count = true := by decide +kernel
theorem span455_clear : span455.part (riseAt kappa span455.n 13) 0 span455.count = true := by decide +kernel
theorem span456_clear : span456.part (riseAt kappa span456.n 13) 0 span456.count = true := by decide +kernel
theorem span457_clear : span457.part (riseAt kappa span457.n 13) 0 span457.count = true := by decide +kernel
theorem span458_clear : span458.part (riseAt kappa span458.n 13) 0 span458.count = true := by decide +kernel
theorem span459_clear : span459.part (riseAt kappa span459.n 13) 0 span459.count = true := by decide +kernel
theorem span460_clear : span460.part (riseAt kappa span460.n 13) 0 span460.count = true := by decide +kernel
theorem span461_clear : span461.part (riseAt kappa span461.n 13) 0 span461.count = true := by decide +kernel
theorem span462_clear : span462.part (riseAt kappa span462.n 13) 0 span462.count = true := by decide +kernel
theorem span463_clear : span463.part (riseAt kappa span463.n 13) 0 span463.count = true := by decide +kernel
theorem span464_clear : span464.part (riseAt kappa span464.n 13) 0 span464.count = true := by decide +kernel
theorem span465_clear_0 : span465.part (riseAt kappa span465.n 13) 0 5 = true := by decide +kernel
theorem span465_clear_1 : span465.part (riseAt kappa span465.n 13) 5 5 = true := by decide +kernel
theorem span465_clear : span465.part (riseAt kappa span465.n 13) 0 span465.count = true :=
  Span.join span465_clear_0 span465_clear_1 rfl rfl
theorem span466_clear : span466.part (riseAt kappa span466.n 13) 0 span466.count = true := by decide +kernel
theorem span467_clear : span467.part (riseAt kappa span467.n 13) 0 span467.count = true := by decide +kernel
theorem span468_clear : span468.part (riseAt kappa span468.n 13) 0 span468.count = true := by decide +kernel
theorem span469_clear : span469.part (riseAt kappa span469.n 13) 0 span469.count = true := by decide +kernel
theorem span470_clear_0 : span470.part (riseAt kappa span470.n 13) 0 8 = true := by decide +kernel
theorem span470_clear_1 : span470.part (riseAt kappa span470.n 13) 8 8 = true := by decide +kernel
theorem span470_clear : span470.part (riseAt kappa span470.n 13) 0 span470.count = true :=
  Span.join span470_clear_0 span470_clear_1 rfl rfl

end AsIf.Logerfc
