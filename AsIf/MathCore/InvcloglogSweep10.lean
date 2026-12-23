import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 10. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span58_clear_0 : span58.part (cloglogAt span58.n span58.n 8) 0 9 = true := by decide +kernel
theorem span58_clear_1 : span58.part (cloglogAt span58.n span58.n 8) 9 8 = true := by decide +kernel
theorem span58_clear : span58.part (cloglogAt span58.n span58.n 8) 0 span58.count = true :=
  Span.join span58_clear_0 span58_clear_1 rfl rfl
theorem span59_clear_0 : span59.part (cloglogAt span59.n span59.n 8) 0 256 = true := by decide +kernel
theorem span59_clear_1 : span59.part (cloglogAt span59.n span59.n 8) 256 256 = true := by decide +kernel
theorem span59_clear : span59.part (cloglogAt span59.n span59.n 8) 0 span59.count = true :=
  Span.join span59_clear_0 span59_clear_1 rfl rfl
theorem span60_clear_0 : span60.part (cloglogAt span60.n span60.n 8) 0 256 = true := by decide +kernel
theorem span60_clear_1 : span60.part (cloglogAt span60.n span60.n 8) 256 256 = true := by decide +kernel
theorem span60_clear_2 : span60.part (cloglogAt span60.n span60.n 8) 512 256 = true := by decide +kernel
theorem span60_clear_3 : span60.part (cloglogAt span60.n span60.n 8) 768 256 = true := by decide +kernel
theorem span60_clear_01 : span60.part (cloglogAt span60.n span60.n 8) 0 512 = true :=
  Span.join span60_clear_0 span60_clear_1 rfl rfl
theorem span60_clear_02 : span60.part (cloglogAt span60.n span60.n 8) 0 768 = true :=
  Span.join span60_clear_01 span60_clear_2 rfl rfl
theorem span60_clear : span60.part (cloglogAt span60.n span60.n 8) 0 span60.count = true :=
  Span.join span60_clear_02 span60_clear_3 rfl rfl
theorem span61_clear_0 : span61.part (cloglogAt span61.n span61.n 8) 0 8 = true := by decide +kernel
theorem span61_clear_1 : span61.part (cloglogAt span61.n span61.n 8) 8 8 = true := by decide +kernel
theorem span61_clear_2 : span61.part (cloglogAt span61.n span61.n 8) 16 8 = true := by decide +kernel
theorem span61_clear_3 : span61.part (cloglogAt span61.n span61.n 8) 24 8 = true := by decide +kernel
theorem span61_clear_01 : span61.part (cloglogAt span61.n span61.n 8) 0 16 = true :=
  Span.join span61_clear_0 span61_clear_1 rfl rfl
theorem span61_clear_02 : span61.part (cloglogAt span61.n span61.n 8) 0 24 = true :=
  Span.join span61_clear_01 span61_clear_2 rfl rfl
theorem span61_clear : span61.part (cloglogAt span61.n span61.n 8) 0 span61.count = true :=
  Span.join span61_clear_02 span61_clear_3 rfl rfl
theorem span62_clear_0 : span62.part (cloglogAt span62.n span62.n 8) 0 8 = true := by decide +kernel
theorem span62_clear_1 : span62.part (cloglogAt span62.n span62.n 8) 8 8 = true := by decide +kernel
theorem span62_clear : span62.part (cloglogAt span62.n span62.n 8) 0 span62.count = true :=
  Span.join span62_clear_0 span62_clear_1 rfl rfl
theorem span63_clear_0 : span63.part (cloglogAt span63.n span63.n 8) 0 8 = true := by decide +kernel
theorem span63_clear_1 : span63.part (cloglogAt span63.n span63.n 8) 8 8 = true := by decide +kernel
theorem span63_clear : span63.part (cloglogAt span63.n span63.n 8) 0 span63.count = true :=
  Span.join span63_clear_0 span63_clear_1 rfl rfl

end AsIf.Invcloglog
