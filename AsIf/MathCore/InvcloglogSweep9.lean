import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 9. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span48_clear_0 : span48.part (cloglogAt span48.n span48.n 8) 0 9 = true := by decide +kernel
theorem span48_clear_1 : span48.part (cloglogAt span48.n span48.n 8) 9 8 = true := by decide +kernel
theorem span48_clear : span48.part (cloglogAt span48.n span48.n 8) 0 span48.count = true :=
  Span.join span48_clear_0 span48_clear_1 rfl rfl
theorem span49_clear_0 : span49.part (cloglogAt span49.n span49.n 8) 0 9 = true := by decide +kernel
theorem span49_clear_1 : span49.part (cloglogAt span49.n span49.n 8) 9 8 = true := by decide +kernel
theorem span49_clear : span49.part (cloglogAt span49.n span49.n 8) 0 span49.count = true :=
  Span.join span49_clear_0 span49_clear_1 rfl rfl
theorem span50_clear_0 : span50.part (cloglogAt span50.n span50.n 8) 0 9 = true := by decide +kernel
theorem span50_clear_1 : span50.part (cloglogAt span50.n span50.n 8) 9 8 = true := by decide +kernel
theorem span50_clear : span50.part (cloglogAt span50.n span50.n 8) 0 span50.count = true :=
  Span.join span50_clear_0 span50_clear_1 rfl rfl
theorem span51_clear_0 : span51.part (cloglogAt span51.n span51.n 8) 0 9 = true := by decide +kernel
theorem span51_clear_1 : span51.part (cloglogAt span51.n span51.n 8) 9 8 = true := by decide +kernel
theorem span51_clear : span51.part (cloglogAt span51.n span51.n 8) 0 span51.count = true :=
  Span.join span51_clear_0 span51_clear_1 rfl rfl
theorem span52_clear_0 : span52.part (cloglogAt span52.n span52.n 8) 0 9 = true := by decide +kernel
theorem span52_clear_1 : span52.part (cloglogAt span52.n span52.n 8) 9 8 = true := by decide +kernel
theorem span52_clear : span52.part (cloglogAt span52.n span52.n 8) 0 span52.count = true :=
  Span.join span52_clear_0 span52_clear_1 rfl rfl
theorem span53_clear_0 : span53.part (cloglogAt span53.n span53.n 8) 0 9 = true := by decide +kernel
theorem span53_clear_1 : span53.part (cloglogAt span53.n span53.n 8) 9 8 = true := by decide +kernel
theorem span53_clear : span53.part (cloglogAt span53.n span53.n 8) 0 span53.count = true :=
  Span.join span53_clear_0 span53_clear_1 rfl rfl
theorem span54_clear_0 : span54.part (cloglogAt span54.n span54.n 8) 0 9 = true := by decide +kernel
theorem span54_clear_1 : span54.part (cloglogAt span54.n span54.n 8) 9 8 = true := by decide +kernel
theorem span54_clear : span54.part (cloglogAt span54.n span54.n 8) 0 span54.count = true :=
  Span.join span54_clear_0 span54_clear_1 rfl rfl
theorem span55_clear_0 : span55.part (cloglogAt span55.n span55.n 8) 0 9 = true := by decide +kernel
theorem span55_clear_1 : span55.part (cloglogAt span55.n span55.n 8) 9 8 = true := by decide +kernel
theorem span55_clear : span55.part (cloglogAt span55.n span55.n 8) 0 span55.count = true :=
  Span.join span55_clear_0 span55_clear_1 rfl rfl
theorem span56_clear_0 : span56.part (cloglogAt span56.n span56.n 8) 0 9 = true := by decide +kernel
theorem span56_clear_1 : span56.part (cloglogAt span56.n span56.n 8) 9 8 = true := by decide +kernel
theorem span56_clear : span56.part (cloglogAt span56.n span56.n 8) 0 span56.count = true :=
  Span.join span56_clear_0 span56_clear_1 rfl rfl
theorem span57_clear_0 : span57.part (cloglogAt span57.n span57.n 8) 0 9 = true := by decide +kernel
theorem span57_clear_1 : span57.part (cloglogAt span57.n span57.n 8) 9 8 = true := by decide +kernel
theorem span57_clear : span57.part (cloglogAt span57.n span57.n 8) 0 span57.count = true :=
  Span.join span57_clear_0 span57_clear_1 rfl rfl

end AsIf.Invcloglog
