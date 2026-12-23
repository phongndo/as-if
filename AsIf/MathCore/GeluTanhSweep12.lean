import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 12. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span186_clear_0 : span186.part (geluAt false span186.n span186.n) 0 8 = true := by decide +kernel
theorem span186_clear_1 : span186.part (geluAt false span186.n span186.n) 8 8 = true := by decide +kernel
theorem span186_clear : span186.part (geluAt false span186.n span186.n) 0 span186.count = true :=
  Span.join span186_clear_0 span186_clear_1 rfl rfl
theorem span187_clear_0 : span187.part (geluAt false span187.n span187.n) 0 8 = true := by decide +kernel
theorem span187_clear_1 : span187.part (geluAt false span187.n span187.n) 8 8 = true := by decide +kernel
theorem span187_clear : span187.part (geluAt false span187.n span187.n) 0 span187.count = true :=
  Span.join span187_clear_0 span187_clear_1 rfl rfl
theorem span188_clear_0 : span188.part (geluAt false span188.n span188.n) 0 8 = true := by decide +kernel
theorem span188_clear_1 : span188.part (geluAt false span188.n span188.n) 8 7 = true := by decide +kernel
theorem span188_clear : span188.part (geluAt false span188.n span188.n) 0 span188.count = true :=
  Span.join span188_clear_0 span188_clear_1 rfl rfl
theorem span189_clear : span189.part (geluAt false span189.n span189.n) 0 span189.count = true := by decide +kernel
theorem span190_clear_0 : span190.part (geluAt false span190.n span190.n) 0 8 = true := by decide +kernel
theorem span190_clear_1 : span190.part (geluAt false span190.n span190.n) 8 8 = true := by decide +kernel
theorem span190_clear : span190.part (geluAt false span190.n span190.n) 0 span190.count = true :=
  Span.join span190_clear_0 span190_clear_1 rfl rfl
theorem span191_clear_0 : span191.part (geluAt false span191.n span191.n) 0 8 = true := by decide +kernel
theorem span191_clear_1 : span191.part (geluAt false span191.n span191.n) 8 8 = true := by decide +kernel
theorem span191_clear : span191.part (geluAt false span191.n span191.n) 0 span191.count = true :=
  Span.join span191_clear_0 span191_clear_1 rfl rfl

end AsIf.GeluTanh
