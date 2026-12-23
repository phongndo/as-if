import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 11. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span170_clear_0 : span170.part (geluAt false span170.n span170.n) 0 8 = true := by decide +kernel
theorem span170_clear_1 : span170.part (geluAt false span170.n span170.n) 8 8 = true := by decide +kernel
theorem span170_clear : span170.part (geluAt false span170.n span170.n) 0 span170.count = true :=
  Span.join span170_clear_0 span170_clear_1 rfl rfl
theorem span171_clear_0 : span171.part (geluAt false span171.n span171.n) 0 8 = true := by decide +kernel
theorem span171_clear_1 : span171.part (geluAt false span171.n span171.n) 8 7 = true := by decide +kernel
theorem span171_clear : span171.part (geluAt false span171.n span171.n) 0 span171.count = true :=
  Span.join span171_clear_0 span171_clear_1 rfl rfl
theorem span172_clear : span172.part (geluAt false span172.n span172.n) 0 span172.count = true := by decide +kernel
theorem span173_clear : span173.part (geluAt false span173.n span173.n) 0 span173.count = true := by decide +kernel
theorem span174_clear_0 : span174.part (geluAt false span174.n span174.n) 0 8 = true := by decide +kernel
theorem span174_clear_1 : span174.part (geluAt false span174.n span174.n) 8 8 = true := by decide +kernel
theorem span174_clear : span174.part (geluAt false span174.n span174.n) 0 span174.count = true :=
  Span.join span174_clear_0 span174_clear_1 rfl rfl
theorem span175_clear_0 : span175.part (geluAt false span175.n span175.n) 0 8 = true := by decide +kernel
theorem span175_clear_1 : span175.part (geluAt false span175.n span175.n) 8 7 = true := by decide +kernel
theorem span175_clear : span175.part (geluAt false span175.n span175.n) 0 span175.count = true :=
  Span.join span175_clear_0 span175_clear_1 rfl rfl
theorem span176_clear : span176.part (geluAt false span176.n span176.n) 0 span176.count = true := by decide +kernel
theorem span177_clear : span177.part (geluAt false span177.n span177.n) 0 span177.count = true := by decide +kernel
theorem span178_clear : span178.part (geluAt false span178.n span178.n) 0 span178.count = true := by decide +kernel
theorem span179_clear_0 : span179.part (geluAt false span179.n span179.n) 0 8 = true := by decide +kernel
theorem span179_clear_1 : span179.part (geluAt false span179.n span179.n) 8 8 = true := by decide +kernel
theorem span179_clear : span179.part (geluAt false span179.n span179.n) 0 span179.count = true :=
  Span.join span179_clear_0 span179_clear_1 rfl rfl
theorem span180_clear_0 : span180.part (geluAt false span180.n span180.n) 0 8 = true := by decide +kernel
theorem span180_clear_1 : span180.part (geluAt false span180.n span180.n) 8 8 = true := by decide +kernel
theorem span180_clear : span180.part (geluAt false span180.n span180.n) 0 span180.count = true :=
  Span.join span180_clear_0 span180_clear_1 rfl rfl
theorem span181_clear_0 : span181.part (geluAt false span181.n span181.n) 0 8 = true := by decide +kernel
theorem span181_clear_1 : span181.part (geluAt false span181.n span181.n) 8 8 = true := by decide +kernel
theorem span181_clear : span181.part (geluAt false span181.n span181.n) 0 span181.count = true :=
  Span.join span181_clear_0 span181_clear_1 rfl rfl
theorem span182_clear_0 : span182.part (geluAt false span182.n span182.n) 0 8 = true := by decide +kernel
theorem span182_clear_1 : span182.part (geluAt false span182.n span182.n) 8 8 = true := by decide +kernel
theorem span182_clear : span182.part (geluAt false span182.n span182.n) 0 span182.count = true :=
  Span.join span182_clear_0 span182_clear_1 rfl rfl
theorem span183_clear_0 : span183.part (geluAt false span183.n span183.n) 0 8 = true := by decide +kernel
theorem span183_clear_1 : span183.part (geluAt false span183.n span183.n) 8 8 = true := by decide +kernel
theorem span183_clear : span183.part (geluAt false span183.n span183.n) 0 span183.count = true :=
  Span.join span183_clear_0 span183_clear_1 rfl rfl
theorem span184_clear_0 : span184.part (geluAt false span184.n span184.n) 0 8 = true := by decide +kernel
theorem span184_clear_1 : span184.part (geluAt false span184.n span184.n) 8 8 = true := by decide +kernel
theorem span184_clear : span184.part (geluAt false span184.n span184.n) 0 span184.count = true :=
  Span.join span184_clear_0 span184_clear_1 rfl rfl
theorem span185_clear_0 : span185.part (geluAt false span185.n span185.n) 0 8 = true := by decide +kernel
theorem span185_clear_1 : span185.part (geluAt false span185.n span185.n) 8 8 = true := by decide +kernel
theorem span185_clear : span185.part (geluAt false span185.n span185.n) 0 span185.count = true :=
  Span.join span185_clear_0 span185_clear_1 rfl rfl

end AsIf.GeluTanh
