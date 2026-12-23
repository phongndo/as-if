import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 18. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span175_clear_0 : span175.part (mishAt false span175.n span175.n) 0 8 = true := by decide +kernel
theorem span175_clear_1 : span175.part (mishAt false span175.n span175.n) 8 8 = true := by decide +kernel
theorem span175_clear : span175.part (mishAt false span175.n span175.n) 0 span175.count = true :=
  Span.join span175_clear_0 span175_clear_1 rfl rfl
theorem span176_clear_0 : span176.part (mishAt false span176.n span176.n) 0 5 = true := by decide +kernel
theorem span176_clear_1 : span176.part (mishAt false span176.n span176.n) 5 5 = true := by decide +kernel
theorem span176_clear : span176.part (mishAt false span176.n span176.n) 0 span176.count = true :=
  Span.join span176_clear_0 span176_clear_1 rfl rfl
theorem span177_clear : span177.part (mishAt false span177.n span177.n) 0 span177.count = true := by decide +kernel
theorem span178_clear : span178.part (mishAt false span178.n span178.n) 0 span178.count = true := by decide +kernel
theorem span179_clear_0 : span179.part (mishAt false span179.n span179.n) 0 5 = true := by decide +kernel
theorem span179_clear_1 : span179.part (mishAt false span179.n span179.n) 5 5 = true := by decide +kernel
theorem span179_clear : span179.part (mishAt false span179.n span179.n) 0 span179.count = true :=
  Span.join span179_clear_0 span179_clear_1 rfl rfl
theorem span180_clear : span180.part (mishAt false span180.n span180.n) 0 span180.count = true := by decide +kernel
theorem span181_clear : span181.part (mishAt false span181.n span181.n) 0 span181.count = true := by decide +kernel
theorem span182_clear : span182.part (mishAt false span182.n span182.n) 0 span182.count = true := by decide +kernel
theorem span183_clear_0 : span183.part (mishAt false span183.n span183.n) 0 8 = true := by decide +kernel
theorem span183_clear_1 : span183.part (mishAt false span183.n span183.n) 8 8 = true := by decide +kernel
theorem span183_clear : span183.part (mishAt false span183.n span183.n) 0 span183.count = true :=
  Span.join span183_clear_0 span183_clear_1 rfl rfl
theorem span184_clear_0 : span184.part (mishAt false span184.n span184.n) 0 8 = true := by decide +kernel
theorem span184_clear_1 : span184.part (mishAt false span184.n span184.n) 8 8 = true := by decide +kernel
theorem span184_clear : span184.part (mishAt false span184.n span184.n) 0 span184.count = true :=
  Span.join span184_clear_0 span184_clear_1 rfl rfl
theorem span185_clear_0 : span185.part (mishAt false span185.n span185.n) 0 8 = true := by decide +kernel
theorem span185_clear_1 : span185.part (mishAt false span185.n span185.n) 8 8 = true := by decide +kernel
theorem span185_clear : span185.part (mishAt false span185.n span185.n) 0 span185.count = true :=
  Span.join span185_clear_0 span185_clear_1 rfl rfl
theorem span186_clear_0 : span186.part (mishAt false span186.n span186.n) 0 8 = true := by decide +kernel
theorem span186_clear_1 : span186.part (mishAt false span186.n span186.n) 8 8 = true := by decide +kernel
theorem span186_clear : span186.part (mishAt false span186.n span186.n) 0 span186.count = true :=
  Span.join span186_clear_0 span186_clear_1 rfl rfl
theorem span187_clear_0 : span187.part (mishAt false span187.n span187.n) 0 8 = true := by decide +kernel
theorem span187_clear_1 : span187.part (mishAt false span187.n span187.n) 8 8 = true := by decide +kernel
theorem span187_clear : span187.part (mishAt false span187.n span187.n) 0 span187.count = true :=
  Span.join span187_clear_0 span187_clear_1 rfl rfl
theorem span188_clear_0 : span188.part (mishAt false span188.n span188.n) 0 8 = true := by decide +kernel
theorem span188_clear_1 : span188.part (mishAt false span188.n span188.n) 8 8 = true := by decide +kernel
theorem span188_clear : span188.part (mishAt false span188.n span188.n) 0 span188.count = true :=
  Span.join span188_clear_0 span188_clear_1 rfl rfl
theorem span189_clear_0 : span189.part (mishAt false span189.n span189.n) 0 8 = true := by decide +kernel
theorem span189_clear_1 : span189.part (mishAt false span189.n span189.n) 8 8 = true := by decide +kernel
theorem span189_clear : span189.part (mishAt false span189.n span189.n) 0 span189.count = true :=
  Span.join span189_clear_0 span189_clear_1 rfl rfl
theorem span190_clear_0 : span190.part (mishAt false span190.n span190.n) 0 8 = true := by decide +kernel
theorem span190_clear_1 : span190.part (mishAt false span190.n span190.n) 8 8 = true := by decide +kernel
theorem span190_clear : span190.part (mishAt false span190.n span190.n) 0 span190.count = true :=
  Span.join span190_clear_0 span190_clear_1 rfl rfl

end AsIf.Mish
