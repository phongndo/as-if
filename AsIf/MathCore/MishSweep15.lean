import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 15. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span127_clear_0 : span127.part (mishAt false span127.n span127.n) 0 5 = true := by decide +kernel
theorem span127_clear_1 : span127.part (mishAt false span127.n span127.n) 5 5 = true := by decide +kernel
theorem span127_clear : span127.part (mishAt false span127.n span127.n) 0 span127.count = true :=
  Span.join span127_clear_0 span127_clear_1 rfl rfl
theorem span128_clear : span128.part (mishAt false span128.n span128.n) 0 span128.count = true := by decide +kernel
theorem span129_clear : span129.part (mishAt false span129.n span129.n) 0 span129.count = true := by decide +kernel
theorem span130_clear : span130.part (mishAt false span130.n span130.n) 0 span130.count = true := by decide +kernel
theorem span131_clear : span131.part (mishAt false span131.n span131.n) 0 span131.count = true := by decide +kernel
theorem span132_clear_0 : span132.part (mishAt false span132.n span132.n) 0 5 = true := by decide +kernel
theorem span132_clear_1 : span132.part (mishAt false span132.n span132.n) 5 5 = true := by decide +kernel
theorem span132_clear : span132.part (mishAt false span132.n span132.n) 0 span132.count = true :=
  Span.join span132_clear_0 span132_clear_1 rfl rfl
theorem span133_clear : span133.part (mishAt false span133.n span133.n) 0 span133.count = true := by decide +kernel
theorem span134_clear : span134.part (mishAt false span134.n span134.n) 0 span134.count = true := by decide +kernel
theorem span135_clear : span135.part (mishAt false span135.n span135.n) 0 span135.count = true := by decide +kernel
theorem span136_clear_0 : span136.part (mishAt false span136.n span136.n) 0 5 = true := by decide +kernel
theorem span136_clear_1 : span136.part (mishAt false span136.n span136.n) 5 5 = true := by decide +kernel
theorem span136_clear : span136.part (mishAt false span136.n span136.n) 0 span136.count = true :=
  Span.join span136_clear_0 span136_clear_1 rfl rfl
theorem span137_clear : span137.part (mishAt false span137.n span137.n) 0 span137.count = true := by decide +kernel
theorem span138_clear : span138.part (mishAt false span138.n span138.n) 0 span138.count = true := by decide +kernel
theorem span139_clear : span139.part (mishAt false span139.n span139.n) 0 span139.count = true := by decide +kernel
theorem span140_clear : span140.part (mishAt false span140.n span140.n) 0 span140.count = true := by decide +kernel
theorem span141_clear : span141.part (mishAt false span141.n span141.n) 0 span141.count = true := by decide +kernel
theorem span142_clear_0 : span142.part (mishAt false span142.n span142.n) 0 5 = true := by decide +kernel
theorem span142_clear_1 : span142.part (mishAt false span142.n span142.n) 5 5 = true := by decide +kernel
theorem span142_clear : span142.part (mishAt false span142.n span142.n) 0 span142.count = true :=
  Span.join span142_clear_0 span142_clear_1 rfl rfl

end AsIf.Mish
