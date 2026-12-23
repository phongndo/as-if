import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 16. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span143_clear : span143.part (mishAt false span143.n span143.n) 0 span143.count = true := by decide +kernel
theorem span144_clear : span144.part (mishAt false span144.n span144.n) 0 span144.count = true := by decide +kernel
theorem span145_clear : span145.part (mishAt false span145.n span145.n) 0 span145.count = true := by decide +kernel
theorem span146_clear_0 : span146.part (mishAt false span146.n span146.n) 0 8 = true := by decide +kernel
theorem span146_clear_1 : span146.part (mishAt false span146.n span146.n) 8 8 = true := by decide +kernel
theorem span146_clear : span146.part (mishAt false span146.n span146.n) 0 span146.count = true :=
  Span.join span146_clear_0 span146_clear_1 rfl rfl
theorem span147_clear_0 : span147.part (mishAt false span147.n span147.n) 0 8 = true := by decide +kernel
theorem span147_clear_1 : span147.part (mishAt false span147.n span147.n) 8 8 = true := by decide +kernel
theorem span147_clear : span147.part (mishAt false span147.n span147.n) 0 span147.count = true :=
  Span.join span147_clear_0 span147_clear_1 rfl rfl
theorem span148_clear_0 : span148.part (mishAt false span148.n span148.n) 0 5 = true := by decide +kernel
theorem span148_clear_1 : span148.part (mishAt false span148.n span148.n) 5 5 = true := by decide +kernel
theorem span148_clear : span148.part (mishAt false span148.n span148.n) 0 span148.count = true :=
  Span.join span148_clear_0 span148_clear_1 rfl rfl
theorem span149_clear : span149.part (mishAt false span149.n span149.n) 0 span149.count = true := by decide +kernel
theorem span150_clear : span150.part (mishAt false span150.n span150.n) 0 span150.count = true := by decide +kernel
theorem span151_clear : span151.part (mishAt false span151.n span151.n) 0 span151.count = true := by decide +kernel
theorem span152_clear : span152.part (mishAt false span152.n span152.n) 0 span152.count = true := by decide +kernel
theorem span153_clear_0 : span153.part (mishAt false span153.n span153.n) 0 8 = true := by decide +kernel
theorem span153_clear_1 : span153.part (mishAt false span153.n span153.n) 8 8 = true := by decide +kernel
theorem span153_clear : span153.part (mishAt false span153.n span153.n) 0 span153.count = true :=
  Span.join span153_clear_0 span153_clear_1 rfl rfl
theorem span154_clear_0 : span154.part (mishAt false span154.n span154.n) 0 8 = true := by decide +kernel
theorem span154_clear_1 : span154.part (mishAt false span154.n span154.n) 8 8 = true := by decide +kernel
theorem span154_clear : span154.part (mishAt false span154.n span154.n) 0 span154.count = true :=
  Span.join span154_clear_0 span154_clear_1 rfl rfl
theorem span155_clear_0 : span155.part (mishAt false span155.n span155.n) 0 5 = true := by decide +kernel
theorem span155_clear_1 : span155.part (mishAt false span155.n span155.n) 5 5 = true := by decide +kernel
theorem span155_clear : span155.part (mishAt false span155.n span155.n) 0 span155.count = true :=
  Span.join span155_clear_0 span155_clear_1 rfl rfl
theorem span156_clear : span156.part (mishAt false span156.n span156.n) 0 span156.count = true := by decide +kernel
theorem span157_clear : span157.part (mishAt false span157.n span157.n) 0 span157.count = true := by decide +kernel
theorem span158_clear : span158.part (mishAt false span158.n span158.n) 0 span158.count = true := by decide +kernel

end AsIf.Mish
