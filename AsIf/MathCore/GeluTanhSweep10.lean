import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 10. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span146_clear_0 : span146.part (geluAt false span146.n span146.n) 0 7 = true := by decide +kernel
theorem span146_clear_1 : span146.part (geluAt false span146.n span146.n) 7 6 = true := by decide +kernel
theorem span146_clear : span146.part (geluAt false span146.n span146.n) 0 span146.count = true :=
  Span.join span146_clear_0 span146_clear_1 rfl rfl
theorem span147_clear : span147.part (geluAt false span147.n span147.n) 0 span147.count = true := by decide +kernel
theorem span148_clear : span148.part (geluAt false span148.n span148.n) 0 span148.count = true := by decide +kernel
theorem span149_clear : span149.part (geluAt false span149.n span149.n) 0 span149.count = true := by decide +kernel
theorem span150_clear_0 : span150.part (geluAt false span150.n span150.n) 0 7 = true := by decide +kernel
theorem span150_clear_1 : span150.part (geluAt false span150.n span150.n) 7 7 = true := by decide +kernel
theorem span150_clear : span150.part (geluAt false span150.n span150.n) 0 span150.count = true :=
  Span.join span150_clear_0 span150_clear_1 rfl rfl
theorem span151_clear : span151.part (geluAt false span151.n span151.n) 0 span151.count = true := by decide +kernel
theorem span152_clear : span152.part (geluAt false span152.n span152.n) 0 span152.count = true := by decide +kernel
theorem span153_clear_0 : span153.part (geluAt false span153.n span153.n) 0 8 = true := by decide +kernel
theorem span153_clear_1 : span153.part (geluAt false span153.n span153.n) 8 7 = true := by decide +kernel
theorem span153_clear : span153.part (geluAt false span153.n span153.n) 0 span153.count = true :=
  Span.join span153_clear_0 span153_clear_1 rfl rfl
theorem span154_clear : span154.part (geluAt false span154.n span154.n) 0 span154.count = true := by decide +kernel
theorem span155_clear : span155.part (geluAt false span155.n span155.n) 0 span155.count = true := by decide +kernel
theorem span156_clear : span156.part (geluAt false span156.n span156.n) 0 span156.count = true := by decide +kernel
theorem span157_clear : span157.part (geluAt false span157.n span157.n) 0 span157.count = true := by decide +kernel
theorem span158_clear_0 : span158.part (geluAt false span158.n span158.n) 0 8 = true := by decide +kernel
theorem span158_clear_1 : span158.part (geluAt false span158.n span158.n) 8 7 = true := by decide +kernel
theorem span158_clear : span158.part (geluAt false span158.n span158.n) 0 span158.count = true :=
  Span.join span158_clear_0 span158_clear_1 rfl rfl
theorem span159_clear : span159.part (geluAt false span159.n span159.n) 0 span159.count = true := by decide +kernel
theorem span160_clear : span160.part (geluAt false span160.n span160.n) 0 span160.count = true := by decide +kernel
theorem span161_clear_0 : span161.part (geluAt false span161.n span161.n) 0 8 = true := by decide +kernel
theorem span161_clear_1 : span161.part (geluAt false span161.n span161.n) 8 7 = true := by decide +kernel
theorem span161_clear : span161.part (geluAt false span161.n span161.n) 0 span161.count = true :=
  Span.join span161_clear_0 span161_clear_1 rfl rfl
theorem span162_clear : span162.part (geluAt false span162.n span162.n) 0 span162.count = true := by decide +kernel
theorem span163_clear : span163.part (geluAt false span163.n span163.n) 0 span163.count = true := by decide +kernel
theorem span164_clear : span164.part (geluAt false span164.n span164.n) 0 span164.count = true := by decide +kernel
theorem span165_clear_0 : span165.part (geluAt false span165.n span165.n) 0 8 = true := by decide +kernel
theorem span165_clear_1 : span165.part (geluAt false span165.n span165.n) 8 7 = true := by decide +kernel
theorem span165_clear : span165.part (geluAt false span165.n span165.n) 0 span165.count = true :=
  Span.join span165_clear_0 span165_clear_1 rfl rfl
theorem span166_clear : span166.part (geluAt false span166.n span166.n) 0 span166.count = true := by decide +kernel
theorem span167_clear : span167.part (geluAt false span167.n span167.n) 0 span167.count = true := by decide +kernel
theorem span168_clear : span168.part (geluAt false span168.n span168.n) 0 span168.count = true := by decide +kernel
theorem span169_clear : span169.part (geluAt false span169.n span169.n) 0 span169.count = true := by decide +kernel

end AsIf.GeluTanh
