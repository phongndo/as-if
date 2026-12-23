import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 17. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span159_clear : span159.part (mishAt false span159.n span159.n) 0 span159.count = true := by decide +kernel
theorem span160_clear_0 : span160.part (mishAt false span160.n span160.n) 0 8 = true := by decide +kernel
theorem span160_clear_1 : span160.part (mishAt false span160.n span160.n) 8 8 = true := by decide +kernel
theorem span160_clear : span160.part (mishAt false span160.n span160.n) 0 span160.count = true :=
  Span.join span160_clear_0 span160_clear_1 rfl rfl
theorem span161_clear_0 : span161.part (mishAt false span161.n span161.n) 0 5 = true := by decide +kernel
theorem span161_clear_1 : span161.part (mishAt false span161.n span161.n) 5 5 = true := by decide +kernel
theorem span161_clear : span161.part (mishAt false span161.n span161.n) 0 span161.count = true :=
  Span.join span161_clear_0 span161_clear_1 rfl rfl
theorem span162_clear : span162.part (mishAt false span162.n span162.n) 0 span162.count = true := by decide +kernel
theorem span163_clear : span163.part (mishAt false span163.n span163.n) 0 span163.count = true := by decide +kernel
theorem span164_clear : span164.part (mishAt false span164.n span164.n) 0 span164.count = true := by decide +kernel
theorem span165_clear_0 : span165.part (mishAt false span165.n span165.n) 0 5 = true := by decide +kernel
theorem span165_clear_1 : span165.part (mishAt false span165.n span165.n) 5 5 = true := by decide +kernel
theorem span165_clear : span165.part (mishAt false span165.n span165.n) 0 span165.count = true :=
  Span.join span165_clear_0 span165_clear_1 rfl rfl
theorem span166_clear : span166.part (mishAt false span166.n span166.n) 0 span166.count = true := by decide +kernel
theorem span167_clear : span167.part (mishAt false span167.n span167.n) 0 span167.count = true := by decide +kernel
theorem span168_clear_0 : span168.part (mishAt false span168.n span168.n) 0 5 = true := by decide +kernel
theorem span168_clear_1 : span168.part (mishAt false span168.n span168.n) 5 5 = true := by decide +kernel
theorem span168_clear : span168.part (mishAt false span168.n span168.n) 0 span168.count = true :=
  Span.join span168_clear_0 span168_clear_1 rfl rfl
theorem span169_clear : span169.part (mishAt false span169.n span169.n) 0 span169.count = true := by decide +kernel
theorem span170_clear : span170.part (mishAt false span170.n span170.n) 0 span170.count = true := by decide +kernel
theorem span171_clear : span171.part (mishAt false span171.n span171.n) 0 span171.count = true := by decide +kernel
theorem span172_clear : span172.part (mishAt false span172.n span172.n) 0 span172.count = true := by decide +kernel
theorem span173_clear : span173.part (mishAt false span173.n span173.n) 0 span173.count = true := by decide +kernel
theorem span174_clear_0 : span174.part (mishAt false span174.n span174.n) 0 8 = true := by decide +kernel
theorem span174_clear_1 : span174.part (mishAt false span174.n span174.n) 8 8 = true := by decide +kernel
theorem span174_clear : span174.part (mishAt false span174.n span174.n) 0 span174.count = true :=
  Span.join span174_clear_0 span174_clear_1 rfl rfl

end AsIf.Mish
