import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! Sweeps of `sigmoidf`, part 6. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span20_clear_0 : span20.part (sigmoidAt span20.n span20.n) 0 9 = true := by decide +kernel
theorem span20_clear_1 : span20.part (sigmoidAt span20.n span20.n) 9 8 = true := by decide +kernel
theorem span20_clear : span20.part (sigmoidAt span20.n span20.n) 0 span20.count = true :=
  Span.join span20_clear_0 span20_clear_1 rfl rfl
theorem span21_clear_0 : span21.part (sigmoidAt span21.n span21.n) 0 9 = true := by decide +kernel
theorem span21_clear_1 : span21.part (sigmoidAt span21.n span21.n) 9 8 = true := by decide +kernel
theorem span21_clear : span21.part (sigmoidAt span21.n span21.n) 0 span21.count = true :=
  Span.join span21_clear_0 span21_clear_1 rfl rfl
theorem span22_clear_0 : span22.part (sigmoidAt span22.n span22.n) 0 9 = true := by decide +kernel
theorem span22_clear_1 : span22.part (sigmoidAt span22.n span22.n) 9 8 = true := by decide +kernel
theorem span22_clear : span22.part (sigmoidAt span22.n span22.n) 0 span22.count = true :=
  Span.join span22_clear_0 span22_clear_1 rfl rfl
theorem span23_clear_0 : span23.part (sigmoidAt span23.n span23.n) 0 9 = true := by decide +kernel
theorem span23_clear_1 : span23.part (sigmoidAt span23.n span23.n) 9 8 = true := by decide +kernel
theorem span23_clear : span23.part (sigmoidAt span23.n span23.n) 0 span23.count = true :=
  Span.join span23_clear_0 span23_clear_1 rfl rfl
theorem span24_clear_0 : span24.part (sigmoidAt span24.n span24.n) 0 9 = true := by decide +kernel
theorem span24_clear_1 : span24.part (sigmoidAt span24.n span24.n) 9 8 = true := by decide +kernel
theorem span24_clear : span24.part (sigmoidAt span24.n span24.n) 0 span24.count = true :=
  Span.join span24_clear_0 span24_clear_1 rfl rfl
theorem span25_clear : span25.part (sigmoidAt span25.n span25.n) 0 span25.count = true := by decide +kernel
theorem span26_clear_0 : span26.part (sigmoidAt span26.n span26.n) 0 256 = true := by decide +kernel
theorem span26_clear_1 : span26.part (sigmoidAt span26.n span26.n) 256 256 = true := by decide +kernel
theorem span26_clear_2 : span26.part (sigmoidAt span26.n span26.n) 512 256 = true := by decide +kernel
theorem span26_clear_3 : span26.part (sigmoidAt span26.n span26.n) 768 256 = true := by decide +kernel
theorem span26_clear_01 : span26.part (sigmoidAt span26.n span26.n) 0 512 = true :=
  Span.join span26_clear_0 span26_clear_1 rfl rfl
theorem span26_clear_02 : span26.part (sigmoidAt span26.n span26.n) 0 768 = true :=
  Span.join span26_clear_01 span26_clear_2 rfl rfl
theorem span26_clear : span26.part (sigmoidAt span26.n span26.n) 0 span26.count = true :=
  Span.join span26_clear_02 span26_clear_3 rfl rfl

end AsIf.Sigmoid1
