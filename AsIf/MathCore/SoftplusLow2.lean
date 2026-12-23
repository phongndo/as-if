import AsIf.MathCore.SoftplusMain

/-! `softplusf` for `x ≤ -38`: no midpoint lies between `log(1 + e^x)` and `e^x`. Part 2. -/

namespace AsIf.Softplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def low1 : Span := ⟨18, -16777215, -9961471, 2^73, -4096, 1665, 4294967296, 6, 12, 88, true,
    []⟩

theorem low1_clear_0 : low1.part (softplusAt low1.n 6 8) 0 238 = true := by decide +kernel
theorem low1_clear_1 : low1.part (softplusAt low1.n 6 8) 238 238 = true := by decide +kernel
theorem low1_clear_2 : low1.part (softplusAt low1.n 6 8) 476 238 = true := by decide +kernel
theorem low1_clear_3 : low1.part (softplusAt low1.n 6 8) 714 238 = true := by decide +kernel
theorem low1_clear_4 : low1.part (softplusAt low1.n 6 8) 952 238 = true := by decide +kernel
theorem low1_clear_5 : low1.part (softplusAt low1.n 6 8) 1190 238 = true := by decide +kernel
theorem low1_clear_6 : low1.part (softplusAt low1.n 6 8) 1428 237 = true := by decide +kernel
theorem low1_clear_01 : low1.part (softplusAt low1.n 6 8) 0 476 = true :=
  Span.join low1_clear_0 low1_clear_1 rfl rfl
theorem low1_clear_02 : low1.part (softplusAt low1.n 6 8) 0 714 = true :=
  Span.join low1_clear_01 low1_clear_2 rfl rfl
theorem low1_clear_03 : low1.part (softplusAt low1.n 6 8) 0 952 = true :=
  Span.join low1_clear_02 low1_clear_3 rfl rfl
theorem low1_clear_04 : low1.part (softplusAt low1.n 6 8) 0 1190 = true :=
  Span.join low1_clear_03 low1_clear_4 rfl rfl
theorem low1_clear_05 : low1.part (softplusAt low1.n 6 8) 0 1428 = true :=
  Span.join low1_clear_04 low1_clear_5 rfl rfl
theorem low1_clear : low1.part (softplusAt low1.n 6 8) 0 low1.count = true :=
  Span.join low1_clear_05 low1_clear_6 rfl rfl

end AsIf.Softplus
