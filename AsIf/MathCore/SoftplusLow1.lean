import AsIf.MathCore.SoftplusMain

/-! `softplusf` for `x ≤ -38`: no midpoint lies between `log(1 + e^x)` and `e^x`. Part 1. -/

namespace AsIf.Softplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def low0 : Span := ⟨17, -13631487, -8388607, 2^73, -6656, 2561, 4294967296, 6, 11, 83, true,
    [1906791]⟩

theorem low0_clear_0 : low0.part (softplusAt low0.n 6 8) 0 233 = true := by decide +kernel
theorem low0_clear_1 : low0.part (softplusAt low0.n 6 8) 233 233 = true := by decide +kernel
theorem low0_clear_2 : low0.part (softplusAt low0.n 6 8) 466 233 = true := by decide +kernel
theorem low0_clear_3 : low0.part (softplusAt low0.n 6 8) 699 233 = true := by decide +kernel
theorem low0_clear_4 : low0.part (softplusAt low0.n 6 8) 932 233 = true := by decide +kernel
theorem low0_clear_5 : low0.part (softplusAt low0.n 6 8) 1165 233 = true := by decide +kernel
theorem low0_clear_6 : low0.part (softplusAt low0.n 6 8) 1398 233 = true := by decide +kernel
theorem low0_clear_7 : low0.part (softplusAt low0.n 6 8) 1631 233 = true := by decide +kernel
theorem low0_clear_8 : low0.part (softplusAt low0.n 6 8) 1864 233 = true := by decide +kernel
theorem low0_clear_9 : low0.part (softplusAt low0.n 6 8) 2097 233 = true := by decide +kernel
theorem low0_clear_10 : low0.part (softplusAt low0.n 6 8) 2330 231 = true := by decide +kernel
theorem low0_clear_01 : low0.part (softplusAt low0.n 6 8) 0 466 = true :=
  Span.join low0_clear_0 low0_clear_1 rfl rfl
theorem low0_clear_02 : low0.part (softplusAt low0.n 6 8) 0 699 = true :=
  Span.join low0_clear_01 low0_clear_2 rfl rfl
theorem low0_clear_03 : low0.part (softplusAt low0.n 6 8) 0 932 = true :=
  Span.join low0_clear_02 low0_clear_3 rfl rfl
theorem low0_clear_04 : low0.part (softplusAt low0.n 6 8) 0 1165 = true :=
  Span.join low0_clear_03 low0_clear_4 rfl rfl
theorem low0_clear_05 : low0.part (softplusAt low0.n 6 8) 0 1398 = true :=
  Span.join low0_clear_04 low0_clear_5 rfl rfl
theorem low0_clear_06 : low0.part (softplusAt low0.n 6 8) 0 1631 = true :=
  Span.join low0_clear_05 low0_clear_6 rfl rfl
theorem low0_clear_07 : low0.part (softplusAt low0.n 6 8) 0 1864 = true :=
  Span.join low0_clear_06 low0_clear_7 rfl rfl
theorem low0_clear_08 : low0.part (softplusAt low0.n 6 8) 0 2097 = true :=
  Span.join low0_clear_07 low0_clear_8 rfl rfl
theorem low0_clear_09 : low0.part (softplusAt low0.n 6 8) 0 2330 = true :=
  Span.join low0_clear_08 low0_clear_9 rfl rfl
theorem low0_clear : low0.part (softplusAt low0.n 6 8) 0 low0.count = true :=
  Span.join low0_clear_09 low0_clear_10 rfl rfl

end AsIf.Softplus
