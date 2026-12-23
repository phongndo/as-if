import AsIf.MathCore.InvsoftplusRuns

/-! Sweeps of `invsoftplusf`, part 1. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk0_clear_0 : walk0.r.part (backAt walk0.r.g walk0.u walk0.r.n 6 8) 0 134 = true := by decide +kernel
theorem walk0_clear_1 : walk0.r.part (backAt walk0.r.g walk0.u walk0.r.n 6 8) 134 133 = true := by decide +kernel
theorem walk0_clear : walk0.r.part (backAt walk0.r.g walk0.u walk0.r.n 6 8) 0 walk0.r.count = true :=
  Span.join walk0_clear_0 walk0_clear_1 rfl rfl
theorem walk1_clear : walk1.r.part (backAt walk1.r.g walk1.u walk1.r.n 6 8) 0 walk1.r.count = true := by decide +kernel
theorem walk2_clear : walk2.r.part (backAt walk2.r.g walk2.u walk2.r.n 6 8) 0 walk2.r.count = true := by decide +kernel
theorem walk3_clear : walk3.r.part (backAt walk3.r.g walk3.u walk3.r.n 6 8) 0 walk3.r.count = true := by decide +kernel
theorem walk4_clear : walk4.r.part (backAt walk4.r.g walk4.u walk4.r.n 6 8) 0 walk4.r.count = true := by decide +kernel
theorem walk5_clear : walk5.r.part (backAt walk5.r.g walk5.u walk5.r.n 6 8) 0 walk5.r.count = true := by decide +kernel
theorem walk6_clear : walk6.r.part (backAt walk6.r.g walk6.u walk6.r.n 6 8) 0 walk6.r.count = true := by decide +kernel
theorem walk7_clear : walk7.r.part (backAt walk7.r.g walk7.u walk7.r.n 6 8) 0 walk7.r.count = true := by decide +kernel
theorem walk8_clear : walk8.r.part (backAt walk8.r.g walk8.u walk8.r.n 6 8) 0 walk8.r.count = true := by decide +kernel
theorem walk9_clear : walk9.r.part (backAt walk9.r.g walk9.u walk9.r.n 6 8) 0 walk9.r.count = true := by decide +kernel
theorem walk10_clear : walk10.r.part (backAt walk10.r.g walk10.u walk10.r.n 6 8) 0 walk10.r.count = true := by decide +kernel
theorem walk11_clear : walk11.r.part (backAt walk11.r.g walk11.u walk11.r.n 6 8) 0 walk11.r.count = true := by decide +kernel
theorem walk12_clear : walk12.r.part (backAt walk12.r.g walk12.u walk12.r.n 6 8) 0 walk12.r.count = true := by decide +kernel
theorem walk13_clear : walk13.r.part (backAt walk13.r.g walk13.u walk13.r.n 6 8) 0 walk13.r.count = true := by decide +kernel
theorem walk14_clear : walk14.r.part (backAt walk14.r.g walk14.u walk14.r.n 6 8) 0 walk14.r.count = true := by decide +kernel
theorem walk15_clear : walk15.r.part (backAt walk15.r.g walk15.u walk15.r.n 6 8) 0 walk15.r.count = true := by decide +kernel
theorem walk16_clear : walk16.r.part (backAt walk16.r.g walk16.u walk16.r.n 6 8) 0 walk16.r.count = true := by decide +kernel
theorem walk17_clear : walk17.r.part (backAt walk17.r.g walk17.u walk17.r.n 6 8) 0 walk17.r.count = true := by decide +kernel
theorem walk18_clear : walk18.r.part (backAt walk18.r.g walk18.u walk18.r.n 6 8) 0 walk18.r.count = true := by decide +kernel
theorem walk19_clear : walk19.r.part (backAt walk19.r.g walk19.u walk19.r.n 6 8) 0 walk19.r.count = true := by decide +kernel
theorem walk20_clear : walk20.r.part (backAt walk20.r.g walk20.u walk20.r.n 6 8) 0 walk20.r.count = true := by decide +kernel
theorem walk21_clear : walk21.r.part (backAt walk21.r.g walk21.u walk21.r.n 6 8) 0 walk21.r.count = true := by decide +kernel
theorem walk22_clear : walk22.r.part (backAt walk22.r.g walk22.u walk22.r.n 6 8) 0 walk22.r.count = true := by decide +kernel
theorem walk23_clear : walk23.r.part (backAt walk23.r.g walk23.u walk23.r.n 6 8) 0 walk23.r.count = true := by decide +kernel

end AsIf.Invsoftplus
