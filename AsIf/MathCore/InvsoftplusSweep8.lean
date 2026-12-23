import AsIf.MathCore.InvsoftplusRuns

/-! Sweeps of `invsoftplusf`, part 8. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk168_clear : walk168.r.part (backAt walk168.r.g walk168.u walk168.r.n 6 8) 0 walk168.r.count = true := by decide +kernel
theorem walk169_clear : walk169.r.part (backAt walk169.r.g walk169.u walk169.r.n 6 8) 0 walk169.r.count = true := by decide +kernel
theorem walk170_clear : walk170.r.part (backAt walk170.r.g walk170.u walk170.r.n 6 8) 0 walk170.r.count = true := by decide +kernel
theorem walk171_clear : walk171.r.part (backAt walk171.r.g walk171.u walk171.r.n 6 8) 0 walk171.r.count = true := by decide +kernel
theorem walk172_clear : walk172.r.part (backAt walk172.r.g walk172.u walk172.r.n 6 8) 0 walk172.r.count = true := by decide +kernel
theorem walk173_clear : walk173.r.part (backAt walk173.r.g walk173.u walk173.r.n 6 8) 0 walk173.r.count = true := by decide +kernel
theorem walk174_clear : walk174.r.part (backAt walk174.r.g walk174.u walk174.r.n 6 8) 0 walk174.r.count = true := by decide +kernel
theorem walk175_clear_0 : walk175.r.part (backAt walk175.r.g walk175.u walk175.r.n 6 8) 0 141 = true := by decide +kernel
theorem walk175_clear_1 : walk175.r.part (backAt walk175.r.g walk175.u walk175.r.n 6 8) 141 141 = true := by decide +kernel
theorem walk175_clear : walk175.r.part (backAt walk175.r.g walk175.u walk175.r.n 6 8) 0 walk175.r.count = true :=
  Span.join walk175_clear_0 walk175_clear_1 rfl rfl
theorem walk176_clear : walk176.r.part (backAt walk176.r.g walk176.u walk176.r.n 6 8) 0 walk176.r.count = true := by decide +kernel
theorem walk177_clear : walk177.r.part (backAt walk177.r.g walk177.u walk177.r.n 6 8) 0 walk177.r.count = true := by decide +kernel
theorem walk178_clear : walk178.r.part (backAt walk178.r.g walk178.u walk178.r.n 6 8) 0 walk178.r.count = true := by decide +kernel
theorem walk179_clear_0 : walk179.r.part (backAt walk179.r.g walk179.u walk179.r.n 6 8) 0 182 = true := by decide +kernel
theorem walk179_clear_1 : walk179.r.part (backAt walk179.r.g walk179.u walk179.r.n 6 8) 182 181 = true := by decide +kernel
theorem walk179_clear : walk179.r.part (backAt walk179.r.g walk179.u walk179.r.n 6 8) 0 walk179.r.count = true :=
  Span.join walk179_clear_0 walk179_clear_1 rfl rfl
theorem walk180_clear_0 : walk180.r.part (backAt walk180.r.g walk180.u walk180.r.n 6 8) 0 186 = true := by decide +kernel
theorem walk180_clear_1 : walk180.r.part (backAt walk180.r.g walk180.u walk180.r.n 6 8) 186 186 = true := by decide +kernel
theorem walk180_clear : walk180.r.part (backAt walk180.r.g walk180.u walk180.r.n 6 8) 0 walk180.r.count = true :=
  Span.join walk180_clear_0 walk180_clear_1 rfl rfl

end AsIf.Invsoftplus
