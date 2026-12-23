import AsIf.MathCore.ErffTiny
import AsIf.MathCore.ErffSweep1
import AsIf.MathCore.ErffSweep2
import AsIf.MathCore.ErffSweep3
import AsIf.MathCore.ErffSweep4
import AsIf.MathCore.ErffSweep5
import AsIf.MathCore.ErffSweep6
import AsIf.MathCore.ErffPoints1
import AsIf.MathCore.ErffPoints2

/-! The checks of the sweeps and of the listed inputs, for all exponents and segments. -/

namespace AsIf.Erf
set_option exponentiation.threshold 20000

theorem head_clears : ∀ k ∈ [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125], headClear k = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨head_clear102, head_clear103, head_clear104, head_clear105, head_clear106, head_clear107,
    head_clear108, head_clear109, head_clear110, head_clear111, head_clear112, head_clear113,
    head_clear114, head_clear115, head_clear116, head_clear117, head_clear118, head_clear119,
    head_clear120, head_clear121, head_clear122, head_clear123, head_clear124, head_clear125⟩

theorem head_runs : ∀ k ∈ [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125], headRuns k = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨head_runs102, head_runs103, head_runs104, head_runs105, head_runs106, head_runs107, head_runs108,
    head_runs109, head_runs110, head_runs111, head_runs112, head_runs113, head_runs114,
    head_runs115, head_runs116, head_runs117, head_runs118, head_runs119, head_runs120,
    head_runs121, head_runs122, head_runs123, head_runs124, head_runs125⟩

theorem seg_clears : ∀ k ∈ [0, 1, 2, 3, 4, 5, 6], segClear k = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨seg_clear0, seg_clear1, seg_clear2, seg_clear3, seg_clear4, seg_clear5, seg_clear6⟩

theorem seg_runs : ∀ k ∈ [0, 1, 2, 3, 4, 5, 6], segRuns k = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨seg_runs0, seg_runs1, seg_runs2, seg_runs3, seg_runs4, seg_runs5, seg_runs6⟩

end AsIf.Erf
