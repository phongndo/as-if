import AsIf.MathCore.Exp10m1Branch

/-! The binade of each patch and span: the value at both ends. The spans at `g = 18` stop at `0x9a209b`, so
that `|x*ln 10| ≤ 128`. -/

namespace AsIf.Exp10m1
open Power

set_option maxRecDepth 100000
set_option Elab.async false

def patchEndsOk (r : Patch) : Bool := sits rate r.mix r.g r.lo r.K && sits rate r.mix r.g (r.hi-1) r.K
def spanEndsOk (r : Span) : Bool :=
  sits rate r.mix r.g r.lo r.K && sits rate r.mix r.g (r.hi-1) r.K &&
    (r.g != 18 || (decide (0 < r.lo) && decide (r.hi ≤ 0x9a209b)))

theorem patch_ends : patches.all patchEndsOk = true := by decide +kernel
theorem span_ends : spans.all spanEndsOk = true := by decide +kernel

end AsIf.Exp10m1
