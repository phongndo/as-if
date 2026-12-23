import AsIf.MathCore.Exp2m1Branch

/-! The binade of each patch and span: the value at both ends. -/

namespace AsIf.Exp2m1
open Power

set_option maxRecDepth 100000
set_option Elab.async false

def patchEndsOk (r : Patch) : Bool := sits rate r.mix r.g r.lo r.K && sits rate r.mix r.g (r.hi-1) r.K
def spanEndsOk (r : Span) : Bool := sits rate r.mix r.g r.lo r.K && sits rate r.mix r.g (r.hi-1) r.K

theorem patch_ends : patches.all patchEndsOk = true := by decide +kernel
theorem span_ends : spans.all spanEndsOk = true := by decide +kernel

end AsIf.Exp2m1
