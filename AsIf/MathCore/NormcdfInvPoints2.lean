import AsIf.MathCore.NormcdfInvTable

namespace AsIf.NormcdfInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_runs25 : tail25.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs26 : tail26.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs27 : tail27.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs28 : tail28.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs29 : tail29.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs30 : tail30.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs31 : tail31.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs32 : tail32.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs33 : tail33.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs34 : tail34.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs35 : tail35.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs36 : tail36.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs37 : tail37.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel

end AsIf.NormcdfInv
