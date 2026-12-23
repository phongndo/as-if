import AsIf.MathCore.NormcdfInvTable

namespace AsIf.NormcdfInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_runs38 : tail38.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs39 : tail39.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs40 : tail40.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs41 : tail41.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs42 : tail42.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs43 : tail43.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs44 : tail44.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs45 : tail45.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs46 : tail46.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs47 : tail47.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs48 : tail48.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel
theorem tail_runs49 : tail49.all (Strip.runs side (nTailCode hard)) = true := by decide +kernel

end AsIf.NormcdfInv
