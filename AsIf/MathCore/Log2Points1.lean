import AsIf.MathCore.Log2Points

/-! The kernel evaluates `log2f` on the skipped inputs with results from 1. -/

namespace AsIf.Log2
open LogTools

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points24 : (pairs (big 24)).all (pairOk (exponentsOf 0)) = true := by decide +kernel
theorem points23 : (pairs (big 23)).all (pairOk (exponentsOf 1)) = true := by decide +kernel
theorem points22 : (pairs (big 22)).all (pairOk (exponentsOf 2)) = true := by decide +kernel
theorem points21 : (pairs (big 21)).all (pairOk (exponentsOf 3)) = true := by decide +kernel
theorem points20 : (pairs (big 20)).all (pairOk (exponentsOf 4)) = true := by decide +kernel
theorem points19 : (pairs (big 19)).all (pairOk (exponentsOf 5)) = true := by decide +kernel
theorem points18 : (pairs (big 18)).all (pairOk (exponentsOf 6)) = true := by decide +kernel
theorem points17 : (pairs (big 17)).all (pairOk (exponentsOf 7)) = true := by decide +kernel

end AsIf.Log2
