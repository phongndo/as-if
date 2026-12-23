import AsIf.MathCore.TrigSincDeep
import AsIf.MathCore.TrigSincTable

/-! The results of the table `ASIF_HARD_SINC` for the six inputs of the main branch round the exact value correctly. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem hard_ok : hardMain.all (fun e => hardOk e.1 e.2.1 (BitVec.ofNat 32 e.2.2)) = true := by decide +kernel

end AsIf.TrigSinc
