import AsIf.MathCore.Log2p1Input
import AsIf.MathCore.Log2p1Grid

/-! The entries of the first walks of `log2p1f` downward. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_downm3 : downm3.hits.all hitOk = true := by decide +kernel
theorem hits_downm2 : downm2.hits.all hitOk = true := by decide +kernel
theorem hits_downm1 : downm1.hits.all hitOk = true := by decide +kernel
theorem hits_down0 : down0.hits.all hitOk = true := by decide +kernel
theorem hits_down1 : down1.hits.all hitOk = true := by decide +kernel

end AsIf.Log2p1
