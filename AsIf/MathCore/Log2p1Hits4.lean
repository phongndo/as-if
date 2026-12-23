import AsIf.MathCore.Log2p1Input
import AsIf.MathCore.Log2p1Grid

/-! The entries of the last walks of `log2p1f` downward. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_down2 : down2.hits.all hitOk = true := by decide +kernel
theorem hits_down3 : down3.hits.all hitOk = true := by decide +kernel
theorem hits_down4 : down4.hits.all hitOk = true := by decide +kernel

end AsIf.Log2p1
