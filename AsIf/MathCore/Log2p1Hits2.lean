import AsIf.MathCore.Log2p1Input
import AsIf.MathCore.Log2p1Grid

/-! The entries of the walks of `log2p1f` upward from `2^31` to `2^128`. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_up3 : up3.hits.all hitOk = true := by decide +kernel
theorem hits_up4 : up4.hits.all hitOk = true := by decide +kernel
theorem hits_up5 : up5.hits.all hitOk = true := by decide +kernel
theorem hits_up6 : up6.hits.all hitOk = true := by decide +kernel

end AsIf.Log2p1
