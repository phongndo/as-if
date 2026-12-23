import AsIf.MathCore.Log2p1Input
import AsIf.MathCore.Log2p1Grid

/-! The entries of the walks of `log2p1f` upward from `2^-3` to `2^31`. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_upm3 : upm3.hits.all hitOk = true := by decide +kernel
theorem hits_upm2 : upm2.hits.all hitOk = true := by decide +kernel
theorem hits_upm1 : upm1.hits.all hitOk = true := by decide +kernel
theorem hits_up0 : up0.hits.all hitOk = true := by decide +kernel
theorem hits_up1 : up1.hits.all hitOk = true := by decide +kernel
theorem hits_up2 : up2.hits.all hitOk = true := by decide +kernel

end AsIf.Log2p1
