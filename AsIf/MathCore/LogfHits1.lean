import AsIf.MathCore.LogfGrid

/-! The arithmetic of `logf` is right on the inputs close to a midpoint, except for the table of hard cases. -/

namespace AsIf.Logf
open LogTools

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_downm7 : downm7.hits.all hitOk = true := by decide +kernel
theorem hits_upm6 : upm6.hits.all hitOk = true := by decide +kernel
theorem hits_upm4 : upm4.hits.all hitOk = true := by decide +kernel
theorem hits_downm2 : downm2.hits.all hitOk = true := by decide +kernel
theorem hits_downm1 : downm1.hits.all hitOk = true := by decide +kernel
theorem hits_down1 : down1.hits.all hitOk = true := by decide +kernel
theorem hits_up1 : up1.hits.all hitOk = true := by decide +kernel
theorem hits_up3 : up3.hits.all hitOk = true := by decide +kernel
theorem hits_up4_0 : (part up4.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_up4_1 : (part up4.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_up4 : up4.hits.all hitOk = true := of_parts 150 2 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_up4_0
  | 1, _ => exact hits_up4_1
theorem hits_down5_0 : (part down5.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_down5_1 : (part down5.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_down5_2 : (part down5.hits 150 2).all hitOk = true := by decide +kernel
theorem hits_down5_3 : (part down5.hits 150 3).all hitOk = true := by decide +kernel
theorem hits_down5 : down5.hits.all hitOk = true := of_parts 150 4 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_down5_0
  | 1, _ => exact hits_down5_1
  | 2, _ => exact hits_down5_2
  | 3, _ => exact hits_down5_3

end AsIf.Logf
