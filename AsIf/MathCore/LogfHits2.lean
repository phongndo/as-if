import AsIf.MathCore.LogfGrid

/-! The arithmetic of `logf` is right on the inputs close to a midpoint, except for the table of hard cases. -/

namespace AsIf.Logf
open LogTools

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_downm5 : downm5.hits.all hitOk = true := by decide +kernel
theorem hits_upm5 : upm5.hits.all hitOk = true := by decide +kernel
theorem hits_downm4 : downm4.hits.all hitOk = true := by decide +kernel
theorem hits_upm1 : upm1.hits.all hitOk = true := by decide +kernel
theorem hits_down0 : down0.hits.all hitOk = true := by decide +kernel
theorem hits_down2 : down2.hits.all hitOk = true := by decide +kernel
theorem hits_up2 : up2.hits.all hitOk = true := by decide +kernel
theorem hits_down4_0 : (part down4.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_down4_1 : (part down4.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_down4 : down4.hits.all hitOk = true := of_parts 150 2 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_down4_0
  | 1, _ => exact hits_down4_1
theorem hits_down6_0 : (part down6.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_down6_1 : (part down6.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_down6_2 : (part down6.hits 150 2).all hitOk = true := by decide +kernel
theorem hits_down6_3 : (part down6.hits 150 3).all hitOk = true := by decide +kernel
theorem hits_down6 : down6.hits.all hitOk = true := of_parts 150 4 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_down6_0
  | 1, _ => exact hits_down6_1
  | 2, _ => exact hits_down6_2
  | 3, _ => exact hits_down6_3

end AsIf.Logf
