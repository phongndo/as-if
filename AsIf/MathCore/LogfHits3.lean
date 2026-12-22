import AsIf.MathCore.LogfGrid

/-! The arithmetic of `logf` is right on the inputs close to a midpoint, except for the table of hard cases. -/

namespace AsIf.Logf
open LogTools

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_upm7 : upm7.hits.all hitOk = true := by decide +kernel
theorem hits_downm6 : downm6.hits.all hitOk = true := by decide +kernel
theorem hits_downm3 : downm3.hits.all hitOk = true := by decide +kernel
theorem hits_upm3 : upm3.hits.all hitOk = true := by decide +kernel
theorem hits_upm2 : upm2.hits.all hitOk = true := by decide +kernel
theorem hits_up0 : up0.hits.all hitOk = true := by decide +kernel
theorem hits_down3 : down3.hits.all hitOk = true := by decide +kernel
theorem hits_up5_0 : (part up5.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_up5_1 : (part up5.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_up5_2 : (part up5.hits 150 2).all hitOk = true := by decide +kernel
theorem hits_up5 : up5.hits.all hitOk = true := of_parts 150 3 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_up5_0
  | 1, _ => exact hits_up5_1
  | 2, _ => exact hits_up5_2
theorem hits_up6_0 : (part up6.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_up6_1 : (part up6.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_up6_2 : (part up6.hits 150 2).all hitOk = true := by decide +kernel
theorem hits_up6 : up6.hits.all hitOk = true := of_parts 150 3 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_up6_0
  | 1, _ => exact hits_up6_1
  | 2, _ => exact hits_up6_2

end AsIf.Logf
