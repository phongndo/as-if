import AsIf.MathCore.Log10Grid

/-! The arithmetic of `log10f` is right on the inputs close to a midpoint, except for the table of hard cases. -/

namespace AsIf.Log10
open LogTools

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_downm16 : downm16.hits.all hitOk = true := by decide +kernel
theorem hits_upm14 : upm14.hits.all hitOk = true := by decide +kernel
theorem hits_downm12 : downm12.hits.all hitOk = true := by decide +kernel
theorem hits_upm10 : upm10.hits.all hitOk = true := by decide +kernel
theorem hits_downm9 : downm9.hits.all hitOk = true := by decide +kernel
theorem hits_downm7 : downm7.hits.all hitOk = true := by decide +kernel
theorem hits_downm6 : downm6.hits.all hitOk = true := by decide +kernel
theorem hits_upm6 : upm6.hits.all hitOk = true := by decide +kernel
theorem hits_downm4 : downm4.hits.all hitOk = true := by decide +kernel
theorem hits_downm1 : downm1.hits.all hitOk = true := by decide +kernel
theorem hits_up0 : up0.hits.all hitOk = true := by decide +kernel
theorem hits_up1 : up1.hits.all hitOk = true := by decide +kernel
theorem hits_up3_0 : (part up3.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_up3_1 : (part up3.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_up3 : up3.hits.all hitOk = true := of_parts 150 2 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_up3_0
  | 1, _ => exact hits_up3_1
theorem hits_up4_0 : (part up4.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_up4_1 : (part up4.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_up4_2 : (part up4.hits 150 2).all hitOk = true := by decide +kernel
theorem hits_up4 : up4.hits.all hitOk = true := of_parts 150 3 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_up4_0
  | 1, _ => exact hits_up4_1
  | 2, _ => exact hits_up4_2
theorem hits_up5 : up5.hits.all hitOk = true := by decide +kernel

end AsIf.Log10
