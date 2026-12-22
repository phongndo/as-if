import AsIf.MathCore.Log10Grid

/-! The arithmetic of `log10f` is right on the inputs close to a midpoint, except for the table of hard cases. -/

namespace AsIf.Log10
open LogTools

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_upm15 : upm15.hits.all hitOk = true := by decide +kernel
theorem hits_downm11 : downm11.hits.all hitOk = true := by decide +kernel
theorem hits_upm11 : upm11.hits.all hitOk = true := by decide +kernel
theorem hits_downm10 : downm10.hits.all hitOk = true := by decide +kernel
theorem hits_upm8 : upm8.hits.all hitOk = true := by decide +kernel
theorem hits_upm7 : upm7.hits.all hitOk = true := by decide +kernel
theorem hits_downm5 : downm5.hits.all hitOk = true := by decide +kernel
theorem hits_upm4 : upm4.hits.all hitOk = true := by decide +kernel
theorem hits_downm3 : downm3.hits.all hitOk = true := by decide +kernel
theorem hits_downm2 : downm2.hits.all hitOk = true := by decide +kernel
theorem hits_upm2 : upm2.hits.all hitOk = true := by decide +kernel
theorem hits_down2_0 : (part down2.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_down2_1 : (part down2.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_down2 : down2.hits.all hitOk = true := of_parts 150 2 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_down2_0
  | 1, _ => exact hits_down2_1
theorem hits_up2 : up2.hits.all hitOk = true := by decide +kernel
theorem hits_down4_0 : (part down4.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_down4_1 : (part down4.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_down4_2 : (part down4.hits 150 2).all hitOk = true := by decide +kernel
theorem hits_down4_3 : (part down4.hits 150 3).all hitOk = true := by decide +kernel
theorem hits_down4 : down4.hits.all hitOk = true := of_parts 150 4 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_down4_0
  | 1, _ => exact hits_down4_1
  | 2, _ => exact hits_down4_2
  | 3, _ => exact hits_down4_3

end AsIf.Log10
