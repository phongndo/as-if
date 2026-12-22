import AsIf.MathCore.Log10Grid

/-! The arithmetic of `log10f` is right on the inputs close to a midpoint, except for the table of hard cases. -/

namespace AsIf.Log10
open LogTools

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits_upm16 : upm16.hits.all hitOk = true := by decide +kernel
theorem hits_downm15 : downm15.hits.all hitOk = true := by decide +kernel
theorem hits_downm14 : downm14.hits.all hitOk = true := by decide +kernel
theorem hits_downm13 : downm13.hits.all hitOk = true := by decide +kernel
theorem hits_upm13 : upm13.hits.all hitOk = true := by decide +kernel
theorem hits_upm12 : upm12.hits.all hitOk = true := by decide +kernel
theorem hits_upm9 : upm9.hits.all hitOk = true := by decide +kernel
theorem hits_downm8 : downm8.hits.all hitOk = true := by decide +kernel
theorem hits_upm5 : upm5.hits.all hitOk = true := by decide +kernel
theorem hits_upm3 : upm3.hits.all hitOk = true := by decide +kernel
theorem hits_upm1 : upm1.hits.all hitOk = true := by decide +kernel
theorem hits_down0 : down0.hits.all hitOk = true := by decide +kernel
theorem hits_down1 : down1.hits.all hitOk = true := by decide +kernel
theorem hits_down3_0 : (part down3.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_down3_1 : (part down3.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_down3_2 : (part down3.hits 150 2).all hitOk = true := by decide +kernel
theorem hits_down3 : down3.hits.all hitOk = true := of_parts 150 3 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_down3_0
  | 1, _ => exact hits_down3_1
  | 2, _ => exact hits_down3_2
theorem hits_down5_0 : (part down5.hits 150 0).all hitOk = true := by decide +kernel
theorem hits_down5_1 : (part down5.hits 150 1).all hitOk = true := by decide +kernel
theorem hits_down5_2 : (part down5.hits 150 2).all hitOk = true := by decide +kernel
theorem hits_down5 : down5.hits.all hitOk = true := of_parts 150 3 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits_down5_0
  | 1, _ => exact hits_down5_1
  | 2, _ => exact hits_down5_2

end AsIf.Log10
