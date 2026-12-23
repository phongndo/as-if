import AsIf.MathCore.AtOverRuns

namespace AsIf.AtOver
set_option Elab.async false

theorem clear158 : binadeClear 158 = true := by decide +kernel
theorem clear159 : binadeClear 159 = true := by decide +kernel
theorem clear160 : binadeClear 160 = true := by decide +kernel
theorem clear161 : binadeClear 161 = true := by decide +kernel
theorem clear162 : binadeClear 162 = true := by decide +kernel
theorem clear163 : binadeClear 163 = true := by decide +kernel
theorem clear164 : binadeClear 164 = true := by decide +kernel
theorem clear165 : binadeClear 165 = true := by decide +kernel
theorem clear166 : binadeClear 166 = true := by decide +kernel
theorem clear167 : binadeClear 167 = true := by decide +kernel
theorem clearTop : clears tops = true := by decide +kernel
theorem clear253 : clears low253 = true := by decide +kernel
theorem clear254 : clears low254 = true := by decide +kernel

theorem tops_clear : ∀ u ∈ tops, u.clear (Packed.moments (28+6*u.k) u.k) = true := fun _ => clears_mem clearTop
theorem lows_clear : ∀ u ∈ low253 ++ low254, u.clear (Packed.moments (28+6*u.k) u.k) = true := fun _ h =>
  (List.mem_append.mp h).elim (clears_mem clear253) (clears_mem clear254)

end AsIf.AtOver
