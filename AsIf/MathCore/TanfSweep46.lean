import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 121 ≤ t < 122: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc121_0a : arcOk 121 skip121 0 false ⟨12855, 3514, 9, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc121_0b : arcOk 121 skip121 0 true ⟨12855, 3514, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc121_1a : arcOk 121 skip121 1 false ⟨12855, 3514, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc121_1b : arcOk 121 skip121 1 true ⟨12855, 3514, 8, 5, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc121_2a : arcOk 121 skip121 2 false ⟨12855, 3514, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc121_2b : arcOk 121 skip121 2 true ⟨12855, 3514, 8, 4, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc121_3a : arcOk 121 skip121 3 false ⟨12855, 3514, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc121_3b : arcOk 121 skip121 3 true ⟨209194, 12855, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc121_4a : arcOk 121 skip121 4 false ⟨209194, 12855, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc121_4b : arcOk 121 skip121 4 true ⟨286324, 12855, 4, 7, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc121_5a : arcOk 121 skip121 5 false ⟨286324, 12855, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc121_5b : arcOk 121 skip121 5 true ⟨286324, 12855, 4, 7, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc121_6a : arcOk 121 skip121 6 false ⟨312034, 12855, 4, 7, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc121_6b : arcOk 121 skip121 6 true ⟨312034, 12855, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc121_7a : arcOk 121 skip121 7 false ⟨312034, 12855, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc121_7b : arcOk 121 skip121 7 true ⟨312034, 12855, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc121_8a : arcOk 121 skip121 8 false ⟨312034, 12855, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc121_8b : arcOk 121 skip121 8 true ⟨312034, 12855, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc121_9a : arcOk 121 skip121 9 false ⟨312034, 12855, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc121_9b : arcOk 121 skip121 9 true ⟨312034, 12855, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc121_10a : arcOk 121 skip121 10 false ⟨312034, 12855, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc121_10b : arcOk 121 skip121 10 true ⟨312034, 324889, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc121_11a : arcOk 121 skip121 11 false ⟨312034, 636923, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc121_11b : arcOk 121 skip121 11 true ⟨1885059, 312034, 2, 3, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc121_12a : arcOk 121 skip121 12 false ⟨1260991, 312034, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc121_12b : arcOk 121 skip121 12 true ⟨1885059, 312034, 2, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc121_13a : arcOk 121 skip121 13 false ⟨1885059, 312034, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc121_13b : arcOk 121 skip121 13 true ⟨1885059, 312034, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail121a : tailOk 121 skip121 false 312034 12855 = true := by decide +kernel
theorem tail121b : tailOk 121 skip121 true 312034 12855 = true := by decide +kernel
theorem swept121 : Swept 121 skip121 := ⟨⟨_, (.cons arc121_0a arc121_0b (.cons arc121_1a arc121_1b (.cons arc121_2a arc121_2b (.cons arc121_3a
  arc121_3b (.cons arc121_4a arc121_4b (.cons arc121_5a arc121_5b (.cons arc121_6a arc121_6b (.cons arc121_7a arc121_7b (.cons arc121_8a arc121_8b
  (.cons arc121_9a arc121_9b (.cons arc121_10a arc121_10b (.cons arc121_11a arc121_11b (.cons arc121_12a arc121_12b (.cons arc121_13a arc121_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail121a⟩, ⟨_, _, tail121b⟩⟩

theorem sweeps46 : ∀ t, 121 ≤ t → t < 122 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 121 := by omega
  rcases h with rfl
  · exact swept121

end AsIf.Tanf
