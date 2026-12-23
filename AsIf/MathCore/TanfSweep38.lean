import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 26 ≤ t < 28: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc26_0a : arcOk 26 skip26 0 false ⟨168892, 3217, 5, 8, 7, 5, 6, 68⟩ = true := by decide +kernel
theorem arc26_0b : arcOk 26 skip26 0 true ⟨168892, 3217, 5, 8, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc26_1a : arcOk 26 skip26 1 false ⟨156024, 3217, 5, 9, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc26_1b : arcOk 26 skip26 1 true ⟨168892, 3217, 5, 8, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc26_2a : arcOk 26 skip26 2 false ⟨168892, 3217, 5, 8, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc26_2b : arcOk 26 skip26 2 true ⟨168892, 3217, 5, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc26_3a : arcOk 26 skip26 3 false ⟨175326, 3217, 5, 7, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc26_3b : arcOk 26 skip26 3 true ⟨175326, 3217, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc26_4a : arcOk 26 skip26 4 false ⟨175326, 3217, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc26_4b : arcOk 26 skip26 4 true ⟨175326, 3217, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc26_5a : arcOk 26 skip26 5 false ⟨175326, 3217, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc26_5b : arcOk 26 skip26 5 true ⟨175326, 3217, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc26_6a : arcOk 26 skip26 6 false ⟨175326, 3217, 5, 6, 5, 3, 8, 67⟩ = true := by decide +kernel
theorem arc26_6b : arcOk 26 skip26 6 true ⟨175326, 3217, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc26_7a : arcOk 26 skip26 7 false ⟨175326, 3217, 5, 5, 5, 3, 9, 68⟩ = true := by decide +kernel
theorem arc26_7b : arcOk 26 skip26 7 true ⟨175326, 3217, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc26_8a : arcOk 26 skip26 8 false ⟨175326, 178543, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc26_8b : arcOk 26 skip26 8 true ⟨353869, 175326, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc26_9a : arcOk 26 skip26 9 false ⟨353869, 175326, 4, 4, 3, 2, 11, 70⟩ = true := by decide +kernel
theorem arc26_9b : arcOk 26 skip26 9 true ⟨529195, 175326, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc26_10a : arcOk 26 skip26 10 false ⟨529195, 175326, 3, 4, 3, 2, 12, 71⟩ = true := by decide +kernel
theorem arc26_10b : arcOk 26 skip26 10 true ⟨529195, 175326, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc26_11a : arcOk 26 skip26 11 false ⟨529195, 175326, 3, 3, 3, 2, 13, 72⟩ = true := by decide +kernel
theorem arc26_11b : arcOk 26 skip26 11 true ⟨529195, 704521, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc26_12a : arcOk 26 skip26 12 false ⟨529195, 704521, 3, 2, 3, 2, 14, 73⟩ = true := by decide +kernel
theorem arc26_12b : arcOk 26 skip26 12 true ⟨1762911, 529195, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc26_13a : arcOk 26 skip26 13 false ⟨1762911, 529195, 2, 2, 3, 2, 15, 74⟩ = true := by decide +kernel
theorem arc26_13b : arcOk 26 skip26 13 true ⟨2292106, 529195, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail26a : tailOk 26 skip26 false 175326 3217 = true := by decide +kernel
theorem tail26b : tailOk 26 skip26 true 175326 3217 = true := by decide +kernel
theorem swept26 : Swept 26 skip26 := ⟨⟨_, (.cons arc26_0a arc26_0b (.cons arc26_1a arc26_1b (.cons arc26_2a arc26_2b (.cons arc26_3a arc26_3b (.cons
  arc26_4a arc26_4b (.cons arc26_5a arc26_5b (.cons arc26_6a arc26_6b (.cons arc26_7a arc26_7b (.cons arc26_8a arc26_8b (.cons arc26_9a arc26_9b
  (.cons arc26_10a arc26_10b (.cons arc26_11a arc26_11b (.cons arc26_12a arc26_12b (.cons arc26_13a arc26_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail26a⟩, ⟨_, _, tail26b⟩⟩

theorem arc27_0a : arcOk 27 skip27 0 false ⟨84446, 3217, 6, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc27_0b : arcOk 27 skip27 0 true ⟨84446, 3217, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc27_1a : arcOk 27 skip27 1 false ⟨81229, 3217, 6, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc27_1b : arcOk 27 skip27 1 true ⟨84446, 3217, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc27_2a : arcOk 27 skip27 2 false ⟨87663, 3217, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc27_2b : arcOk 27 skip27 2 true ⟨87663, 3217, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc27_3a : arcOk 27 skip27 3 false ⟨87663, 3217, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc27_3b : arcOk 27 skip27 3 true ⟨87663, 3217, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc27_4a : arcOk 27 skip27 4 false ⟨87663, 3217, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc27_4b : arcOk 27 skip27 4 true ⟨87663, 3217, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc27_5a : arcOk 27 skip27 5 false ⟨87663, 3217, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc27_5b : arcOk 27 skip27 5 true ⟨87663, 3217, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc27_6a : arcOk 27 skip27 6 false ⟨87663, 3217, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc27_6b : arcOk 27 skip27 6 true ⟨87663, 3217, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc27_7a : arcOk 27 skip27 7 false ⟨87663, 90880, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc27_7b : arcOk 27 skip27 7 true ⟨266206, 87663, 4, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc27_8a : arcOk 27 skip27 8 false ⟨353869, 87663, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc27_8b : arcOk 27 skip27 8 true ⟨441532, 87663, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc27_9a : arcOk 27 skip27 9 false ⟨441532, 87663, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc27_9b : arcOk 27 skip27 9 true ⟨529195, 87663, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc27_10a : arcOk 27 skip27 10 false ⟨529195, 87663, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc27_10b : arcOk 27 skip27 10 true ⟨529195, 87663, 2, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc27_11a : arcOk 27 skip27 11 false ⟨529195, 87663, 2, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc27_11b : arcOk 27 skip27 11 true ⟨1146053, 529195, 2, 2, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc27_12a : arcOk 27 skip27 12 false ⟨616858, 529195, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc27_12b : arcOk 27 skip27 12 true ⟨1146053, 529195, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc27_13a : arcOk 27 skip27 13 false ⟨1146053, 529195, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc27_13b : arcOk 27 skip27 13 true ⟨1146053, 529195, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail27a : tailOk 27 skip27 false 87663 3217 = true := by decide +kernel
theorem tail27b : tailOk 27 skip27 true 87663 3217 = true := by decide +kernel
theorem swept27 : Swept 27 skip27 := ⟨⟨_, (.cons arc27_0a arc27_0b (.cons arc27_1a arc27_1b (.cons arc27_2a arc27_2b (.cons arc27_3a arc27_3b (.cons
  arc27_4a arc27_4b (.cons arc27_5a arc27_5b (.cons arc27_6a arc27_6b (.cons arc27_7a arc27_7b (.cons arc27_8a arc27_8b (.cons arc27_9a arc27_9b
  (.cons arc27_10a arc27_10b (.cons arc27_11a arc27_11b (.cons arc27_12a arc27_12b (.cons arc27_13a arc27_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail27a⟩, ⟨_, _, tail27b⟩⟩

theorem sweeps38 : ∀ t, 26 ≤ t → t < 28 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 26 ∨ t = 27 := by omega
  rcases h with rfl | rfl
  · exact swept26
  · exact swept27

end AsIf.Tanf
