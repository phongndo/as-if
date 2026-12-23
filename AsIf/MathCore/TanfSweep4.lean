import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 12 ≤ t < 14: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc12_0a : arcOk 12 skip12 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_0b : arcOk 12 skip12 0 true ⟨1, 0, 14, 0, 6, 5, 7, 68⟩ = true := by decide +kernel
theorem arc12_1a : arcOk 12 skip12 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_1b : arcOk 12 skip12 1 true ⟨1, 0, 14, 0, 6, 6, 7, 68⟩ = true := by decide +kernel
theorem arc12_2a : arcOk 12 skip12 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_2b : arcOk 12 skip12 2 true ⟨1, 0, 14, 0, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc12_3a : arcOk 12 skip12 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_3b : arcOk 12 skip12 3 true ⟨1, 0, 13, 0, 7, 7, 8, 69⟩ = true := by decide +kernel
theorem arc12_4a : arcOk 12 skip12 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_4b : arcOk 12 skip12 4 true ⟨1, 0, 12, 0, 7, 7, 9, 69⟩ = true := by decide +kernel
theorem arc12_5a : arcOk 12 skip12 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_5b : arcOk 12 skip12 5 true ⟨1, 0, 12, 0, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc12_6a : arcOk 12 skip12 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_6b : arcOk 12 skip12 6 true ⟨1, 0, 11, 0, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc12_7a : arcOk 12 skip12 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_7b : arcOk 12 skip12 7 true ⟨1, 0, 10, 0, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc12_8a : arcOk 12 skip12 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_8b : arcOk 12 skip12 8 true ⟨1, 0, 10, 0, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc12_9a : arcOk 12 skip12 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_9b : arcOk 12 skip12 9 true ⟨1, 0, 9, 0, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc12_10a : arcOk 12 skip12 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_10b : arcOk 12 skip12 10 true ⟨1, 0, 8, 0, 10, 10, 13, 74⟩ = true := by decide +kernel
theorem arc12_11a : arcOk 12 skip12 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_11b : arcOk 12 skip12 11 true ⟨1, 0, 7, 0, 10, 10, 14, 74⟩ = true := by decide +kernel
theorem arc12_12a : arcOk 12 skip12 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_12b : arcOk 12 skip12 12 true ⟨1, 0, 6, 0, 10, 10, 15, 74⟩ = true := by decide +kernel
theorem arc12_13a : arcOk 12 skip12 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc12_13b : arcOk 12 skip12 13 true ⟨1, 0, 5, 0, 10, 10, 16, 74⟩ = true := by decide +kernel
theorem tail12a : tailOk 12 skip12 false 1 0 = true := by decide +kernel
theorem tail12b : tailOk 12 skip12 true 1 0 = true := by decide +kernel
theorem swept12 : Swept 12 skip12 := ⟨⟨_, (.cons arc12_0a arc12_0b (.cons arc12_1a arc12_1b (.cons arc12_2a arc12_2b (.cons arc12_3a arc12_3b (.cons
  arc12_4a arc12_4b (.cons arc12_5a arc12_5b (.cons arc12_6a arc12_6b (.cons arc12_7a arc12_7b (.cons arc12_8a arc12_8b (.cons arc12_9a arc12_9b
  (.cons arc12_10a arc12_10b (.cons arc12_11a arc12_11b (.cons arc12_12a arc12_12b (.cons arc12_13a arc12_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail12a⟩, ⟨_, _, tail12b⟩⟩

theorem arc13_0a : arcOk 13 skip13 0 false ⟨1, 0, 14, 0, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc13_0b : arcOk 13 skip13 0 true ⟨1, 0, 14, 0, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc13_1a : arcOk 13 skip13 1 false ⟨1, 0, 14, 0, 6, 4, 6, 71⟩ = true := by decide +kernel
theorem arc13_1b : arcOk 13 skip13 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_2a : arcOk 13 skip13 2 false ⟨1, 0, 13, 0, 5, 4, 7, 67⟩ = true := by decide +kernel
theorem arc13_2b : arcOk 13 skip13 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_3a : arcOk 13 skip13 3 false ⟨1, 0, 13, 0, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc13_3b : arcOk 13 skip13 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_4a : arcOk 13 skip13 4 false ⟨1, 0, 13, 0, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc13_4b : arcOk 13 skip13 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_5a : arcOk 13 skip13 5 false ⟨1, 0, 13, 0, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc13_5b : arcOk 13 skip13 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_6a : arcOk 13 skip13 6 false ⟨1, 0, 12, 0, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc13_6b : arcOk 13 skip13 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_7a : arcOk 13 skip13 7 false ⟨1, 0, 10, 0, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc13_7b : arcOk 13 skip13 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_8a : arcOk 13 skip13 8 false ⟨1, 0, 10, 0, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc13_8b : arcOk 13 skip13 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_9a : arcOk 13 skip13 9 false ⟨1, 0, 9, 0, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc13_9b : arcOk 13 skip13 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_10a : arcOk 13 skip13 10 false ⟨1, 0, 8, 0, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc13_10b : arcOk 13 skip13 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_11a : arcOk 13 skip13 11 false ⟨1, 0, 7, 0, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc13_11b : arcOk 13 skip13 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_12a : arcOk 13 skip13 12 false ⟨1, 0, 6, 0, 3, 2, 14, 66⟩ = true := by decide +kernel
theorem arc13_12b : arcOk 13 skip13 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc13_13a : arcOk 13 skip13 13 false ⟨1, 0, 5, 0, 3, 2, 15, 66⟩ = true := by decide +kernel
theorem arc13_13b : arcOk 13 skip13 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail13a : tailOk 13 skip13 false 1 0 = true := by decide +kernel
theorem tail13b : tailOk 13 skip13 true 1 0 = true := by decide +kernel
theorem swept13 : Swept 13 skip13 := ⟨⟨_, (.cons arc13_0a arc13_0b (.cons arc13_1a arc13_1b (.cons arc13_2a arc13_2b (.cons arc13_3a arc13_3b (.cons
  arc13_4a arc13_4b (.cons arc13_5a arc13_5b (.cons arc13_6a arc13_6b (.cons arc13_7a arc13_7b (.cons arc13_8a arc13_8b (.cons arc13_9a arc13_9b
  (.cons arc13_10a arc13_10b (.cons arc13_11a arc13_11b (.cons arc13_12a arc13_12b (.cons arc13_13a arc13_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail13a⟩, ⟨_, _, tail13b⟩⟩

theorem sweeps4 : ∀ t, 12 ≤ t → t < 14 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 12 ∨ t = 13 := by omega
  rcases h with rfl | rfl
  · exact swept12
  · exact swept13

end AsIf.Tanf
