import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 14 ≤ t < 16: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc14_0a : arcOk 14 skip14 0 false ⟨1, 0, 13, 0, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc14_0b : arcOk 14 skip14 0 true ⟨1, 0, 14, 0, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc14_1a : arcOk 14 skip14 1 false ⟨1, 0, 14, 0, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc14_1b : arcOk 14 skip14 1 true ⟨1, 0, 13, 0, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc14_2a : arcOk 14 skip14 2 false ⟨1, 0, 13, 0, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc14_2b : arcOk 14 skip14 2 true ⟨1, 0, 13, 0, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc14_3a : arcOk 14 skip14 3 false ⟨1, 0, 12, 0, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc14_3b : arcOk 14 skip14 3 true ⟨1, 0, 12, 0, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc14_4a : arcOk 14 skip14 4 false ⟨1, 0, 12, 0, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc14_4b : arcOk 14 skip14 4 true ⟨1, 0, 12, 0, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc14_5a : arcOk 14 skip14 5 false ⟨1, 0, 12, 0, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc14_5b : arcOk 14 skip14 5 true ⟨1, 0, 11, 0, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc14_6a : arcOk 14 skip14 6 false ⟨1, 0, 11, 0, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc14_6b : arcOk 14 skip14 6 true ⟨1, 0, 10, 0, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc14_7a : arcOk 14 skip14 7 false ⟨1, 0, 10, 0, 3, 3, 9, 74⟩ = true := by decide +kernel
theorem arc14_7b : arcOk 14 skip14 7 true ⟨1, 0, 9, 0, 10, 10, 10, 74⟩ = true := by decide +kernel
theorem arc14_8a : arcOk 14 skip14 8 false ⟨1, 0, 9, 0, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc14_8b : arcOk 14 skip14 8 true ⟨1, 0, 8, 0, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc14_9a : arcOk 14 skip14 9 false ⟨1, 0, 8, 0, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc14_9b : arcOk 14 skip14 9 true ⟨1, 0, 7, 0, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc14_10a : arcOk 14 skip14 10 false ⟨1, 0, 7, 0, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc14_10b : arcOk 14 skip14 10 true ⟨1, 0, 6, 0, 10, 10, 13, 74⟩ = true := by decide +kernel
theorem arc14_11a : arcOk 14 skip14 11 false ⟨1, 0, 6, 0, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc14_11b : arcOk 14 skip14 11 true ⟨1, 0, 5, 0, 10, 10, 14, 74⟩ = true := by decide +kernel
theorem arc14_12a : arcOk 14 skip14 12 false ⟨1, 0, 5, 0, 3, 2, 14, 66⟩ = true := by decide +kernel
theorem arc14_12b : arcOk 14 skip14 12 true ⟨1, 0, 4, 0, 10, 10, 15, 74⟩ = true := by decide +kernel
theorem arc14_13a : arcOk 14 skip14 13 false ⟨1, 0, 4, 0, 3, 2, 15, 66⟩ = true := by decide +kernel
theorem arc14_13b : arcOk 14 skip14 13 true ⟨1, 0, 3, 0, 10, 10, 16, 74⟩ = true := by decide +kernel
theorem tail14a : tailOk 14 skip14 false 1 0 = true := by decide +kernel
theorem tail14b : tailOk 14 skip14 true 1 0 = true := by decide +kernel
theorem swept14 : Swept 14 skip14 := ⟨⟨_, (.cons arc14_0a arc14_0b (.cons arc14_1a arc14_1b (.cons arc14_2a arc14_2b (.cons arc14_3a arc14_3b (.cons
  arc14_4a arc14_4b (.cons arc14_5a arc14_5b (.cons arc14_6a arc14_6b (.cons arc14_7a arc14_7b (.cons arc14_8a arc14_8b (.cons arc14_9a arc14_9b
  (.cons arc14_10a arc14_10b (.cons arc14_11a arc14_11b (.cons arc14_12a arc14_12b (.cons arc14_13a arc14_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail14a⟩, ⟨_, _, tail14b⟩⟩

theorem arc15_0a : arcOk 15 skip15 0 false ⟨1, 0, 13, 0, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc15_0b : arcOk 15 skip15 0 true ⟨1, 0, 13, 0, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc15_1a : arcOk 15 skip15 1 false ⟨1, 0, 13, 0, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc15_1b : arcOk 15 skip15 1 true ⟨1, 0, 13, 0, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc15_2a : arcOk 15 skip15 2 false ⟨1, 0, 13, 0, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc15_2b : arcOk 15 skip15 2 true ⟨1, 0, 12, 0, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc15_3a : arcOk 15 skip15 3 false ⟨1, 0, 13, 0, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc15_3b : arcOk 15 skip15 3 true ⟨1, 0, 12, 0, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc15_4a : arcOk 15 skip15 4 false ⟨3294198, 1, 1, 11, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc15_4b : arcOk 15 skip15 4 true ⟨1, 0, 11, 0, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc15_5a : arcOk 15 skip15 5 false ⟨3294198, 1, 1, 11, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc15_5b : arcOk 15 skip15 5 true ⟨1, 0, 10, 0, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc15_6a : arcOk 15 skip15 6 false ⟨3294198, 1, 1, 10, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc15_6b : arcOk 15 skip15 6 true ⟨1, 0, 9, 0, 10, 10, 9, 74⟩ = true := by decide +kernel
theorem arc15_7a : arcOk 15 skip15 7 false ⟨3294198, 1, 1, 9, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc15_7b : arcOk 15 skip15 7 true ⟨1, 0, 8, 0, 10, 10, 10, 74⟩ = true := by decide +kernel
theorem arc15_8a : arcOk 15 skip15 8 false ⟨3294198, 1, 1, 8, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc15_8b : arcOk 15 skip15 8 true ⟨3294198, 1, 1, 7, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc15_9a : arcOk 15 skip15 9 false ⟨3294198, 1, 1, 7, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc15_9b : arcOk 15 skip15 9 true ⟨3294198, 1, 1, 6, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc15_10a : arcOk 15 skip15 10 false ⟨3294198, 1, 1, 6, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc15_10b : arcOk 15 skip15 10 true ⟨3294198, 1, 1, 5, 10, 10, 13, 74⟩ = true := by decide +kernel
theorem arc15_11a : arcOk 15 skip15 11 false ⟨3294198, 1, 1, 5, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc15_11b : arcOk 15 skip15 11 true ⟨3294198, 1, 1, 4, 10, 10, 14, 74⟩ = true := by decide +kernel
theorem arc15_12a : arcOk 15 skip15 12 false ⟨3294198, 1, 1, 4, 3, 2, 14, 66⟩ = true := by decide +kernel
theorem arc15_12b : arcOk 15 skip15 12 true ⟨3294198, 1, 1, 3, 10, 10, 15, 74⟩ = true := by decide +kernel
theorem arc15_13a : arcOk 15 skip15 13 false ⟨3294198, 1, 1, 3, 3, 2, 15, 66⟩ = true := by decide +kernel
theorem arc15_13b : arcOk 15 skip15 13 true ⟨3294198, 1, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail15a : tailOk 15 skip15 false 1 0 = true := by decide +kernel
theorem tail15b : tailOk 15 skip15 true 1 0 = true := by decide +kernel
theorem swept15 : Swept 15 skip15 := ⟨⟨_, (.cons arc15_0a arc15_0b (.cons arc15_1a arc15_1b (.cons arc15_2a arc15_2b (.cons arc15_3a arc15_3b (.cons
  arc15_4a arc15_4b (.cons arc15_5a arc15_5b (.cons arc15_6a arc15_6b (.cons arc15_7a arc15_7b (.cons arc15_8a arc15_8b (.cons arc15_9a arc15_9b
  (.cons arc15_10a arc15_10b (.cons arc15_11a arc15_11b (.cons arc15_12a arc15_12b (.cons arc15_13a arc15_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail15a⟩, ⟨_, _, tail15b⟩⟩

theorem sweeps36 : ∀ t, 14 ≤ t → t < 16 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 14 ∨ t = 15 := by omega
  rcases h with rfl | rfl
  · exact swept14
  · exact swept15

end AsIf.Tanf
