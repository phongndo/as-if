import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 120 ≤ t < 121: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc120_0a : arcOk 120 skip120 0 false ⟨12855, 7028, 9, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc120_0b : arcOk 120 skip120 0 true ⟨12855, 7028, 9, 5, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc120_1a : arcOk 120 skip120 1 false ⟨12855, 7028, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc120_1b : arcOk 120 skip120 1 true ⟨12855, 7028, 9, 4, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc120_2a : arcOk 120 skip120 2 false ⟨12855, 7028, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc120_2b : arcOk 120 skip120 2 true ⟨12855, 7028, 9, 4, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc120_3a : arcOk 120 skip120 3 false ⟨12855, 7028, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc120_3b : arcOk 120 skip120 3 true ⟨212708, 12855, 4, 8, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc120_4a : arcOk 120 skip120 4 false ⟨212708, 12855, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc120_4b : arcOk 120 skip120 4 true ⟨418388, 12855, 4, 7, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc120_5a : arcOk 120 skip120 5 false ⟨315548, 12855, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc120_5b : arcOk 120 skip120 5 true ⟨598358, 12855, 3, 7, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc120_6a : arcOk 120 skip120 6 false ⟨598358, 12855, 3, 8, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc120_6b : arcOk 120 skip120 6 true ⟨598358, 12855, 3, 7, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc120_7a : arcOk 120 skip120 7 false ⟨624068, 12855, 3, 7, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc120_7b : arcOk 120 skip120 7 true ⟨624068, 12855, 3, 6, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc120_8a : arcOk 120 skip120 8 false ⟨624068, 12855, 3, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc120_8b : arcOk 120 skip120 8 true ⟨624068, 12855, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc120_9a : arcOk 120 skip120 9 false ⟨624068, 12855, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc120_9b : arcOk 120 skip120 9 true ⟨624068, 12855, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc120_10a : arcOk 120 skip120 10 false ⟨624068, 12855, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc120_10b : arcOk 120 skip120 10 true ⟨624068, 12855, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc120_11a : arcOk 120 skip120 11 false ⟨624068, 12855, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc120_11b : arcOk 120 skip120 11 true ⟨624068, 636923, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc120_12a : arcOk 120 skip120 12 false ⟨624068, 636923, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc120_12b : arcOk 120 skip120 12 true ⟨1885059, 624068, 2, 2, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc120_13a : arcOk 120 skip120 13 false ⟨1260991, 624068, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc120_13b : arcOk 120 skip120 13 true ⟨1885059, 624068, 2, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail120a : tailOk 120 skip120 false 12855 7028 = true := by decide +kernel
theorem tail120b : tailOk 120 skip120 true 12855 7028 = true := by decide +kernel
theorem swept120 : Swept 120 skip120 := ⟨⟨_, (.cons arc120_0a arc120_0b (.cons arc120_1a arc120_1b (.cons arc120_2a arc120_2b (.cons arc120_3a
  arc120_3b (.cons arc120_4a arc120_4b (.cons arc120_5a arc120_5b (.cons arc120_6a arc120_6b (.cons arc120_7a arc120_7b (.cons arc120_8a arc120_8b
  (.cons arc120_9a arc120_9b (.cons arc120_10a arc120_10b (.cons arc120_11a arc120_11b (.cons arc120_12a arc120_12b (.cons arc120_13a arc120_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail120a⟩, ⟨_, _, tail120b⟩⟩

theorem sweeps31 : ∀ t, 120 ≤ t → t < 121 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 120 := by omega
  rcases h with rfl
  · exact swept120

end AsIf.Tanf
