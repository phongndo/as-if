import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 42 ≤ t < 44: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc42_0a : arcOk 42 skip42 0 false ⟨46412, 4065, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc42_0b : arcOk 42 skip42 0 true ⟨46412, 4065, 7, 7, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc42_1a : arcOk 42 skip42 1 false ⟨42347, 4065, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc42_1b : arcOk 42 skip42 1 true ⟨46412, 4065, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc42_2a : arcOk 42 skip42 2 false ⟨46412, 4065, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc42_2b : arcOk 42 skip42 2 true ⟨46412, 4065, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc42_3a : arcOk 42 skip42 3 false ⟨46412, 4065, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc42_3b : arcOk 42 skip42 3 true ⟨46412, 4065, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc42_4a : arcOk 42 skip42 4 false ⟨96889, 46412, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc42_4b : arcOk 42 skip42 4 true ⟨96889, 46412, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc42_5a : arcOk 42 skip42 5 false ⟨96889, 46412, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc42_5b : arcOk 42 skip42 5 true ⟨96889, 46412, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc42_6a : arcOk 42 skip42 6 false ⟨96889, 46412, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc42_6b : arcOk 42 skip42 6 true ⟨143301, 96889, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc42_7a : arcOk 42 skip42 7 false ⟨143301, 96889, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc42_7b : arcOk 42 skip42 7 true ⟨143301, 240190, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc42_8a : arcOk 42 skip42 8 false ⟨143301, 240190, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc42_8b : arcOk 42 skip42 8 true ⟨383491, 240190, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc42_9a : arcOk 42 skip42 9 false ⟨383491, 240190, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc42_9b : arcOk 42 skip42 9 true ⟨383491, 240190, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc42_10a : arcOk 42 skip42 10 false ⟨383491, 240190, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc42_10b : arcOk 42 skip42 10 true ⟨623681, 383491, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc42_11a : arcOk 42 skip42 11 false ⟨623681, 383491, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc42_11b : arcOk 42 skip42 11 true ⟨1007172, 623681, 3, 2, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc42_12a : arcOk 42 skip42 12 false ⟨623681, 1007172, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc42_12b : arcOk 42 skip42 12 true ⟨1007172, 623681, 3, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc42_13a : arcOk 42 skip42 13 false ⟨623681, 1007172, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc42_13b : arcOk 42 skip42 13 true ⟨1007172, 623681, 3, 0, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail42a : tailOk 42 skip42 false 240190 143301 = true := by decide +kernel
theorem tail42b : tailOk 42 skip42 true 240190 143301 = true := by decide +kernel
theorem swept42 : Swept 42 skip42 := ⟨⟨_, (.cons arc42_0a arc42_0b (.cons arc42_1a arc42_1b (.cons arc42_2a arc42_2b (.cons arc42_3a arc42_3b (.cons
  arc42_4a arc42_4b (.cons arc42_5a arc42_5b (.cons arc42_6a arc42_6b (.cons arc42_7a arc42_7b (.cons arc42_8a arc42_8b (.cons arc42_9a arc42_9b
  (.cons arc42_10a arc42_10b (.cons arc42_11a arc42_11b (.cons arc42_12a arc42_12b (.cons arc42_13a arc42_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail42a⟩, ⟨_, _, tail42b⟩⟩

theorem arc43_0a : arcOk 43 skip43 0 false ⟨23206, 4065, 8, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc43_0b : arcOk 43 skip43 0 true ⟨23206, 4065, 8, 6, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc43_1a : arcOk 43 skip43 1 false ⟨23206, 4065, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc43_1b : arcOk 43 skip43 1 true ⟨23206, 4065, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc43_2a : arcOk 43 skip43 2 false ⟨23206, 4065, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc43_2b : arcOk 43 skip43 2 true ⟨120095, 23206, 6, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc43_3a : arcOk 43 skip43 3 false ⟨23206, 4065, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc43_3b : arcOk 43 skip43 3 true ⟨120095, 23206, 6, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc43_4a : arcOk 43 skip43 4 false ⟨120095, 23206, 6, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc43_4b : arcOk 43 skip43 4 true ⟨120095, 23206, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc43_5a : arcOk 43 skip43 5 false ⟨96889, 23206, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc43_5b : arcOk 43 skip43 5 true ⟨120095, 23206, 5, 6, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc43_6a : arcOk 43 skip43 6 false ⟨120095, 23206, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc43_6b : arcOk 43 skip43 6 true ⟨120095, 23206, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc43_7a : arcOk 43 skip43 7 false ⟨120095, 23206, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc43_7b : arcOk 43 skip43 7 true ⟨503586, 120095, 4, 5, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc43_8a : arcOk 43 skip43 8 false ⟨263396, 120095, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc43_8b : arcOk 43 skip43 8 true ⟨503586, 120095, 4, 4, 8, 8, 12, 72⟩ = true := by decide +kernel
theorem arc43_9a : arcOk 43 skip43 9 false ⟨503586, 120095, 4, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc43_9b : arcOk 43 skip43 9 true ⟨503586, 120095, 4, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc43_10a : arcOk 43 skip43 10 false ⟨503586, 120095, 4, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc43_10b : arcOk 43 skip43 10 true ⟨503586, 120095, 4, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc43_11a : arcOk 43 skip43 11 false ⟨503586, 120095, 4, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc43_11b : arcOk 43 skip43 11 true ⟨503586, 120095, 4, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc43_12a : arcOk 43 skip43 12 false ⟨503586, 120095, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc43_12b : arcOk 43 skip43 12 true ⟨503586, 120095, 4, 0, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc43_13a : arcOk 43 skip43 13 false ⟨1127267, 503586, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc43_13b : arcOk 43 skip43 13 true ⟨503586, 120095, 4, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail43a : tailOk 43 skip43 false 120095 23206 = true := by decide +kernel
theorem tail43b : tailOk 43 skip43 true 120095 23206 = true := by decide +kernel
theorem swept43 : Swept 43 skip43 := ⟨⟨_, (.cons arc43_0a arc43_0b (.cons arc43_1a arc43_1b (.cons arc43_2a arc43_2b (.cons arc43_3a arc43_3b (.cons
  arc43_4a arc43_4b (.cons arc43_5a arc43_5b (.cons arc43_6a arc43_6b (.cons arc43_7a arc43_7b (.cons arc43_8a arc43_8b (.cons arc43_9a arc43_9b
  (.cons arc43_10a arc43_10b (.cons arc43_11a arc43_11b (.cons arc43_12a arc43_12b (.cons arc43_13a arc43_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail43a⟩, ⟨_, _, tail43b⟩⟩

theorem sweeps40 : ∀ t, 42 ≤ t → t < 44 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 42 ∨ t = 43 := by omega
  rcases h with rfl | rfl
  · exact swept42
  · exact swept43

end AsIf.Tanf
