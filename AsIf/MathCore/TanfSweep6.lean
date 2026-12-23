import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 20 ≤ t < 22: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc20_0a : arcOk 20 skip20 0 false ⟨102943, 1, 6, 8, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc20_0b : arcOk 20 skip20 0 true ⟨102943, 1, 5, 8, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc20_1a : arcOk 20 skip20 1 false ⟨102943, 1, 5, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc20_1b : arcOk 20 skip20 1 true ⟨102943, 1, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc20_2a : arcOk 20 skip20 2 false ⟨102943, 1, 5, 8, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc20_2b : arcOk 20 skip20 2 true ⟨102943, 1, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc20_3a : arcOk 20 skip20 3 false ⟨102943, 1, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc20_3b : arcOk 20 skip20 3 true ⟨102943, 1, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc20_4a : arcOk 20 skip20 4 false ⟨102943, 1, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc20_4b : arcOk 20 skip20 4 true ⟨102943, 1, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc20_5a : arcOk 20 skip20 5 false ⟨102943, 1, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc20_5b : arcOk 20 skip20 5 true ⟨102944, 102943, 6, 4, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc20_6a : arcOk 20 skip20 6 false ⟨102943, 102944, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc20_6b : arcOk 20 skip20 6 true ⟨102944, 102943, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc20_7a : arcOk 20 skip20 7 false ⟨205887, 102944, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc20_7b : arcOk 20 skip20 7 true ⟨308831, 102944, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc20_8a : arcOk 20 skip20 8 false ⟨308831, 102944, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc20_8b : arcOk 20 skip20 8 true ⟨308831, 102944, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc20_9a : arcOk 20 skip20 9 false ⟨308831, 102944, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc20_9b : arcOk 20 skip20 9 true ⟨308831, 411775, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc20_10a : arcOk 20 skip20 10 false ⟨308831, 411775, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc20_10b : arcOk 20 skip20 10 true ⟨720606, 308831, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc20_11a : arcOk 20 skip20 11 false ⟨720606, 308831, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc20_11b : arcOk 20 skip20 11 true ⟨720606, 308831, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc20_12a : arcOk 20 skip20 12 false ⟨720606, 308831, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc20_12b : arcOk 20 skip20 12 true ⟨1029437, 720606, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc20_13a : arcOk 20 skip20 13 false ⟨1750043, 720606, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc20_13b : arcOk 20 skip20 13 true ⟨1750043, 720606, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail20a : tailOk 20 skip20 false 308831 102944 = true := by decide +kernel
theorem tail20b : tailOk 20 skip20 true 308831 102944 = true := by decide +kernel
theorem swept20 : Swept 20 skip20 := ⟨⟨_, (.cons arc20_0a arc20_0b (.cons arc20_1a arc20_1b (.cons arc20_2a arc20_2b (.cons arc20_3a arc20_3b (.cons
  arc20_4a arc20_4b (.cons arc20_5a arc20_5b (.cons arc20_6a arc20_6b (.cons arc20_7a arc20_7b (.cons arc20_8a arc20_8b (.cons arc20_9a arc20_9b
  (.cons arc20_10a arc20_10b (.cons arc20_11a arc20_11b (.cons arc20_12a arc20_12b (.cons arc20_13a arc20_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail20a⟩, ⟨_, _, tail20b⟩⟩

theorem arc21_0a : arcOk 21 skip21 0 false ⟨51471, 1, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc21_0b : arcOk 21 skip21 0 true ⟨51471, 1, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc21_1a : arcOk 21 skip21 1 false ⟨51471, 1, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc21_1b : arcOk 21 skip21 1 true ⟨51471, 1, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc21_2a : arcOk 21 skip21 2 false ⟨51471, 1, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc21_2b : arcOk 21 skip21 2 true ⟨51471, 1, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc21_3a : arcOk 21 skip21 3 false ⟨51471, 1, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc21_3b : arcOk 21 skip21 3 true ⟨51472, 51471, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc21_4a : arcOk 21 skip21 4 false ⟨51472, 51471, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc21_4b : arcOk 21 skip21 4 true ⟨51472, 51471, 7, 5, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc21_5a : arcOk 21 skip21 5 false ⟨51472, 51471, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc21_5b : arcOk 21 skip21 5 true ⟨51472, 102943, 7, 4, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc21_6a : arcOk 21 skip21 6 false ⟨154415, 51472, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc21_6b : arcOk 21 skip21 6 true ⟨257359, 51472, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc21_7a : arcOk 21 skip21 7 false ⟨257359, 51472, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc21_7b : arcOk 21 skip21 7 true ⟨308831, 51472, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc21_8a : arcOk 21 skip21 8 false ⟨308831, 51472, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc21_8b : arcOk 21 skip21 8 true ⟨360303, 308831, 4, 3, 8, 8, 12, 72⟩ = true := by decide +kernel
theorem arc21_9a : arcOk 21 skip21 9 false ⟨308831, 51472, 3, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc21_9b : arcOk 21 skip21 9 true ⟨360303, 308831, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc21_10a : arcOk 21 skip21 10 false ⟨360303, 308831, 4, 3, 3, 2, 12, 67⟩ = true := by decide +kernel
theorem arc21_10b : arcOk 21 skip21 10 true ⟨360303, 308831, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc21_11a : arcOk 21 skip21 11 false ⟨360303, 308831, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc21_11b : arcOk 21 skip21 11 true ⟨1029437, 360303, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc21_12a : arcOk 21 skip21 12 false ⟨1389740, 360303, 2, 3, 3, 2, 14, 68⟩ = true := by decide +kernel
theorem arc21_12b : arcOk 21 skip21 12 true ⟨1750043, 360303, 1, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc21_13a : arcOk 21 skip21 13 false ⟨2110346, 360303, 1, 3, 3, 2, 15, 69⟩ = true := by decide +kernel
theorem arc21_13b : arcOk 21 skip21 13 true ⟨2110346, 360303, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail21a : tailOk 21 skip21 false 360303 308831 = true := by decide +kernel
theorem tail21b : tailOk 21 skip21 true 360303 308831 = true := by decide +kernel
theorem swept21 : Swept 21 skip21 := ⟨⟨_, (.cons arc21_0a arc21_0b (.cons arc21_1a arc21_1b (.cons arc21_2a arc21_2b (.cons arc21_3a arc21_3b (.cons
  arc21_4a arc21_4b (.cons arc21_5a arc21_5b (.cons arc21_6a arc21_6b (.cons arc21_7a arc21_7b (.cons arc21_8a arc21_8b (.cons arc21_9a arc21_9b
  (.cons arc21_10a arc21_10b (.cons arc21_11a arc21_11b (.cons arc21_12a arc21_12b (.cons arc21_13a arc21_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail21a⟩, ⟨_, _, tail21b⟩⟩

theorem sweeps6 : ∀ t, 20 ≤ t → t < 22 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 20 ∨ t = 21 := by omega
  rcases h with rfl | rfl
  · exact swept20
  · exact swept21

end AsIf.Tanf
