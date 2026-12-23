import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 80 ≤ t < 84: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc80_0a : arcOk 80 skip80 0 false ⟨12725, 1258, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc80_0b : arcOk 80 skip80 0 true ⟨12725, 1258, 8, 6, 10, 9, 4, 69⟩ = true := by decide +kernel
theorem arc80_1a : arcOk 80 skip80 1 false ⟨26708, 12725, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc80_1b : arcOk 80 skip80 1 true ⟨77608, 12725, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc80_2a : arcOk 80 skip80 2 false ⟨26708, 12725, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc80_2b : arcOk 80 skip80 2 true ⟨77608, 12725, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc80_3a : arcOk 80 skip80 3 false ⟨77608, 12725, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc80_3b : arcOk 80 skip80 3 true ⟨77608, 12725, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc80_4a : arcOk 80 skip80 4 false ⟨77608, 12725, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc80_4b : arcOk 80 skip80 4 true ⟨77608, 12725, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc80_5a : arcOk 80 skip80 5 false ⟨77608, 12725, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc80_5b : arcOk 80 skip80 5 true ⟨77608, 12725, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc80_6a : arcOk 80 skip80 6 false ⟨77608, 12725, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc80_6b : arcOk 80 skip80 6 true ⟨77608, 90333, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc80_7a : arcOk 80 skip80 7 false ⟨77608, 167941, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc80_7b : arcOk 80 skip80 7 true ⟨323157, 77608, 4, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc80_8a : arcOk 80 skip80 8 false ⟨323157, 77608, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc80_8b : arcOk 80 skip80 8 true ⟨478373, 77608, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc80_9a : arcOk 80 skip80 9 false ⟨478373, 77608, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc80_9b : arcOk 80 skip80 9 true ⟨478373, 77608, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc80_10a : arcOk 80 skip80 10 false ⟨478373, 77608, 3, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc80_10b : arcOk 80 skip80 10 true ⟨555981, 478373, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc80_11a : arcOk 80 skip80 11 false ⟨555981, 478373, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc80_11b : arcOk 80 skip80 11 true ⟨555981, 478373, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc80_12a : arcOk 80 skip80 12 false ⟨555981, 1034354, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc80_12b : arcOk 80 skip80 12 true ⟨1590335, 555981, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc80_13a : arcOk 80 skip80 13 false ⟨1590335, 555981, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc80_13b : arcOk 80 skip80 13 true ⟨1590335, 555981, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail80a : tailOk 80 skip80 false 77608 12725 = true := by decide +kernel
theorem tail80b : tailOk 80 skip80 true 77608 12725 = true := by decide +kernel
theorem swept80 : Swept 80 skip80 := ⟨⟨_, (.cons arc80_0a arc80_0b (.cons arc80_1a arc80_1b (.cons arc80_2a arc80_2b (.cons arc80_3a arc80_3b (.cons
  arc80_4a arc80_4b (.cons arc80_5a arc80_5b (.cons arc80_6a arc80_6b (.cons arc80_7a arc80_7b (.cons arc80_8a arc80_8b (.cons arc80_9a arc80_9b
  (.cons arc80_10a arc80_10b (.cons arc80_11a arc80_11b (.cons arc80_12a arc80_12b (.cons arc80_13a arc80_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail80a⟩, ⟨_, _, tail80b⟩⟩

theorem arc81_0a : arcOk 81 skip81 0 false ⟨38804, 12725, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc81_0b : arcOk 81 skip81 0 true ⟨38804, 12725, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc81_1a : arcOk 81 skip81 1 false ⟨38804, 12725, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc81_1b : arcOk 81 skip81 1 true ⟨38804, 12725, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc81_2a : arcOk 81 skip81 2 false ⟨38804, 12725, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc81_2b : arcOk 81 skip81 2 true ⟨38804, 12725, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc81_3a : arcOk 81 skip81 3 false ⟨38804, 12725, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc81_3b : arcOk 81 skip81 3 true ⟨38804, 12725, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc81_4a : arcOk 81 skip81 4 false ⟨38804, 12725, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc81_4b : arcOk 81 skip81 4 true ⟨38804, 51529, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc81_5a : arcOk 81 skip81 5 false ⟨38804, 12725, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc81_5b : arcOk 81 skip81 5 true ⟨38804, 51529, 7, 4, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc81_6a : arcOk 81 skip81 6 false ⟨38804, 129137, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc81_6b : arcOk 81 skip81 6 true ⟨517177, 38804, 4, 6, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc81_7a : arcOk 81 skip81 7 false ⟨517177, 38804, 4, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc81_7b : arcOk 81 skip81 7 true ⟨517177, 38804, 4, 5, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc81_8a : arcOk 81 skip81 8 false ⟨517177, 38804, 4, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc81_8b : arcOk 81 skip81 8 true ⟨517177, 38804, 4, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc81_9a : arcOk 81 skip81 9 false ⟨517177, 38804, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc81_9b : arcOk 81 skip81 9 true ⟨517177, 38804, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc81_10a : arcOk 81 skip81 10 false ⟨517177, 38804, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc81_10b : arcOk 81 skip81 10 true ⟨555981, 517177, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc81_11a : arcOk 81 skip81 11 false ⟨555981, 517177, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc81_11b : arcOk 81 skip81 11 true ⟨1073158, 517177, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc81_12a : arcOk 81 skip81 12 false ⟨1073158, 517177, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc81_12b : arcOk 81 skip81 12 true ⟨1073158, 517177, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc81_13a : arcOk 81 skip81 13 false ⟨1073158, 517177, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc81_13b : arcOk 81 skip81 13 true ⟨1073158, 1590335, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail81a : tailOk 81 skip81 false 38804 12725 = true := by decide +kernel
theorem tail81b : tailOk 81 skip81 true 38804 12725 = true := by decide +kernel
theorem swept81 : Swept 81 skip81 := ⟨⟨_, (.cons arc81_0a arc81_0b (.cons arc81_1a arc81_1b (.cons arc81_2a arc81_2b (.cons arc81_3a arc81_3b (.cons
  arc81_4a arc81_4b (.cons arc81_5a arc81_5b (.cons arc81_6a arc81_6b (.cons arc81_7a arc81_7b (.cons arc81_8a arc81_8b (.cons arc81_9a arc81_9b
  (.cons arc81_10a arc81_10b (.cons arc81_11a arc81_11b (.cons arc81_12a arc81_12b (.cons arc81_13a arc81_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail81a⟩, ⟨_, _, tail81b⟩⟩

theorem arc82_0a : arcOk 82 skip82 0 false ⟨19402, 12725, 8, 5, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc82_0b : arcOk 82 skip82 0 true ⟨19402, 12725, 8, 5, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc82_1a : arcOk 82 skip82 1 false ⟨19402, 12725, 8, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc82_1b : arcOk 82 skip82 1 true ⟨19402, 12725, 8, 5, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc82_2a : arcOk 82 skip82 2 false ⟨19402, 12725, 8, 5, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc82_2b : arcOk 82 skip82 2 true ⟨19402, 12725, 8, 5, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc82_3a : arcOk 82 skip82 3 false ⟨19402, 51529, 8, 4, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc82_3b : arcOk 82 skip82 3 true ⟨19402, 51529, 8, 4, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc82_4a : arcOk 82 skip82 4 false ⟨19402, 51529, 8, 4, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc82_4b : arcOk 82 skip82 4 true ⟨497775, 19402, 4, 7, 7, 7, 9, 69⟩ = true := by decide +kernel
theorem arc82_5a : arcOk 82 skip82 5 false ⟨19402, 129137, 8, 4, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc82_5b : arcOk 82 skip82 5 true ⟨497775, 19402, 4, 7, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc82_6a : arcOk 82 skip82 6 false ⟨323157, 19402, 4, 7, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc82_6b : arcOk 82 skip82 6 true ⟨517177, 19402, 4, 6, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc82_7a : arcOk 82 skip82 7 false ⟨517177, 19402, 4, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc82_7b : arcOk 82 skip82 7 true ⟨517177, 19402, 4, 6, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc82_8a : arcOk 82 skip82 8 false ⟨517177, 19402, 3, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc82_8b : arcOk 82 skip82 8 true ⟨517177, 19402, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc82_9a : arcOk 82 skip82 9 false ⟨517177, 19402, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc82_9b : arcOk 82 skip82 9 true ⟨517177, 19402, 2, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc82_10a : arcOk 82 skip82 10 false ⟨517177, 19402, 3, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc82_10b : arcOk 82 skip82 10 true ⟨536579, 517177, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc82_11a : arcOk 82 skip82 11 false ⟨536579, 517177, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc82_11b : arcOk 82 skip82 11 true ⟨536579, 517177, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc82_12a : arcOk 82 skip82 12 false ⟨536579, 517177, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc82_12b : arcOk 82 skip82 12 true ⟨536579, 1590335, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc82_13a : arcOk 82 skip82 13 false ⟨536579, 1590335, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc82_13b : arcOk 82 skip82 13 true ⟨536579, 517177, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail82a : tailOk 82 skip82 false 19402 12725 = true := by decide +kernel
theorem tail82b : tailOk 82 skip82 true 19402 12725 = true := by decide +kernel
theorem swept82 : Swept 82 skip82 := ⟨⟨_, (.cons arc82_0a arc82_0b (.cons arc82_1a arc82_1b (.cons arc82_2a arc82_2b (.cons arc82_3a arc82_3b (.cons
  arc82_4a arc82_4b (.cons arc82_5a arc82_5b (.cons arc82_6a arc82_6b (.cons arc82_7a arc82_7b (.cons arc82_8a arc82_8b (.cons arc82_9a arc82_9b
  (.cons arc82_10a arc82_10b (.cons arc82_11a arc82_11b (.cons arc82_12a arc82_12b (.cons arc82_13a arc82_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail82a⟩, ⟨_, _, tail82b⟩⟩

theorem arc83_0a : arcOk 83 skip83 0 false ⟨9701, 3024, 9, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc83_0b : arcOk 83 skip83 0 true ⟨9701, 3024, 9, 5, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc83_1a : arcOk 83 skip83 1 false ⟨9701, 3024, 9, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc83_1b : arcOk 83 skip83 1 true ⟨9701, 41828, 9, 4, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc83_2a : arcOk 83 skip83 2 false ⟨9701, 3024, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc83_2b : arcOk 83 skip83 2 true ⟨9701, 41828, 9, 4, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc83_3a : arcOk 83 skip83 3 false ⟨9701, 3024, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc83_3b : arcOk 83 skip83 3 true ⟨507476, 9701, 4, 8, 7, 7, 8, 69⟩ = true := by decide +kernel
theorem arc83_4a : arcOk 83 skip83 4 false ⟨313456, 9701, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc83_4b : arcOk 83 skip83 4 true ⟨507476, 9701, 4, 8, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc83_5a : arcOk 83 skip83 5 false ⟨507476, 9701, 4, 8, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc83_5b : arcOk 83 skip83 5 true ⟨517177, 9701, 4, 7, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc83_6a : arcOk 83 skip83 6 false ⟨517177, 9701, 4, 8, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc83_6b : arcOk 83 skip83 6 true ⟨517177, 9701, 4, 7, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc83_7a : arcOk 83 skip83 7 false ⟨526878, 9701, 3, 7, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc83_7b : arcOk 83 skip83 7 true ⟨526878, 9701, 3, 6, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc83_8a : arcOk 83 skip83 8 false ⟨526878, 9701, 3, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc83_8b : arcOk 83 skip83 8 true ⟨526878, 9701, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc83_9a : arcOk 83 skip83 9 false ⟨526878, 9701, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc83_9b : arcOk 83 skip83 9 true ⟨526878, 9701, 2, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc83_10a : arcOk 83 skip83 10 false ⟨526878, 9701, 2, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc83_10b : arcOk 83 skip83 10 true ⟨526878, 9701, 3, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc83_11a : arcOk 83 skip83 11 false ⟨526878, 9701, 3, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc83_11b : arcOk 83 skip83 11 true ⟨1600036, 536579, 2, 2, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc83_12a : arcOk 83 skip83 12 false ⟨526878, 536579, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc83_12b : arcOk 83 skip83 12 true ⟨1600036, 536579, 2, 2, 10, 10, 15, 74⟩ = true := by decide +kernel
theorem arc83_13a : arcOk 83 skip83 13 false ⟨1600036, 536579, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc83_13b : arcOk 83 skip83 13 true ⟨1600036, 536579, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail83a : tailOk 83 skip83 false 9701 3024 = true := by decide +kernel
theorem tail83b : tailOk 83 skip83 true 9701 3024 = true := by decide +kernel
theorem swept83 : Swept 83 skip83 := ⟨⟨_, (.cons arc83_0a arc83_0b (.cons arc83_1a arc83_1b (.cons arc83_2a arc83_2b (.cons arc83_3a arc83_3b (.cons
  arc83_4a arc83_4b (.cons arc83_5a arc83_5b (.cons arc83_6a arc83_6b (.cons arc83_7a arc83_7b (.cons arc83_8a arc83_8b (.cons arc83_9a arc83_9b
  (.cons arc83_10a arc83_10b (.cons arc83_11a arc83_11b (.cons arc83_12a arc83_12b (.cons arc83_13a arc83_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail83a⟩, ⟨_, _, tail83b⟩⟩

theorem sweeps21 : ∀ t, 80 ≤ t → t < 84 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 80 ∨ t = 81 ∨ t = 82 ∨ t = 83 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept80
  · exact swept81
  · exact swept82
  · exact swept83

end AsIf.Tanf
