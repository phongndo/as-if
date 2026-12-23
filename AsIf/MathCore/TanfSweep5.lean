import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 16 ≤ t < 20: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc16_0a : arcOk 16 skip16 0 false ⟨1, 0, 13, 0, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc16_0b : arcOk 16 skip16 0 true ⟨1, 0, 13, 0, 10, 9, 4, 69⟩ = true := by decide +kernel
theorem arc16_1a : arcOk 16 skip16 1 false ⟨1647099, 1, 1, 12, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc16_1b : arcOk 16 skip16 1 true ⟨1647099, 1, 2, 11, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc16_2a : arcOk 16 skip16 2 false ⟨1647099, 1, 1, 12, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc16_2b : arcOk 16 skip16 2 true ⟨1647099, 1, 2, 11, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc16_3a : arcOk 16 skip16 3 false ⟨1, 0, 12, 0, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc16_3b : arcOk 16 skip16 3 true ⟨1647099, 1, 2, 10, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc16_4a : arcOk 16 skip16 4 false ⟨1647099, 1, 2, 10, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc16_4b : arcOk 16 skip16 4 true ⟨1647099, 1, 2, 9, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc16_5a : arcOk 16 skip16 5 false ⟨1647099, 1, 2, 10, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc16_5b : arcOk 16 skip16 5 true ⟨1647099, 1, 2, 9, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc16_6a : arcOk 16 skip16 6 false ⟨1647099, 1, 2, 9, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc16_6b : arcOk 16 skip16 6 true ⟨1647099, 1, 2, 8, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc16_7a : arcOk 16 skip16 7 false ⟨1647099, 1, 2, 8, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc16_7b : arcOk 16 skip16 7 true ⟨1647099, 1, 2, 7, 10, 10, 10, 74⟩ = true := by decide +kernel
theorem arc16_8a : arcOk 16 skip16 8 false ⟨1647099, 1, 2, 7, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc16_8b : arcOk 16 skip16 8 true ⟨1647099, 1, 2, 6, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc16_9a : arcOk 16 skip16 9 false ⟨1647099, 1, 2, 6, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc16_9b : arcOk 16 skip16 9 true ⟨1647099, 1, 2, 5, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc16_10a : arcOk 16 skip16 10 false ⟨1647099, 1, 2, 5, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc16_10b : arcOk 16 skip16 10 true ⟨1647099, 1, 2, 4, 10, 10, 13, 74⟩ = true := by decide +kernel
theorem arc16_11a : arcOk 16 skip16 11 false ⟨1647099, 1, 2, 4, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc16_11b : arcOk 16 skip16 11 true ⟨1647099, 1, 2, 3, 10, 10, 14, 74⟩ = true := by decide +kernel
theorem arc16_12a : arcOk 16 skip16 12 false ⟨1647099, 1, 2, 3, 3, 2, 14, 66⟩ = true := by decide +kernel
theorem arc16_12b : arcOk 16 skip16 12 true ⟨1647099, 1, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc16_13a : arcOk 16 skip16 13 false ⟨1647099, 1, 2, 2, 3, 2, 15, 66⟩ = true := by decide +kernel
theorem arc16_13b : arcOk 16 skip16 13 true ⟨1647099, 1, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail16a : tailOk 16 skip16 false 1 0 = true := by decide +kernel
theorem tail16b : tailOk 16 skip16 true 1 0 = true := by decide +kernel
theorem swept16 : Swept 16 skip16 := ⟨⟨_, (.cons arc16_0a arc16_0b (.cons arc16_1a arc16_1b (.cons arc16_2a arc16_2b (.cons arc16_3a arc16_3b (.cons
  arc16_4a arc16_4b (.cons arc16_5a arc16_5b (.cons arc16_6a arc16_6b (.cons arc16_7a arc16_7b (.cons arc16_8a arc16_8b (.cons arc16_9a arc16_9b
  (.cons arc16_10a arc16_10b (.cons arc16_11a arc16_11b (.cons arc16_12a arc16_12b (.cons arc16_13a arc16_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail16a⟩, ⟨_, _, tail16b⟩⟩

theorem arc17_0a : arcOk 17 skip17 0 false ⟨823549, 1, 3, 11, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc17_0b : arcOk 17 skip17 0 true ⟨823549, 1, 2, 11, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc17_1a : arcOk 17 skip17 1 false ⟨823549, 1, 2, 11, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc17_1b : arcOk 17 skip17 1 true ⟨823549, 1, 3, 10, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc17_2a : arcOk 17 skip17 2 false ⟨823549, 1, 2, 11, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc17_2b : arcOk 17 skip17 2 true ⟨823549, 1, 3, 10, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc17_3a : arcOk 17 skip17 3 false ⟨823549, 1, 3, 9, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc17_3b : arcOk 17 skip17 3 true ⟨823549, 1, 3, 9, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc17_4a : arcOk 17 skip17 4 false ⟨823549, 1, 3, 9, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc17_4b : arcOk 17 skip17 4 true ⟨823549, 1, 3, 8, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc17_5a : arcOk 17 skip17 5 false ⟨823549, 1, 3, 9, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc17_5b : arcOk 17 skip17 5 true ⟨823549, 1, 3, 8, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc17_6a : arcOk 17 skip17 6 false ⟨823549, 1, 3, 8, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc17_6b : arcOk 17 skip17 6 true ⟨823549, 1, 3, 7, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc17_7a : arcOk 17 skip17 7 false ⟨823549, 1, 3, 7, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc17_7b : arcOk 17 skip17 7 true ⟨823549, 1, 3, 6, 10, 10, 10, 74⟩ = true := by decide +kernel
theorem arc17_8a : arcOk 17 skip17 8 false ⟨823549, 1, 3, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc17_8b : arcOk 17 skip17 8 true ⟨823549, 1, 3, 5, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc17_9a : arcOk 17 skip17 9 false ⟨823549, 1, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc17_9b : arcOk 17 skip17 9 true ⟨823549, 1, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc17_10a : arcOk 17 skip17 10 false ⟨823549, 1, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc17_10b : arcOk 17 skip17 10 true ⟨823549, 1, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc17_11a : arcOk 17 skip17 11 false ⟨823549, 1, 3, 3, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc17_11b : arcOk 17 skip17 11 true ⟨823549, 823550, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc17_12a : arcOk 17 skip17 12 false ⟨823549, 823550, 3, 2, 3, 2, 14, 66⟩ = true := by decide +kernel
theorem arc17_12b : arcOk 17 skip17 12 true ⟨1647099, 823550, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc17_13a : arcOk 17 skip17 13 false ⟨1647099, 823550, 2, 2, 3, 2, 15, 66⟩ = true := by decide +kernel
theorem arc17_13b : arcOk 17 skip17 13 true ⟨1647099, 823550, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail17a : tailOk 17 skip17 false 1 0 = true := by decide +kernel
theorem tail17b : tailOk 17 skip17 true 1 0 = true := by decide +kernel
theorem swept17 : Swept 17 skip17 := ⟨⟨_, (.cons arc17_0a arc17_0b (.cons arc17_1a arc17_1b (.cons arc17_2a arc17_2b (.cons arc17_3a arc17_3b (.cons
  arc17_4a arc17_4b (.cons arc17_5a arc17_5b (.cons arc17_6a arc17_6b (.cons arc17_7a arc17_7b (.cons arc17_8a arc17_8b (.cons arc17_9a arc17_9b
  (.cons arc17_10a arc17_10b (.cons arc17_11a arc17_11b (.cons arc17_12a arc17_12b (.cons arc17_13a arc17_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail17a⟩, ⟨_, _, tail17b⟩⟩

theorem arc18_0a : arcOk 18 skip18 0 false ⟨411774, 1, 4, 10, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc18_0b : arcOk 18 skip18 0 true ⟨411774, 1, 3, 10, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc18_1a : arcOk 18 skip18 1 false ⟨411774, 1, 3, 10, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc18_1b : arcOk 18 skip18 1 true ⟨411774, 1, 4, 9, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc18_2a : arcOk 18 skip18 2 false ⟨411774, 1, 3, 10, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc18_2b : arcOk 18 skip18 2 true ⟨411774, 1, 4, 9, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc18_3a : arcOk 18 skip18 3 false ⟨411774, 1, 4, 8, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc18_3b : arcOk 18 skip18 3 true ⟨411774, 1, 4, 8, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc18_4a : arcOk 18 skip18 4 false ⟨411774, 1, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc18_4b : arcOk 18 skip18 4 true ⟨411774, 1, 4, 7, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc18_5a : arcOk 18 skip18 5 false ⟨411774, 1, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc18_5b : arcOk 18 skip18 5 true ⟨411774, 1, 4, 7, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc18_6a : arcOk 18 skip18 6 false ⟨411774, 1, 4, 7, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc18_6b : arcOk 18 skip18 6 true ⟨411774, 1, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc18_7a : arcOk 18 skip18 7 false ⟨411774, 1, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc18_7b : arcOk 18 skip18 7 true ⟨411774, 1, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc18_8a : arcOk 18 skip18 8 false ⟨411774, 1, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc18_8b : arcOk 18 skip18 8 true ⟨411774, 1, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc18_9a : arcOk 18 skip18 9 false ⟨411774, 1, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc18_9b : arcOk 18 skip18 9 true ⟨411775, 411774, 4, 3, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc18_10a : arcOk 18 skip18 10 false ⟨411774, 411775, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc18_10b : arcOk 18 skip18 10 true ⟨411775, 411774, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc18_11a : arcOk 18 skip18 11 false ⟨411775, 411774, 4, 2, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc18_11b : arcOk 18 skip18 11 true ⟨2058874, 411775, 2, 3, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc18_12a : arcOk 18 skip18 12 false ⟨1235324, 411775, 2, 3, 3, 2, 14, 66⟩ = true := by decide +kernel
theorem arc18_12b : arcOk 18 skip18 12 true ⟨2058874, 411775, 2, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc18_13a : arcOk 18 skip18 13 false ⟨2058874, 411775, 2, 2, 3, 2, 15, 67⟩ = true := by decide +kernel
theorem arc18_13b : arcOk 18 skip18 13 true ⟨2058874, 411775, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail18a : tailOk 18 skip18 false 1 0 = true := by decide +kernel
theorem tail18b : tailOk 18 skip18 true 1 0 = true := by decide +kernel
theorem swept18 : Swept 18 skip18 := ⟨⟨_, (.cons arc18_0a arc18_0b (.cons arc18_1a arc18_1b (.cons arc18_2a arc18_2b (.cons arc18_3a arc18_3b (.cons
  arc18_4a arc18_4b (.cons arc18_5a arc18_5b (.cons arc18_6a arc18_6b (.cons arc18_7a arc18_7b (.cons arc18_8a arc18_8b (.cons arc18_9a arc18_9b
  (.cons arc18_10a arc18_10b (.cons arc18_11a arc18_11b (.cons arc18_12a arc18_12b (.cons arc18_13a arc18_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail18a⟩, ⟨_, _, tail18b⟩⟩

theorem arc19_0a : arcOk 19 skip19 0 false ⟨205887, 1, 5, 9, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc19_0b : arcOk 19 skip19 0 true ⟨205887, 1, 4, 9, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc19_1a : arcOk 19 skip19 1 false ⟨205887, 1, 4, 9, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc19_1b : arcOk 19 skip19 1 true ⟨205887, 1, 5, 8, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc19_2a : arcOk 19 skip19 2 false ⟨205887, 1, 4, 9, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc19_2b : arcOk 19 skip19 2 true ⟨205887, 1, 5, 8, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc19_3a : arcOk 19 skip19 3 false ⟨205887, 1, 5, 7, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc19_3b : arcOk 19 skip19 3 true ⟨205887, 1, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc19_4a : arcOk 19 skip19 4 false ⟨205887, 1, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc19_4b : arcOk 19 skip19 4 true ⟨205887, 1, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc19_5a : arcOk 19 skip19 5 false ⟨205887, 1, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc19_5b : arcOk 19 skip19 5 true ⟨205887, 1, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc19_6a : arcOk 19 skip19 6 false ⟨205887, 1, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc19_6b : arcOk 19 skip19 6 true ⟨205887, 1, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc19_7a : arcOk 19 skip19 7 false ⟨205887, 1, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc19_7b : arcOk 19 skip19 7 true ⟨205887, 1, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc19_8a : arcOk 19 skip19 8 false ⟨205887, 1, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc19_8b : arcOk 19 skip19 8 true ⟨411775, 205887, 4, 4, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc19_9a : arcOk 19 skip19 9 false ⟨411775, 205887, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc19_9b : arcOk 19 skip19 9 true ⟨411775, 205887, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc19_10a : arcOk 19 skip19 10 false ⟨411775, 205887, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc19_10b : arcOk 19 skip19 10 true ⟨1029437, 411775, 3, 3, 8, 8, 14, 72⟩ = true := by decide +kernel
theorem arc19_11a : arcOk 19 skip19 11 false ⟨617662, 411775, 3, 3, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc19_11b : arcOk 19 skip19 11 true ⟨1029437, 411775, 3, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc19_12a : arcOk 19 skip19 12 false ⟨411775, 1029437, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc19_12b : arcOk 19 skip19 12 true ⟨1029437, 411775, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc19_13a : arcOk 19 skip19 13 false ⟨1441212, 1029437, 2, 2, 3, 2, 15, 67⟩ = true := by decide +kernel
theorem arc19_13b : arcOk 19 skip19 13 true ⟨1029437, 1441212, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail19a : tailOk 19 skip19 false 205887 1 = true := by decide +kernel
theorem tail19b : tailOk 19 skip19 true 205887 1 = true := by decide +kernel
theorem swept19 : Swept 19 skip19 := ⟨⟨_, (.cons arc19_0a arc19_0b (.cons arc19_1a arc19_1b (.cons arc19_2a arc19_2b (.cons arc19_3a arc19_3b (.cons
  arc19_4a arc19_4b (.cons arc19_5a arc19_5b (.cons arc19_6a arc19_6b (.cons arc19_7a arc19_7b (.cons arc19_8a arc19_8b (.cons arc19_9a arc19_9b
  (.cons arc19_10a arc19_10b (.cons arc19_11a arc19_11b (.cons arc19_12a arc19_12b (.cons arc19_13a arc19_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail19a⟩, ⟨_, _, tail19b⟩⟩

theorem sweeps5 : ∀ t, 16 ≤ t → t < 20 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept16
  · exact swept17
  · exact swept18
  · exact swept19

end AsIf.Tanf
