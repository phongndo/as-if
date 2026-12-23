import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 48 ≤ t < 52: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc48_0a : arcOk 48 skip48 0 false ⟨23243, 19363, 8, 5, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc48_0b : arcOk 48 skip48 0 true ⟨23243, 19363, 8, 5, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc48_1a : arcOk 48 skip48 1 false ⟨23243, 19363, 8, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc48_1b : arcOk 48 skip48 1 true ⟨23243, 19363, 8, 5, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc48_2a : arcOk 48 skip48 2 false ⟨23243, 19363, 8, 5, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc48_2b : arcOk 48 skip48 2 true ⟨23243, 19363, 8, 5, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc48_3a : arcOk 48 skip48 3 false ⟨23243, 19363, 8, 5, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc48_3b : arcOk 48 skip48 3 true ⟨251793, 23243, 5, 7, 7, 7, 8, 69⟩ = true := by decide +kernel
theorem arc48_4a : arcOk 48 skip48 4 false ⟨158821, 23243, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc48_4b : arcOk 48 skip48 4 true ⟨251793, 23243, 5, 6, 7, 7, 9, 69⟩ = true := by decide +kernel
theorem arc48_5a : arcOk 48 skip48 5 false ⟨158821, 23243, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc48_5b : arcOk 48 skip48 5 true ⟨251793, 23243, 5, 6, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc48_6a : arcOk 48 skip48 6 false ⟨251793, 23243, 5, 7, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc48_6b : arcOk 48 skip48 6 true ⟨251793, 23243, 5, 6, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc48_7a : arcOk 48 skip48 7 false ⟨251793, 23243, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc48_7b : arcOk 48 skip48 7 true ⟨251793, 23243, 4, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc48_8a : arcOk 48 skip48 8 false ⟨251793, 23243, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc48_8b : arcOk 48 skip48 8 true ⟨275036, 251793, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc48_9a : arcOk 48 skip48 9 false ⟨275036, 251793, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc48_9b : arcOk 48 skip48 9 true ⟨526829, 251793, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc48_10a : arcOk 48 skip48 10 false ⟨526829, 251793, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc48_10b : arcOk 48 skip48 10 true ⟨526829, 251793, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc48_11a : arcOk 48 skip48 11 false ⟨526829, 251793, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc48_11b : arcOk 48 skip48 11 true ⟨526829, 778622, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc48_12a : arcOk 48 skip48 12 false ⟨526829, 778622, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc48_12b : arcOk 48 skip48 12 true ⟨1305451, 526829, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc48_13a : arcOk 48 skip48 13 false ⟨1832280, 526829, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc48_13b : arcOk 48 skip48 13 true ⟨1832280, 526829, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail48a : tailOk 48 skip48 false 251793 23243 = true := by decide +kernel
theorem tail48b : tailOk 48 skip48 true 251793 23243 = true := by decide +kernel
theorem swept48 : Swept 48 skip48 := ⟨⟨_, (.cons arc48_0a arc48_0b (.cons arc48_1a arc48_1b (.cons arc48_2a arc48_2b (.cons arc48_3a arc48_3b (.cons
  arc48_4a arc48_4b (.cons arc48_5a arc48_5b (.cons arc48_6a arc48_6b (.cons arc48_7a arc48_7b (.cons arc48_8a arc48_8b (.cons arc48_9a arc48_9b
  (.cons arc48_10a arc48_10b (.cons arc48_11a arc48_11b (.cons arc48_12a arc48_12b (.cons arc48_13a arc48_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail48a⟩, ⟨_, _, tail48b⟩⟩

theorem arc49_0a : arcOk 49 skip49 0 false ⟨23243, 21303, 8, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc49_0b : arcOk 49 skip49 0 true ⟨23243, 21303, 8, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc49_1a : arcOk 49 skip49 1 false ⟨23243, 21303, 8, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc49_1b : arcOk 49 skip49 1 true ⟨67789, 23243, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc49_2a : arcOk 49 skip49 2 false ⟨23243, 21303, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc49_2b : arcOk 49 skip49 2 true ⟨23243, 21303, 7, 5, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc49_3a : arcOk 49 skip49 3 false ⟨23243, 21303, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc49_3b : arcOk 49 skip49 3 true ⟨114275, 23243, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc49_4a : arcOk 49 skip49 4 false ⟨114275, 23243, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc49_4b : arcOk 49 skip49 4 true ⟨114275, 23243, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc49_5a : arcOk 49 skip49 5 false ⟨114275, 23243, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc49_5b : arcOk 49 skip49 5 true ⟨114275, 23243, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc49_6a : arcOk 49 skip49 6 false ⟨114275, 23243, 5, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc49_6b : arcOk 49 skip49 6 true ⟨137518, 114275, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc49_7a : arcOk 49 skip49 7 false ⟨137518, 114275, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc49_7b : arcOk 49 skip49 7 true ⟨137518, 251793, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc49_8a : arcOk 49 skip49 8 false ⟨137518, 251793, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc49_8b : arcOk 49 skip49 8 true ⟨389311, 137518, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc49_9a : arcOk 49 skip49 9 false ⟨389311, 137518, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc49_9b : arcOk 49 skip49 9 true ⟨389311, 137518, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc49_10a : arcOk 49 skip49 10 false ⟨389311, 137518, 3, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc49_10b : arcOk 49 skip49 10 true ⟨526829, 389311, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc49_11a : arcOk 49 skip49 11 false ⟨526829, 389311, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc49_11b : arcOk 49 skip49 11 true ⟨526829, 916140, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc49_12a : arcOk 49 skip49 12 false ⟨526829, 916140, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc49_12b : arcOk 49 skip49 12 true ⟨916140, 526829, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc49_13a : arcOk 49 skip49 13 false ⟨916140, 526829, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc49_13b : arcOk 49 skip49 13 true ⟨916140, 526829, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail49a : tailOk 49 skip49 false 137518 114275 = true := by decide +kernel
theorem tail49b : tailOk 49 skip49 true 137518 114275 = true := by decide +kernel
theorem swept49 : Swept 49 skip49 := ⟨⟨_, (.cons arc49_0a arc49_0b (.cons arc49_1a arc49_1b (.cons arc49_2a arc49_2b (.cons arc49_3a arc49_3b (.cons
  arc49_4a arc49_4b (.cons arc49_5a arc49_5b (.cons arc49_6a arc49_6b (.cons arc49_7a arc49_7b (.cons arc49_8a arc49_8b (.cons arc49_9a arc49_9b
  (.cons arc49_10a arc49_10b (.cons arc49_11a arc49_11b (.cons arc49_12a arc49_12b (.cons arc49_13a arc49_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail49a⟩, ⟨_, _, tail49b⟩⟩

theorem arc50_0a : arcOk 50 skip50 0 false ⟨22273, 970, 7, 7, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc50_0b : arcOk 50 skip50 0 true ⟨22273, 970, 7, 7, 10, 9, 4, 69⟩ = true := by decide +kernel
theorem arc50_1a : arcOk 50 skip50 1 false ⟨22273, 23243, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc50_1b : arcOk 50 skip50 1 true ⟨22273, 23243, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc50_2a : arcOk 50 skip50 2 false ⟨22273, 23243, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc50_2b : arcOk 50 skip50 2 true ⟨68759, 45516, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc50_3a : arcOk 50 skip50 3 false ⟨23243, 22273, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc50_3b : arcOk 50 skip50 3 true ⟨68759, 45516, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc50_4a : arcOk 50 skip50 4 false ⟨68759, 45516, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc50_4b : arcOk 50 skip50 4 true ⟨68759, 45516, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc50_5a : arcOk 50 skip50 5 false ⟨68759, 45516, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc50_5b : arcOk 50 skip50 5 true ⟨68759, 45516, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc50_6a : arcOk 50 skip50 6 false ⟨68759, 45516, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc50_6b : arcOk 50 skip50 6 true ⟨68759, 183034, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc50_7a : arcOk 50 skip50 7 false ⟨68759, 183034, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc50_7b : arcOk 50 skip50 7 true ⟨458070, 68759, 4, 5, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc50_8a : arcOk 50 skip50 8 false ⟨458070, 68759, 4, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc50_8b : arcOk 50 skip50 8 true ⟨458070, 68759, 4, 4, 8, 8, 12, 72⟩ = true := by decide +kernel
theorem arc50_9a : arcOk 50 skip50 9 false ⟨458070, 68759, 4, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc50_9b : arcOk 50 skip50 9 true ⟨458070, 68759, 4, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc50_10a : arcOk 50 skip50 10 false ⟨458070, 68759, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc50_10b : arcOk 50 skip50 10 true ⟨458070, 68759, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc50_11a : arcOk 50 skip50 11 false ⟨458070, 68759, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc50_11b : arcOk 50 skip50 11 true ⟨458070, 68759, 4, 1, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc50_12a : arcOk 50 skip50 12 false ⟨458070, 68759, 4, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc50_12b : arcOk 50 skip50 12 true ⟨458070, 68759, 4, 0, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc50_13a : arcOk 50 skip50 13 false ⟨458070, 68759, 4, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc50_13b : arcOk 50 skip50 13 true ⟨458070, 68759, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail50a : tailOk 50 skip50 false 68759 45516 = true := by decide +kernel
theorem tail50b : tailOk 50 skip50 true 68759 45516 = true := by decide +kernel
theorem swept50 : Swept 50 skip50 := ⟨⟨_, (.cons arc50_0a arc50_0b (.cons arc50_1a arc50_1b (.cons arc50_2a arc50_2b (.cons arc50_3a arc50_3b (.cons
  arc50_4a arc50_4b (.cons arc50_5a arc50_5b (.cons arc50_6a arc50_6b (.cons arc50_7a arc50_7b (.cons arc50_8a arc50_8b (.cons arc50_9a arc50_9b
  (.cons arc50_10a arc50_10b (.cons arc50_11a arc50_11b (.cons arc50_12a arc50_12b (.cons arc50_13a arc50_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail50a⟩, ⟨_, _, tail50b⟩⟩

theorem arc51_0a : arcOk 51 skip51 0 false ⟨22758, 485, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc51_0b : arcOk 51 skip51 0 true ⟨22758, 485, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc51_1a : arcOk 51 skip51 1 false ⟨22758, 485, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc51_1b : arcOk 51 skip51 1 true ⟨22758, 485, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc51_2a : arcOk 51 skip51 2 false ⟨22758, 485, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc51_2b : arcOk 51 skip51 2 true ⟨68759, 22758, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc51_3a : arcOk 51 skip51 3 false ⟨68759, 22758, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc51_3b : arcOk 51 skip51 3 true ⟨68759, 22758, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc51_4a : arcOk 51 skip51 4 false ⟨68759, 22758, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc51_4b : arcOk 51 skip51 4 true ⟨68759, 22758, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc51_5a : arcOk 51 skip51 5 false ⟨68759, 22758, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc51_5b : arcOk 51 skip51 5 true ⟨229035, 68759, 5, 5, 7, 7, 10, 69⟩ = true := by decide +kernel
theorem arc51_6a : arcOk 51 skip51 6 false ⟨68759, 91517, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc51_6b : arcOk 51 skip51 6 true ⟨229035, 68759, 5, 5, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc51_7a : arcOk 51 skip51 7 false ⟨229035, 68759, 5, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc51_7b : arcOk 51 skip51 7 true ⟨229035, 68759, 5, 4, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc51_8a : arcOk 51 skip51 8 false ⟨229035, 68759, 5, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc51_8b : arcOk 51 skip51 8 true ⟨229035, 68759, 5, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc51_9a : arcOk 51 skip51 9 false ⟨229035, 68759, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc51_9b : arcOk 51 skip51 9 true ⟨229035, 68759, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc51_10a : arcOk 51 skip51 10 false ⟨229035, 68759, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc51_10b : arcOk 51 skip51 10 true ⟨229035, 68759, 5, 1, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc51_11a : arcOk 51 skip51 11 false ⟨229035, 68759, 5, 1, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc51_11b : arcOk 51 skip51 11 true ⟨3504284, 229035, 1, 4, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc51_12a : arcOk 51 skip51 12 false ⟨1901039, 229035, 1, 4, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc51_12b : arcOk 51 skip51 12 true ⟨3504284, 229035, 1, 4, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc51_13a : arcOk 51 skip51 13 false ⟨2817179, 229035, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc51_13b : arcOk 51 skip51 13 true ⟨3504284, 229035, 1, 3, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail51a : tailOk 51 skip51 false 229035 68759 = true := by decide +kernel
theorem tail51b : tailOk 51 skip51 true 229035 68759 = true := by decide +kernel
theorem swept51 : Swept 51 skip51 := ⟨⟨_, (.cons arc51_0a arc51_0b (.cons arc51_1a arc51_1b (.cons arc51_2a arc51_2b (.cons arc51_3a arc51_3b (.cons
  arc51_4a arc51_4b (.cons arc51_5a arc51_5b (.cons arc51_6a arc51_6b (.cons arc51_7a arc51_7b (.cons arc51_8a arc51_8b (.cons arc51_9a arc51_9b
  (.cons arc51_10a arc51_10b (.cons arc51_11a arc51_11b (.cons arc51_12a arc51_12b (.cons arc51_13a arc51_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail51a⟩, ⟨_, _, tail51b⟩⟩

theorem sweeps13 : ∀ t, 48 ≤ t → t < 52 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 48 ∨ t = 49 ∨ t = 50 ∨ t = 51 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept48
  · exact swept49
  · exact swept50
  · exact swept51

end AsIf.Tanf
