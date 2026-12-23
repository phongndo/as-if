import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 56 ≤ t < 60: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc56_0a : arcOk 56 skip56 0 false ⟨33638, 27207, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc56_0b : arcOk 56 skip56 0 true ⟨33638, 27207, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc56_1a : arcOk 56 skip56 1 false ⟨33638, 27207, 7, 6, 6, 4, 6, 71⟩ = true := by decide +kernel
theorem arc56_1b : arcOk 56 skip56 1 true ⟨33638, 27207, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc56_2a : arcOk 56 skip56 2 false ⟨33638, 27207, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc56_2b : arcOk 56 skip56 2 true ⟨33638, 27207, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc56_3a : arcOk 56 skip56 3 false ⟨33638, 27207, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc56_3b : arcOk 56 skip56 3 true ⟨33638, 94483, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc56_4a : arcOk 56 skip56 4 false ⟨33638, 94483, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc56_4b : arcOk 56 skip56 4 true ⟨161759, 33638, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc56_5a : arcOk 56 skip56 5 false ⟨128121, 33638, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc56_5b : arcOk 56 skip56 5 true ⟨161759, 33638, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc56_6a : arcOk 56 skip56 6 false ⟨161759, 33638, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc56_6b : arcOk 56 skip56 6 true ⟨161759, 33638, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc56_7a : arcOk 56 skip56 7 false ⟨161759, 33638, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc56_7b : arcOk 56 skip56 7 true ⟨161759, 195397, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc56_8a : arcOk 56 skip56 8 false ⟨161759, 195397, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc56_8b : arcOk 56 skip56 8 true ⟨357156, 161759, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc56_9a : arcOk 56 skip56 9 false ⟨357156, 161759, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc56_9b : arcOk 56 skip56 9 true ⟨357156, 161759, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc56_10a : arcOk 56 skip56 10 false ⟨357156, 161759, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc56_10b : arcOk 56 skip56 10 true ⟨518915, 357156, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc56_11a : arcOk 56 skip56 11 false ⟨876071, 357156, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc56_11b : arcOk 56 skip56 11 true ⟨876071, 357156, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc56_12a : arcOk 56 skip56 12 false ⟨876071, 357156, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc56_12b : arcOk 56 skip56 12 true ⟨1233227, 876071, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc56_13a : arcOk 56 skip56 13 false ⟨1233227, 876071, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc56_13b : arcOk 56 skip56 13 true ⟨1233227, 876071, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail56a : tailOk 56 skip56 false 357156 161759 = true := by decide +kernel
theorem tail56b : tailOk 56 skip56 true 357156 161759 = true := by decide +kernel
theorem swept56 : Swept 56 skip56 := ⟨⟨_, (.cons arc56_0a arc56_0b (.cons arc56_1a arc56_1b (.cons arc56_2a arc56_2b (.cons arc56_3a arc56_3b (.cons
  arc56_4a arc56_4b (.cons arc56_5a arc56_5b (.cons arc56_6a arc56_6b (.cons arc56_7a arc56_7b (.cons arc56_8a arc56_8b (.cons arc56_9a arc56_9b
  (.cons arc56_10a arc56_10b (.cons arc56_11a arc56_11b (.cons arc56_12a arc56_12b (.cons arc56_13a arc56_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail56a⟩, ⟨_, _, tail56b⟩⟩

theorem arc57_0a : arcOk 57 skip57 0 false ⟨16819, 10388, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc57_0b : arcOk 57 skip57 0 true ⟨16819, 10388, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc57_1a : arcOk 57 skip57 1 false ⟨16819, 10388, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc57_1b : arcOk 57 skip57 1 true ⟨16819, 10388, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc57_2a : arcOk 57 skip57 2 false ⟨16819, 10388, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc57_2b : arcOk 57 skip57 2 true ⟨144940, 16819, 5, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc57_3a : arcOk 57 skip57 3 false ⟨10388, 16819, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc57_3b : arcOk 57 skip57 3 true ⟨144940, 16819, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc57_4a : arcOk 57 skip57 4 false ⟨144940, 16819, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc57_4b : arcOk 57 skip57 4 true ⟨161759, 16819, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc57_5a : arcOk 57 skip57 5 false ⟨144940, 16819, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc57_5b : arcOk 57 skip57 5 true ⟨161759, 16819, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc57_6a : arcOk 57 skip57 6 false ⟨161759, 16819, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc57_6b : arcOk 57 skip57 6 true ⟨178578, 161759, 5, 4, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc57_7a : arcOk 57 skip57 7 false ⟨178578, 161759, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc57_7b : arcOk 57 skip57 7 true ⟨178578, 161759, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc57_8a : arcOk 57 skip57 8 false ⟨178578, 161759, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc57_8b : arcOk 57 skip57 8 true ⟨178578, 161759, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc57_9a : arcOk 57 skip57 9 false ⟨178578, 161759, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc57_9b : arcOk 57 skip57 9 true ⟨518915, 178578, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc57_10a : arcOk 57 skip57 10 false ⟨697493, 178578, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc57_10b : arcOk 57 skip57 10 true ⟨876071, 178578, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc57_11a : arcOk 57 skip57 11 false ⟨876071, 178578, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc57_11b : arcOk 57 skip57 11 true ⟨1054649, 178578, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc57_12a : arcOk 57 skip57 12 false ⟨1054649, 178578, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc57_12b : arcOk 57 skip57 12 true ⟨1233227, 1054649, 2, 1, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc57_13a : arcOk 57 skip57 13 false ⟨1054649, 178578, 1, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc57_13b : arcOk 57 skip57 13 true ⟨1233227, 1054649, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail57a : tailOk 57 skip57 false 178578 161759 = true := by decide +kernel
theorem tail57b : tailOk 57 skip57 true 178578 161759 = true := by decide +kernel
theorem swept57 : Swept 57 skip57 := ⟨⟨_, (.cons arc57_0a arc57_0b (.cons arc57_1a arc57_1b (.cons arc57_2a arc57_2b (.cons arc57_3a arc57_3b (.cons
  arc57_4a arc57_4b (.cons arc57_5a arc57_5b (.cons arc57_6a arc57_6b (.cons arc57_7a arc57_7b (.cons arc57_8a arc57_8b (.cons arc57_9a arc57_9b
  (.cons arc57_10a arc57_10b (.cons arc57_11a arc57_11b (.cons arc57_12a arc57_12b (.cons arc57_13a arc57_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail57a⟩, ⟨_, _, tail57b⟩⟩

theorem arc58_0a : arcOk 58 skip58 0 false ⟨16819, 5194, 7, 7, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc58_0b : arcOk 58 skip58 0 true ⟨16819, 5194, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc58_1a : arcOk 58 skip58 1 false ⟨16819, 5194, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc58_1b : arcOk 58 skip58 1 true ⟨72470, 16819, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc58_2a : arcOk 58 skip58 2 false ⟨16819, 5194, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc58_2b : arcOk 58 skip58 2 true ⟨72470, 16819, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc58_3a : arcOk 58 skip58 3 false ⟨22013, 16819, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc58_3b : arcOk 58 skip58 3 true ⟨72470, 16819, 6, 7, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc58_4a : arcOk 58 skip58 4 false ⟨72470, 16819, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc58_4b : arcOk 58 skip58 4 true ⟨89289, 72470, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc58_5a : arcOk 58 skip58 5 false ⟨72470, 16819, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc58_5b : arcOk 58 skip58 5 true ⟨89289, 72470, 6, 4, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc58_6a : arcOk 58 skip58 6 false ⟨89289, 72470, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc58_6b : arcOk 58 skip58 6 true ⟨89289, 72470, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc58_7a : arcOk 58 skip58 7 false ⟨89289, 72470, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc58_7b : arcOk 58 skip58 7 true ⟨89289, 72470, 6, 3, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc58_8a : arcOk 58 skip58 8 false ⟨89289, 72470, 6, 3, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc58_8b : arcOk 58 skip58 8 true ⟨608204, 89289, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc58_9a : arcOk 58 skip58 9 false ⟨608204, 89289, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc58_9b : arcOk 58 skip58 9 true ⟨965360, 89289, 2, 5, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc58_10a : arcOk 58 skip58 10 false ⟨965360, 89289, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc58_10b : arcOk 58 skip58 10 true ⟨1054649, 89289, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc58_11a : arcOk 58 skip58 11 false ⟨1143938, 89289, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc58_11b : arcOk 58 skip58 11 true ⟨1143938, 89289, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc58_12a : arcOk 58 skip58 12 false ⟨1143938, 89289, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc58_12b : arcOk 58 skip58 12 true ⟨1143938, 89289, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc58_13a : arcOk 58 skip58 13 false ⟨1143938, 89289, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc58_13b : arcOk 58 skip58 13 true ⟨1143938, 1233227, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail58a : tailOk 58 skip58 false 89289 72470 = true := by decide +kernel
theorem tail58b : tailOk 58 skip58 true 89289 72470 = true := by decide +kernel
theorem swept58 : Swept 58 skip58 := ⟨⟨_, (.cons arc58_0a arc58_0b (.cons arc58_1a arc58_1b (.cons arc58_2a arc58_2b (.cons arc58_3a arc58_3b (.cons
  arc58_4a arc58_4b (.cons arc58_5a arc58_5b (.cons arc58_6a arc58_6b (.cons arc58_7a arc58_7b (.cons arc58_8a arc58_8b (.cons arc58_9a arc58_9b
  (.cons arc58_10a arc58_10b (.cons arc58_11a arc58_11b (.cons arc58_12a arc58_12b (.cons arc58_13a arc58_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail58a⟩, ⟨_, _, tail58b⟩⟩

theorem arc59_0a : arcOk 59 skip59 0 false ⟨16819, 2597, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc59_0b : arcOk 59 skip59 0 true ⟨36235, 16819, 7, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc59_1a : arcOk 59 skip59 1 false ⟨36235, 16819, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc59_1b : arcOk 59 skip59 1 true ⟨36235, 16819, 6, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc59_2a : arcOk 59 skip59 2 false ⟨16819, 36235, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc59_2b : arcOk 59 skip59 2 true ⟨36235, 16819, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc59_3a : arcOk 59 skip59 3 false ⟨16819, 36235, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc59_3b : arcOk 59 skip59 3 true ⟨89289, 36235, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc59_4a : arcOk 59 skip59 4 false ⟨89289, 36235, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc59_4b : arcOk 59 skip59 4 true ⟨89289, 36235, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc59_5a : arcOk 59 skip59 5 false ⟨89289, 36235, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc59_5b : arcOk 59 skip59 5 true ⟨89289, 36235, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc59_6a : arcOk 59 skip59 6 false ⟨89289, 36235, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc59_6b : arcOk 59 skip59 6 true ⟨89289, 36235, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc59_7a : arcOk 59 skip59 7 false ⟨89289, 36235, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc59_7b : arcOk 59 skip59 7 true ⟨304102, 89289, 4, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc59_8a : arcOk 59 skip59 8 false ⟨304102, 89289, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc59_8b : arcOk 59 skip59 8 true ⟨482680, 89289, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc59_9a : arcOk 59 skip59 9 false ⟨482680, 89289, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc59_9b : arcOk 59 skip59 9 true ⟨571969, 89289, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc59_10a : arcOk 59 skip59 10 false ⟨571969, 89289, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc59_10b : arcOk 59 skip59 10 true ⟨571969, 89289, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc59_11a : arcOk 59 skip59 11 false ⟨571969, 89289, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc59_11b : arcOk 59 skip59 11 true ⟨571969, 89289, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc59_12a : arcOk 59 skip59 12 false ⟨571969, 89289, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc59_12b : arcOk 59 skip59 12 true ⟨571969, 661258, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc59_13a : arcOk 59 skip59 13 false ⟨571969, 1233227, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc59_13b : arcOk 59 skip59 13 true ⟨571969, 89289, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail59a : tailOk 59 skip59 false 89289 36235 = true := by decide +kernel
theorem tail59b : tailOk 59 skip59 true 89289 36235 = true := by decide +kernel
theorem swept59 : Swept 59 skip59 := ⟨⟨_, (.cons arc59_0a arc59_0b (.cons arc59_1a arc59_1b (.cons arc59_2a arc59_2b (.cons arc59_3a arc59_3b (.cons
  arc59_4a arc59_4b (.cons arc59_5a arc59_5b (.cons arc59_6a arc59_6b (.cons arc59_7a arc59_7b (.cons arc59_8a arc59_8b (.cons arc59_9a arc59_9b
  (.cons arc59_10a arc59_10b (.cons arc59_11a arc59_11b (.cons arc59_12a arc59_12b (.cons arc59_13a arc59_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail59a⟩, ⟨_, _, tail59b⟩⟩

theorem sweeps15 : ∀ t, 56 ≤ t → t < 60 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 56 ∨ t = 57 ∨ t = 58 ∨ t = 59 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept56
  · exact swept57
  · exact swept58
  · exact swept59

end AsIf.Tanf
