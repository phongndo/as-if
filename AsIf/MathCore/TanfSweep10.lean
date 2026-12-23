import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 36 ≤ t < 40: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc36_0a : arcOk 36 skip36 0 false ⟨51819, 355, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc36_0b : arcOk 36 skip36 0 true ⟨51819, 355, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc36_1a : arcOk 36 skip36 1 false ⟨51819, 355, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc36_1b : arcOk 36 skip36 1 true ⟨51819, 355, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc36_2a : arcOk 36 skip36 2 false ⟨51819, 355, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc36_2b : arcOk 36 skip36 2 true ⟨51819, 355, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc36_3a : arcOk 36 skip36 3 false ⟨51819, 355, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc36_3b : arcOk 36 skip36 3 true ⟨51819, 52174, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc36_4a : arcOk 36 skip36 4 false ⟨51819, 52174, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc36_4b : arcOk 36 skip36 4 true ⟨260515, 52174, 5, 6, 7, 7, 9, 69⟩ = true := by decide +kernel
theorem arc36_5a : arcOk 36 skip36 5 false ⟨52174, 51819, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc36_5b : arcOk 36 skip36 5 true ⟨260515, 52174, 5, 6, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc36_6a : arcOk 36 skip36 6 false ⟨156167, 52174, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc36_6b : arcOk 36 skip36 6 true ⟨260515, 52174, 5, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc36_7a : arcOk 36 skip36 7 false ⟨260515, 52174, 5, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc36_7b : arcOk 36 skip36 7 true ⟨260515, 52174, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc36_8a : arcOk 36 skip36 8 false ⟨260515, 52174, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc36_8b : arcOk 36 skip36 8 true ⟨312689, 260515, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc36_9a : arcOk 36 skip36 9 false ⟨312689, 260515, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc36_9b : arcOk 36 skip36 9 true ⟨573204, 260515, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc36_10a : arcOk 36 skip36 10 false ⟨573204, 260515, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc36_10b : arcOk 36 skip36 10 true ⟨573204, 260515, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc36_11a : arcOk 36 skip36 11 false ⟨573204, 260515, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc36_11b : arcOk 36 skip36 11 true ⟨573204, 260515, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc36_12a : arcOk 36 skip36 12 false ⟨573204, 260515, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc36_12b : arcOk 36 skip36 12 true ⟨573204, 260515, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc36_13a : arcOk 36 skip36 13 false ⟨573204, 833719, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc36_13b : arcOk 36 skip36 13 true ⟨573204, 260515, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail36a : tailOk 36 skip36 false 260515 52174 = true := by decide +kernel
theorem tail36b : tailOk 36 skip36 true 260515 52174 = true := by decide +kernel
theorem swept36 : Swept 36 skip36 := ⟨⟨_, (.cons arc36_0a arc36_0b (.cons arc36_1a arc36_1b (.cons arc36_2a arc36_2b (.cons arc36_3a arc36_3b (.cons
  arc36_4a arc36_4b (.cons arc36_5a arc36_5b (.cons arc36_6a arc36_6b (.cons arc36_7a arc36_7b (.cons arc36_8a arc36_8b (.cons arc36_9a arc36_9b
  (.cons arc36_10a arc36_10b (.cons arc36_11a arc36_11b (.cons arc36_12a arc36_12b (.cons arc36_13a arc36_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail36a⟩, ⟨_, _, tail36b⟩⟩

theorem arc37_0a : arcOk 37 skip37 0 false ⟨25732, 355, 7, 7, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc37_0b : arcOk 37 skip37 0 true ⟨25732, 355, 7, 7, 10, 9, 4, 69⟩ = true := by decide +kernel
theorem arc37_1a : arcOk 37 skip37 1 false ⟨25732, 26087, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc37_1b : arcOk 37 skip37 1 true ⟨26087, 25732, 8, 5, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc37_2a : arcOk 37 skip37 2 false ⟨26087, 25732, 8, 5, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc37_2b : arcOk 37 skip37 2 true ⟨26087, 25732, 8, 5, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc37_3a : arcOk 37 skip37 3 false ⟨26087, 25732, 8, 5, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc37_3b : arcOk 37 skip37 3 true ⟨260515, 26087, 5, 7, 7, 7, 8, 69⟩ = true := by decide +kernel
theorem arc37_4a : arcOk 37 skip37 4 false ⟨103993, 26087, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc37_4b : arcOk 37 skip37 4 true ⟨260515, 26087, 5, 7, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc37_5a : arcOk 37 skip37 5 false ⟨130080, 26087, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc37_5b : arcOk 37 skip37 5 true ⟨260515, 26087, 5, 7, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc37_6a : arcOk 37 skip37 6 false ⟨260515, 26087, 5, 7, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc37_6b : arcOk 37 skip37 6 true ⟨260515, 26087, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc37_7a : arcOk 37 skip37 7 false ⟨260515, 26087, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc37_7b : arcOk 37 skip37 7 true ⟨260515, 26087, 3, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc37_8a : arcOk 37 skip37 8 false ⟨260515, 26087, 3, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc37_8b : arcOk 37 skip37 8 true ⟨286602, 260515, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc37_9a : arcOk 37 skip37 9 false ⟨286602, 260515, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc37_9b : arcOk 37 skip37 9 true ⟨286602, 260515, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc37_10a : arcOk 37 skip37 10 false ⟨286602, 260515, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc37_10b : arcOk 37 skip37 10 true ⟨286602, 260515, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc37_11a : arcOk 37 skip37 11 false ⟨286602, 260515, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc37_11b : arcOk 37 skip37 11 true ⟨286602, 260515, 4, 1, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc37_12a : arcOk 37 skip37 12 false ⟨286602, 833719, 4, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc37_12b : arcOk 37 skip37 12 true ⟨286602, 260515, 4, 0, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc37_13a : arcOk 37 skip37 13 false ⟨286602, 260515, 4, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc37_13b : arcOk 37 skip37 13 true ⟨286602, 260515, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail37a : tailOk 37 skip37 false 286602 260515 = true := by decide +kernel
theorem tail37b : tailOk 37 skip37 true 286602 260515 = true := by decide +kernel
theorem swept37 : Swept 37 skip37 := ⟨⟨_, (.cons arc37_0a arc37_0b (.cons arc37_1a arc37_1b (.cons arc37_2a arc37_2b (.cons arc37_3a arc37_3b (.cons
  arc37_4a arc37_4b (.cons arc37_5a arc37_5b (.cons arc37_6a arc37_6b (.cons arc37_7a arc37_7b (.cons arc37_8a arc37_8b (.cons arc37_9a arc37_9b
  (.cons arc37_10a arc37_10b (.cons arc37_11a arc37_11b (.cons arc37_12a arc37_12b (.cons arc37_13a arc37_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail37a⟩, ⟨_, _, tail37b⟩⟩

theorem arc38_0a : arcOk 38 skip38 0 false ⟨26087, 12866, 8, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc38_0b : arcOk 38 skip38 0 true ⟨26087, 12866, 8, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc38_1a : arcOk 38 skip38 1 false ⟨12866, 26087, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc38_1b : arcOk 38 skip38 1 true ⟨26087, 12866, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc38_2a : arcOk 38 skip38 2 false ⟨12866, 26087, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc38_2b : arcOk 38 skip38 2 true ⟨26087, 12866, 7, 5, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc38_3a : arcOk 38 skip38 3 false ⟨26087, 12866, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc38_3b : arcOk 38 skip38 3 true ⟨117214, 26087, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc38_4a : arcOk 38 skip38 4 false ⟨117214, 26087, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc38_4b : arcOk 38 skip38 4 true ⟨117214, 26087, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc38_5a : arcOk 38 skip38 5 false ⟨117214, 26087, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc38_5b : arcOk 38 skip38 5 true ⟨143301, 117214, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc38_6a : arcOk 38 skip38 6 false ⟨117214, 26087, 5, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc38_6b : arcOk 38 skip38 6 true ⟨143301, 117214, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc38_7a : arcOk 38 skip38 7 false ⟨143301, 117214, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc38_7b : arcOk 38 skip38 7 true ⟨143301, 117214, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc38_8a : arcOk 38 skip38 8 false ⟨143301, 117214, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc38_8b : arcOk 38 skip38 8 true ⟨143301, 117214, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc38_9a : arcOk 38 skip38 9 false ⟨143301, 117214, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc38_9b : arcOk 38 skip38 9 true ⟨143301, 117214, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc38_10a : arcOk 38 skip38 10 false ⟨143301, 117214, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc38_10b : arcOk 38 skip38 10 true ⟨143301, 260515, 5, 1, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc38_11a : arcOk 38 skip38 11 false ⟨143301, 977020, 5, 1, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc38_11b : arcOk 38 skip38 11 true ⟨143301, 117214, 5, 0, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc38_12a : arcOk 38 skip38 12 false ⟨143301, 117214, 5, 0, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc38_12b : arcOk 38 skip38 12 true ⟨143301, 117214, 4, 0, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc38_13a : arcOk 38 skip38 13 false ⟨143301, 117214, 4, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc38_13b : arcOk 38 skip38 13 true ⟨143301, 117214, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail38a : tailOk 38 skip38 false 143301 117214 = true := by decide +kernel
theorem tail38b : tailOk 38 skip38 true 143301 117214 = true := by decide +kernel
theorem swept38 : Swept 38 skip38 := ⟨⟨_, (.cons arc38_0a arc38_0b (.cons arc38_1a arc38_1b (.cons arc38_2a arc38_2b (.cons arc38_3a arc38_3b (.cons
  arc38_4a arc38_4b (.cons arc38_5a arc38_5b (.cons arc38_6a arc38_6b (.cons arc38_7a arc38_7b (.cons arc38_8a arc38_8b (.cons arc38_9a arc38_9b
  (.cons arc38_10a arc38_10b (.cons arc38_11a arc38_11b (.cons arc38_12a arc38_12b (.cons arc38_13a arc38_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail38a⟩, ⟨_, _, tail38b⟩⟩

theorem arc39_0a : arcOk 39 skip39 0 false ⟨26087, 6433, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc39_0b : arcOk 39 skip39 0 true ⟨26087, 6433, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc39_1a : arcOk 39 skip39 1 false ⟨26087, 6433, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc39_1b : arcOk 39 skip39 1 true ⟨26087, 6433, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc39_2a : arcOk 39 skip39 2 false ⟨26087, 6433, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc39_2b : arcOk 39 skip39 2 true ⟨26087, 58607, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc39_3a : arcOk 39 skip39 3 false ⟨26087, 6433, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc39_3b : arcOk 39 skip39 3 true ⟨84694, 58607, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc39_4a : arcOk 39 skip39 4 false ⟨84694, 58607, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc39_4b : arcOk 39 skip39 4 true ⟨143301, 58607, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc39_5a : arcOk 39 skip39 5 false ⟨84694, 58607, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc39_5b : arcOk 39 skip39 5 true ⟨143301, 58607, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc39_6a : arcOk 39 skip39 6 false ⟨143301, 58607, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc39_6b : arcOk 39 skip39 6 true ⟨143301, 58607, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc39_7a : arcOk 39 skip39 7 false ⟨143301, 58607, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc39_7b : arcOk 39 skip39 7 true ⟨143301, 58607, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc39_8a : arcOk 39 skip39 8 false ⟨143301, 58607, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc39_8b : arcOk 39 skip39 8 true ⟨143301, 58607, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc39_9a : arcOk 39 skip39 9 false ⟨143301, 58607, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc39_9b : arcOk 39 skip39 9 true ⟨143301, 201908, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc39_10a : arcOk 39 skip39 10 false ⟨143301, 488510, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc39_10b : arcOk 39 skip39 10 true ⟨1778219, 143301, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc39_11a : arcOk 39 skip39 11 false ⟨1778219, 143301, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc39_11b : arcOk 39 skip39 11 true ⟨2351423, 143301, 1, 4, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc39_12a : arcOk 39 skip39 12 false ⟨2351423, 143301, 1, 4, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc39_12b : arcOk 39 skip39 12 true ⟨2351423, 143301, 1, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc39_13a : arcOk 39 skip39 13 false ⟨2638025, 143301, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc39_13b : arcOk 39 skip39 13 true ⟨2638025, 143301, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail39a : tailOk 39 skip39 false 143301 58607 = true := by decide +kernel
theorem tail39b : tailOk 39 skip39 true 143301 58607 = true := by decide +kernel
theorem swept39 : Swept 39 skip39 := ⟨⟨_, (.cons arc39_0a arc39_0b (.cons arc39_1a arc39_1b (.cons arc39_2a arc39_2b (.cons arc39_3a arc39_3b (.cons
  arc39_4a arc39_4b (.cons arc39_5a arc39_5b (.cons arc39_6a arc39_6b (.cons arc39_7a arc39_7b (.cons arc39_8a arc39_8b (.cons arc39_9a arc39_9b
  (.cons arc39_10a arc39_10b (.cons arc39_11a arc39_11b (.cons arc39_12a arc39_12b (.cons arc39_13a arc39_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail39a⟩, ⟨_, _, tail39b⟩⟩

theorem sweeps10 : ∀ t, 36 ≤ t → t < 40 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 39 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept36
  · exact swept37
  · exact swept38
  · exact swept39

end AsIf.Tanf
