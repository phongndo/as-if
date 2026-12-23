import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 44 ≤ t < 48: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc44_0a : arcOk 44 skip44 0 false ⟨11603, 4065, 8, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc44_0b : arcOk 44 skip44 0 true ⟨11603, 4065, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc44_1a : arcOk 44 skip44 1 false ⟨11603, 4065, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc44_1b : arcOk 44 skip44 1 true ⟨11603, 4065, 8, 5, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc44_2a : arcOk 44 skip44 2 false ⟨11603, 4065, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc44_2b : arcOk 44 skip44 2 true ⟨120095, 11603, 5, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc44_3a : arcOk 44 skip44 3 false ⟨120095, 11603, 5, 7, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc44_3b : arcOk 44 skip44 3 true ⟨120095, 11603, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc44_4a : arcOk 44 skip44 4 false ⟨120095, 11603, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc44_4b : arcOk 44 skip44 4 true ⟨120095, 11603, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc44_5a : arcOk 44 skip44 5 false ⟨120095, 11603, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc44_5b : arcOk 44 skip44 5 true ⟨120095, 11603, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc44_6a : arcOk 44 skip44 6 false ⟨120095, 11603, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc44_6b : arcOk 44 skip44 6 true ⟨251793, 120095, 5, 5, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc44_7a : arcOk 44 skip44 7 false ⟨251793, 120095, 5, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc44_7b : arcOk 44 skip44 7 true ⟨251793, 120095, 5, 4, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc44_8a : arcOk 44 skip44 8 false ⟨251793, 120095, 5, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc44_8b : arcOk 44 skip44 8 true ⟨251793, 120095, 5, 3, 8, 8, 12, 72⟩ = true := by decide +kernel
theorem arc44_9a : arcOk 44 skip44 9 false ⟨251793, 120095, 5, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc44_9b : arcOk 44 skip44 9 true ⟨251793, 120095, 5, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc44_10a : arcOk 44 skip44 10 false ⟨251793, 120095, 5, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc44_10b : arcOk 44 skip44 10 true ⟨251793, 120095, 5, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc44_11a : arcOk 44 skip44 11 false ⟨251793, 875474, 5, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc44_11b : arcOk 44 skip44 11 true ⟨251793, 120095, 5, 0, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc44_12a : arcOk 44 skip44 12 false ⟨875474, 251793, 1, 4, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc44_12b : arcOk 44 skip44 12 true ⟨251793, 120095, 5, 0, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc44_13a : arcOk 44 skip44 13 false ⟨251793, 120095, 5, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc44_13b : arcOk 44 skip44 13 true ⟨251793, 120095, 4, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail44a : tailOk 44 skip44 false 251793 120095 = true := by decide +kernel
theorem tail44b : tailOk 44 skip44 true 251793 120095 = true := by decide +kernel
theorem swept44 : Swept 44 skip44 := ⟨⟨_, (.cons arc44_0a arc44_0b (.cons arc44_1a arc44_1b (.cons arc44_2a arc44_2b (.cons arc44_3a arc44_3b (.cons
  arc44_4a arc44_4b (.cons arc44_5a arc44_5b (.cons arc44_6a arc44_6b (.cons arc44_7a arc44_7b (.cons arc44_8a arc44_8b (.cons arc44_9a arc44_9b
  (.cons arc44_10a arc44_10b (.cons arc44_11a arc44_11b (.cons arc44_12a arc44_12b (.cons arc44_13a arc44_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail44a⟩, ⟨_, _, tail44b⟩⟩

theorem arc45_0a : arcOk 45 skip45 0 false ⟨11603, 7834, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc45_0b : arcOk 45 skip45 0 true ⟨31040, 11603, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc45_1a : arcOk 45 skip45 1 false ⟨31040, 11603, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc45_1b : arcOk 45 skip45 1 true ⟨31040, 11603, 6, 7, 9, 9, 5, 69⟩ = true := by decide +kernel
theorem arc45_2a : arcOk 45 skip45 2 false ⟨31040, 11603, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc45_2b : arcOk 45 skip45 2 true ⟨54246, 11603, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc45_3a : arcOk 45 skip45 3 false ⟨42643, 11603, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc45_3b : arcOk 45 skip45 3 true ⟨65849, 54246, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc45_4a : arcOk 45 skip45 4 false ⟨65849, 54246, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc45_4b : arcOk 45 skip45 4 true ⟨65849, 54246, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc45_5a : arcOk 45 skip45 5 false ⟨65849, 54246, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc45_5b : arcOk 45 skip45 5 true ⟨65849, 120095, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc45_6a : arcOk 45 skip45 6 false ⟨65849, 120095, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc45_6b : arcOk 45 skip45 6 true ⟨185944, 65849, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc45_7a : arcOk 45 skip45 7 false ⟨185944, 65849, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc45_7b : arcOk 45 skip45 7 true ⟨251793, 185944, 5, 4, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc45_8a : arcOk 45 skip45 8 false ⟨251793, 185944, 5, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc45_8b : arcOk 45 skip45 8 true ⟨251793, 185944, 5, 3, 8, 8, 12, 72⟩ = true := by decide +kernel
theorem arc45_9a : arcOk 45 skip45 9 false ⟨251793, 185944, 5, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc45_9b : arcOk 45 skip45 9 true ⟨251793, 185944, 5, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc45_10a : arcOk 45 skip45 10 false ⟨251793, 437737, 5, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc45_10b : arcOk 45 skip45 10 true ⟨251793, 185944, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc45_11a : arcOk 45 skip45 11 false ⟨437737, 251793, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc45_11b : arcOk 45 skip45 11 true ⟨251793, 185944, 5, 0, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc45_12a : arcOk 45 skip45 12 false ⟨1696702, 251793, 1, 4, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc45_12b : arcOk 45 skip45 12 true ⟨251793, 185944, 4, 0, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc45_13a : arcOk 45 skip45 13 false ⟨251793, 185944, 4, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc45_13b : arcOk 45 skip45 13 true ⟨251793, 185944, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail45a : tailOk 45 skip45 false 251793 185944 = true := by decide +kernel
theorem tail45b : tailOk 45 skip45 true 251793 185944 = true := by decide +kernel
theorem swept45 : Swept 45 skip45 := ⟨⟨_, (.cons arc45_0a arc45_0b (.cons arc45_1a arc45_1b (.cons arc45_2a arc45_2b (.cons arc45_3a arc45_3b (.cons
  arc45_4a arc45_4b (.cons arc45_5a arc45_5b (.cons arc45_6a arc45_6b (.cons arc45_7a arc45_7b (.cons arc45_8a arc45_8b (.cons arc45_9a arc45_9b
  (.cons arc45_10a arc45_10b (.cons arc45_11a arc45_11b (.cons arc45_12a arc45_12b (.cons arc45_13a arc45_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail45a⟩, ⟨_, _, tail45b⟩⟩

theorem arc46_0a : arcOk 46 skip46 0 false ⟨11603, 27123, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc46_0b : arcOk 46 skip46 0 true ⟨11603, 27123, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc46_1a : arcOk 46 skip46 1 false ⟨11603, 27123, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc46_1b : arcOk 46 skip46 1 true ⟨27123, 11603, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc46_2a : arcOk 46 skip46 2 false ⟨11603, 27123, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc46_2b : arcOk 46 skip46 2 true ⟨65849, 27123, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc46_3a : arcOk 46 skip46 3 false ⟨27123, 11603, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc46_3b : arcOk 46 skip46 3 true ⟨38726, 27123, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc46_4a : arcOk 46 skip46 4 false ⟨27123, 65849, 6, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc46_4b : arcOk 46 skip46 4 true ⟨92972, 65849, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc46_5a : arcOk 46 skip46 5 false ⟨27123, 65849, 6, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc46_5b : arcOk 46 skip46 5 true ⟨92972, 65849, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc46_6a : arcOk 46 skip46 6 false ⟨92972, 65849, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc46_6b : arcOk 46 skip46 6 true ⟨251793, 92972, 5, 5, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc46_7a : arcOk 46 skip46 7 false ⟨251793, 92972, 5, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc46_7b : arcOk 46 skip46 7 true ⟨251793, 92972, 5, 4, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc46_8a : arcOk 46 skip46 8 false ⟨251793, 92972, 5, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc46_8b : arcOk 46 skip46 8 true ⟨251793, 92972, 5, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc46_9a : arcOk 46 skip46 9 false ⟨251793, 92972, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc46_9b : arcOk 46 skip46 9 true ⟨251793, 92972, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc46_10a : arcOk 46 skip46 10 false ⟨251793, 92972, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc46_10b : arcOk 46 skip46 10 true ⟨251793, 596558, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc46_11a : arcOk 46 skip46 11 false ⟨848351, 251793, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc46_11b : arcOk 46 skip46 11 true ⟨1603730, 251793, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc46_12a : arcOk 46 skip46 12 false ⟨1603730, 251793, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc46_12b : arcOk 46 skip46 12 true ⟨2107316, 251793, 1, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc46_13a : arcOk 46 skip46 13 false ⟨2359109, 251793, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc46_13b : arcOk 46 skip46 13 true ⟨2359109, 251793, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail46a : tailOk 46 skip46 false 251793 92972 = true := by decide +kernel
theorem tail46b : tailOk 46 skip46 true 251793 92972 = true := by decide +kernel
theorem swept46 : Swept 46 skip46 := ⟨⟨_, (.cons arc46_0a arc46_0b (.cons arc46_1a arc46_1b (.cons arc46_2a arc46_2b (.cons arc46_3a arc46_3b (.cons
  arc46_4a arc46_4b (.cons arc46_5a arc46_5b (.cons arc46_6a arc46_6b (.cons arc46_7a arc46_7b (.cons arc46_8a arc46_8b (.cons arc46_9a arc46_9b
  (.cons arc46_10a arc46_10b (.cons arc46_11a arc46_11b (.cons arc46_12a arc46_12b (.cons arc46_13a arc46_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail46a⟩, ⟨_, _, tail46b⟩⟩

theorem arc47_0a : arcOk 47 skip47 0 false ⟨19363, 7760, 7, 7, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc47_0b : arcOk 47 skip47 0 true ⟨46486, 19363, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc47_1a : arcOk 47 skip47 1 false ⟨19363, 27123, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc47_1b : arcOk 47 skip47 1 true ⟨46486, 19363, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc47_2a : arcOk 47 skip47 2 false ⟨19363, 27123, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc47_2b : arcOk 47 skip47 2 true ⟨46486, 19363, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc47_3a : arcOk 47 skip47 3 false ⟨46486, 19363, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc47_3b : arcOk 47 skip47 3 true ⟨46486, 19363, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc47_4a : arcOk 47 skip47 4 false ⟨46486, 19363, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc47_4b : arcOk 47 skip47 4 true ⟨251793, 46486, 5, 6, 7, 7, 9, 69⟩ = true := by decide +kernel
theorem arc47_5a : arcOk 47 skip47 5 false ⟨46486, 19363, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc47_5b : arcOk 47 skip47 5 true ⟨251793, 46486, 5, 6, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc47_6a : arcOk 47 skip47 6 false ⟨158821, 46486, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc47_6b : arcOk 47 skip47 6 true ⟨251793, 46486, 5, 5, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc47_7a : arcOk 47 skip47 7 false ⟨251793, 46486, 5, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc47_7b : arcOk 47 skip47 7 true ⟨251793, 46486, 5, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc47_8a : arcOk 47 skip47 8 false ⟨251793, 46486, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc47_8b : arcOk 47 skip47 8 true ⟨251793, 46486, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc47_9a : arcOk 47 skip47 9 false ⟨251793, 46486, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc47_9b : arcOk 47 skip47 9 true ⟨251793, 298279, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc47_10a : arcOk 47 skip47 10 false ⟨550072, 251793, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc47_10b : arcOk 47 skip47 10 true ⟨801865, 251793, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc47_11a : arcOk 47 skip47 11 false ⟨801865, 251793, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc47_11b : arcOk 47 skip47 11 true ⟨1053658, 251793, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc47_12a : arcOk 47 skip47 12 false ⟨1053658, 251793, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc47_12b : arcOk 47 skip47 12 true ⟨1305451, 1053658, 2, 1, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc47_13a : arcOk 47 skip47 13 false ⟨1053658, 251793, 1, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc47_13b : arcOk 47 skip47 13 true ⟨1305451, 1053658, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail47a : tailOk 47 skip47 false 251793 46486 = true := by decide +kernel
theorem tail47b : tailOk 47 skip47 true 251793 46486 = true := by decide +kernel
theorem swept47 : Swept 47 skip47 := ⟨⟨_, (.cons arc47_0a arc47_0b (.cons arc47_1a arc47_1b (.cons arc47_2a arc47_2b (.cons arc47_3a arc47_3b (.cons
  arc47_4a arc47_4b (.cons arc47_5a arc47_5b (.cons arc47_6a arc47_6b (.cons arc47_7a arc47_7b (.cons arc47_8a arc47_8b (.cons arc47_9a arc47_9b
  (.cons arc47_10a arc47_10b (.cons arc47_11a arc47_11b (.cons arc47_12a arc47_12b (.cons arc47_13a arc47_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail47a⟩, ⟨_, _, tail47b⟩⟩

theorem sweeps12 : ∀ t, 44 ≤ t → t < 48 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 44 ∨ t = 45 ∨ t = 46 ∨ t = 47 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept44
  · exact swept45
  · exact swept46
  · exact swept47

end AsIf.Tanf
