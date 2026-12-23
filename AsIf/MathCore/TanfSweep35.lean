import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 136 ≤ t < 140: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc136_0a : arcOk 136 skip136 0 false ⟨35829, 799, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc136_0b : arcOk 136 skip136 0 true ⟨35829, 799, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc136_1a : arcOk 136 skip136 1 false ⟨35829, 799, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc136_1b : arcOk 136 skip136 1 true ⟨35829, 799, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc136_2a : arcOk 136 skip136 2 false ⟨35829, 799, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc136_2b : arcOk 136 skip136 2 true ⟨72457, 36628, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc136_3a : arcOk 136 skip136 3 false ⟨35829, 799, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc136_3b : arcOk 136 skip136 3 true ⟨72457, 36628, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc136_4a : arcOk 136 skip136 4 false ⟨72457, 36628, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc136_4b : arcOk 136 skip136 4 true ⟨72457, 36628, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc136_5a : arcOk 136 skip136 5 false ⟨72457, 36628, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc136_5b : arcOk 136 skip136 5 true ⟨72457, 36628, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc136_6a : arcOk 136 skip136 6 false ⟨72457, 36628, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc136_6b : arcOk 136 skip136 6 true ⟨72457, 109085, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc136_7a : arcOk 136 skip136 7 false ⟨72457, 109085, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc136_7b : arcOk 136 skip136 7 true ⟨471370, 72457, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc136_8a : arcOk 136 skip136 8 false ⟨471370, 72457, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc136_8b : arcOk 136 skip136 8 true ⟨543827, 72457, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc136_9a : arcOk 136 skip136 9 false ⟨543827, 72457, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc136_9b : arcOk 136 skip136 9 true ⟨616284, 72457, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc136_10a : arcOk 136 skip136 10 false ⟨616284, 72457, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc136_10b : arcOk 136 skip136 10 true ⟨616284, 72457, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc136_11a : arcOk 136 skip136 11 false ⟨616284, 72457, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc136_11b : arcOk 136 skip136 11 true ⟨616284, 72457, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc136_12a : arcOk 136 skip136 12 false ⟨616284, 72457, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc136_12b : arcOk 136 skip136 12 true ⟨616284, 72457, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc136_13a : arcOk 136 skip136 13 false ⟨616284, 72457, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc136_13b : arcOk 136 skip136 13 true ⟨616284, 72457, 3, 0, 6, 6, 18, 74⟩ = true := by decide +kernel
theorem tail136a : tailOk 136 skip136 false 72457 36628 = true := by decide +kernel
theorem tail136b : tailOk 136 skip136 true 72457 36628 = true := by decide +kernel
theorem swept136 : Swept 136 skip136 := ⟨⟨_, (.cons arc136_0a arc136_0b (.cons arc136_1a arc136_1b (.cons arc136_2a arc136_2b (.cons arc136_3a
  arc136_3b (.cons arc136_4a arc136_4b (.cons arc136_5a arc136_5b (.cons arc136_6a arc136_6b (.cons arc136_7a arc136_7b (.cons arc136_8a arc136_8b
  (.cons arc136_9a arc136_9b (.cons arc136_10a arc136_10b (.cons arc136_11a arc136_11b (.cons arc136_12a arc136_12b (.cons arc136_13a arc136_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail136a⟩, ⟨_, _, tail136b⟩⟩

theorem arc137_0a : arcOk 137 skip137 0 false ⟨18314, 17515, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc137_0b : arcOk 137 skip137 0 true ⟨18314, 17515, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc137_1a : arcOk 137 skip137 1 false ⟨18314, 17515, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc137_1b : arcOk 137 skip137 1 true ⟨72457, 18314, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc137_2a : arcOk 137 skip137 2 false ⟨18314, 17515, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc137_2b : arcOk 137 skip137 2 true ⟨72457, 18314, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc137_3a : arcOk 137 skip137 3 false ⟨72457, 18314, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc137_3b : arcOk 137 skip137 3 true ⟨72457, 18314, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc137_4a : arcOk 137 skip137 4 false ⟨72457, 18314, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc137_4b : arcOk 137 skip137 4 true ⟨72457, 18314, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc137_5a : arcOk 137 skip137 5 false ⟨72457, 18314, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc137_5b : arcOk 137 skip137 5 true ⟨72457, 90771, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc137_6a : arcOk 137 skip137 6 false ⟨72457, 90771, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc137_6b : arcOk 137 skip137 6 true ⟨235685, 72457, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc137_7a : arcOk 137 skip137 7 false ⟨235685, 72457, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc137_7b : arcOk 137 skip137 7 true ⟨308142, 72457, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc137_8a : arcOk 137 skip137 8 false ⟨308142, 72457, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc137_8b : arcOk 137 skip137 8 true ⟨308142, 72457, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc137_9a : arcOk 137 skip137 9 false ⟨308142, 72457, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc137_9b : arcOk 137 skip137 9 true ⟨308142, 72457, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc137_10a : arcOk 137 skip137 10 false ⟨308142, 72457, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc137_10b : arcOk 137 skip137 10 true ⟨308142, 72457, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc137_11a : arcOk 137 skip137 11 false ⟨308142, 72457, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc137_11b : arcOk 137 skip137 11 true ⟨308142, 72457, 4, 1, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc137_12a : arcOk 137 skip137 12 false ⟨308142, 72457, 4, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc137_12b : arcOk 137 skip137 12 true ⟨308142, 72457, 4, 0, 6, 6, 17, 74⟩ = true := by decide +kernel
theorem arc137_13a : arcOk 137 skip137 13 false ⟨308142, 72457, 4, 0, 1, 1, 17, 76⟩ = true := by decide +kernel
theorem arc137_13b : arcOk 137 skip137 13 true ⟨308142, 72457, 4, 0, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail137a : tailOk 137 skip137 false 308142 72457 = true := by decide +kernel
theorem tail137b : tailOk 137 skip137 true 308142 72457 = true := by decide +kernel
theorem swept137 : Swept 137 skip137 := ⟨⟨_, (.cons arc137_0a arc137_0b (.cons arc137_1a arc137_1b (.cons arc137_2a arc137_2b (.cons arc137_3a
  arc137_3b (.cons arc137_4a arc137_4b (.cons arc137_5a arc137_5b (.cons arc137_6a arc137_6b (.cons arc137_7a arc137_7b (.cons arc137_8a arc137_8b
  (.cons arc137_9a arc137_9b (.cons arc137_10a arc137_10b (.cons arc137_11a arc137_11b (.cons arc137_12a arc137_12b (.cons arc137_13a arc137_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail137a⟩, ⟨_, _, tail137b⟩⟩

theorem arc138_0a : arcOk 138 skip138 0 false ⟨72457, 9157, 6, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc138_0b : arcOk 138 skip138 0 true ⟨72457, 9157, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc138_1a : arcOk 138 skip138 1 false ⟨44986, 9157, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc138_1b : arcOk 138 skip138 1 true ⟨72457, 9157, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc138_2a : arcOk 138 skip138 2 false ⟨72457, 9157, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc138_2b : arcOk 138 skip138 2 true ⟨72457, 9157, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc138_3a : arcOk 138 skip138 3 false ⟨72457, 9157, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc138_3b : arcOk 138 skip138 3 true ⟨72457, 9157, 6, 7, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc138_4a : arcOk 138 skip138 4 false ⟨72457, 9157, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc138_4b : arcOk 138 skip138 4 true ⟨72457, 9157, 5, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc138_5a : arcOk 138 skip138 5 false ⟨72457, 9157, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc138_5b : arcOk 138 skip138 5 true ⟨154071, 72457, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc138_6a : arcOk 138 skip138 6 false ⟨81614, 72457, 5, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc138_6b : arcOk 138 skip138 6 true ⟨154071, 72457, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc138_7a : arcOk 138 skip138 7 false ⟨154071, 72457, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc138_7b : arcOk 138 skip138 7 true ⟨154071, 72457, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc138_8a : arcOk 138 skip138 8 false ⟨154071, 72457, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc138_8b : arcOk 138 skip138 8 true ⟨154071, 72457, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc138_9a : arcOk 138 skip138 9 false ⟨154071, 72457, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc138_9b : arcOk 138 skip138 9 true ⟨154071, 72457, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc138_10a : arcOk 138 skip138 10 false ⟨154071, 72457, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc138_10b : arcOk 138 skip138 10 true ⟨154071, 72457, 5, 1, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc138_11a : arcOk 138 skip138 11 false ⟨154071, 72457, 5, 1, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc138_11b : arcOk 138 skip138 11 true ⟨154071, 72457, 5, 0, 6, 6, 16, 74⟩ = true := by decide +kernel
theorem arc138_12a : arcOk 138 skip138 12 false ⟨154071, 72457, 5, 0, 2, 2, 16, 76⟩ = true := by decide +kernel
theorem arc138_12b : arcOk 138 skip138 12 true ⟨154071, 72457, 5, 0, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc138_13a : arcOk 138 skip138 13 false ⟨154071, 72457, 5, 0, 3, 2, 16, 68⟩ = true := by decide +kernel
theorem arc138_13b : arcOk 138 skip138 13 true ⟨154071, 72457, 4, 0, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail138a : tailOk 138 skip138 false 154071 72457 = true := by decide +kernel
theorem tail138b : tailOk 138 skip138 true 154071 72457 = true := by decide +kernel
theorem swept138 : Swept 138 skip138 := ⟨⟨_, (.cons arc138_0a arc138_0b (.cons arc138_1a arc138_1b (.cons arc138_2a arc138_2b (.cons arc138_3a
  arc138_3b (.cons arc138_4a arc138_4b (.cons arc138_5a arc138_5b (.cons arc138_6a arc138_6b (.cons arc138_7a arc138_7b (.cons arc138_8a arc138_8b
  (.cons arc138_9a arc138_9b (.cons arc138_10a arc138_10b (.cons arc138_11a arc138_11b (.cons arc138_12a arc138_12b (.cons arc138_13a arc138_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail138a⟩, ⟨_, _, tail138b⟩⟩

theorem arc139_0a : arcOk 139 skip139 0 false ⟨31650, 9157, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc139_0b : arcOk 139 skip139 0 true ⟨31650, 9157, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc139_1a : arcOk 139 skip139 1 false ⟨31650, 9157, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc139_1b : arcOk 139 skip139 1 true ⟨40807, 31650, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc139_2a : arcOk 139 skip139 2 false ⟨31650, 9157, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc139_2b : arcOk 139 skip139 2 true ⟨40807, 31650, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc139_3a : arcOk 139 skip139 3 false ⟨9157, 31650, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc139_3b : arcOk 139 skip139 3 true ⟨113264, 40807, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc139_4a : arcOk 139 skip139 4 false ⟨113264, 40807, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc139_4b : arcOk 139 skip139 4 true ⟨113264, 40807, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc139_5a : arcOk 139 skip139 5 false ⟨113264, 40807, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc139_5b : arcOk 139 skip139 5 true ⟨113264, 40807, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc139_6a : arcOk 139 skip139 6 false ⟨113264, 40807, 5, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc139_6b : arcOk 139 skip139 6 true ⟨154071, 113264, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc139_7a : arcOk 139 skip139 7 false ⟨154071, 113264, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc139_7b : arcOk 139 skip139 7 true ⟨154071, 113264, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc139_8a : arcOk 139 skip139 8 false ⟨154071, 113264, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc139_8b : arcOk 139 skip139 8 true ⟨154071, 113264, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc139_9a : arcOk 139 skip139 9 false ⟨154071, 113264, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc139_9b : arcOk 139 skip139 9 true ⟨154071, 113264, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc139_10a : arcOk 139 skip139 10 false ⟨154071, 113264, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc139_10b : arcOk 139 skip139 10 true ⟨154071, 113264, 5, 1, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc139_11a : arcOk 139 skip139 11 false ⟨154071, 113264, 5, 1, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc139_11b : arcOk 139 skip139 11 true ⟨154071, 113264, 5, 0, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc139_12a : arcOk 139 skip139 12 false ⟨154071, 113264, 5, 0, 3, 2, 15, 67⟩ = true := by decide +kernel
theorem arc139_12b : arcOk 139 skip139 12 true ⟨154071, 113264, 5, 0, 10, 10, 15, 74⟩ = true := by decide +kernel
theorem arc139_13a : arcOk 139 skip139 13 false ⟨154071, 113264, 5, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc139_13b : arcOk 139 skip139 13 true ⟨154071, 113264, 4, 0, 10, 10, 16, 74⟩ = true := by decide +kernel
theorem tail139a : tailOk 139 skip139 false 154071 113264 = true := by decide +kernel
theorem tail139b : tailOk 139 skip139 true 154071 113264 = true := by decide +kernel
theorem swept139 : Swept 139 skip139 := ⟨⟨_, (.cons arc139_0a arc139_0b (.cons arc139_1a arc139_1b (.cons arc139_2a arc139_2b (.cons arc139_3a
  arc139_3b (.cons arc139_4a arc139_4b (.cons arc139_5a arc139_5b (.cons arc139_6a arc139_6b (.cons arc139_7a arc139_7b (.cons arc139_8a arc139_8b
  (.cons arc139_9a arc139_9b (.cons arc139_10a arc139_10b (.cons arc139_11a arc139_11b (.cons arc139_12a arc139_12b (.cons arc139_13a arc139_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail139a⟩, ⟨_, _, tail139b⟩⟩

theorem sweeps35 : ∀ t, 136 ≤ t → t < 140 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 136 ∨ t = 137 ∨ t = 138 ∨ t = 139 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept136
  · exact swept137
  · exact swept138
  · exact swept139

end AsIf.Tanf
