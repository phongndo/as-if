import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 0 ≤ t < 4: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc0_0a : arcOk 0 skip0 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_0b : arcOk 0 skip0 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_1a : arcOk 0 skip0 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_1b : arcOk 0 skip0 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_2a : arcOk 0 skip0 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_2b : arcOk 0 skip0 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_3a : arcOk 0 skip0 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_3b : arcOk 0 skip0 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_4a : arcOk 0 skip0 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_4b : arcOk 0 skip0 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_5a : arcOk 0 skip0 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_5b : arcOk 0 skip0 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_6a : arcOk 0 skip0 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_6b : arcOk 0 skip0 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_7a : arcOk 0 skip0 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_7b : arcOk 0 skip0 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_8a : arcOk 0 skip0 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_8b : arcOk 0 skip0 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_9a : arcOk 0 skip0 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_9b : arcOk 0 skip0 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_10a : arcOk 0 skip0 10 false ⟨1, 0, 14, 0, 2, 2, 19, 66⟩ = true := by decide +kernel
theorem arc0_10b : arcOk 0 skip0 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_11a : arcOk 0 skip0 11 false ⟨1, 0, 14, 0, 2, 2, 19, 67⟩ = true := by decide +kernel
theorem arc0_11b : arcOk 0 skip0 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_12a : arcOk 0 skip0 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_12b : arcOk 0 skip0 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_13a : arcOk 0 skip0 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc0_13b : arcOk 0 skip0 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail0a : tailOk 0 skip0 false 1 0 = true := by decide +kernel
theorem tail0b : tailOk 0 skip0 true 1 0 = true := by decide +kernel
theorem swept0 : Swept 0 skip0 := ⟨⟨_, (.cons arc0_0a arc0_0b (.cons arc0_1a arc0_1b (.cons arc0_2a arc0_2b (.cons arc0_3a arc0_3b (.cons arc0_4a
  arc0_4b (.cons arc0_5a arc0_5b (.cons arc0_6a arc0_6b (.cons arc0_7a arc0_7b (.cons arc0_8a arc0_8b (.cons arc0_9a arc0_9b (.cons arc0_10a arc0_10b
  (.cons arc0_11a arc0_11b (.cons arc0_12a arc0_12b (.cons arc0_13a arc0_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail0a⟩, ⟨_, _, tail0b⟩⟩

theorem arc1_0a : arcOk 1 skip1 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_0b : arcOk 1 skip1 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_1a : arcOk 1 skip1 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_1b : arcOk 1 skip1 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_2a : arcOk 1 skip1 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_2b : arcOk 1 skip1 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_3a : arcOk 1 skip1 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_3b : arcOk 1 skip1 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_4a : arcOk 1 skip1 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_4b : arcOk 1 skip1 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_5a : arcOk 1 skip1 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_5b : arcOk 1 skip1 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_6a : arcOk 1 skip1 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_6b : arcOk 1 skip1 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_7a : arcOk 1 skip1 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_7b : arcOk 1 skip1 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_8a : arcOk 1 skip1 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_8b : arcOk 1 skip1 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_9a : arcOk 1 skip1 9 false ⟨1, 0, 14, 0, 2, 2, 18, 67⟩ = true := by decide +kernel
theorem arc1_9b : arcOk 1 skip1 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_10a : arcOk 1 skip1 10 false ⟨1, 0, 14, 0, 3, 2, 18, 66⟩ = true := by decide +kernel
theorem arc1_10b : arcOk 1 skip1 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_11a : arcOk 1 skip1 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_11b : arcOk 1 skip1 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_12a : arcOk 1 skip1 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_12b : arcOk 1 skip1 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_13a : arcOk 1 skip1 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc1_13b : arcOk 1 skip1 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail1a : tailOk 1 skip1 false 1 0 = true := by decide +kernel
theorem tail1b : tailOk 1 skip1 true 1 0 = true := by decide +kernel
theorem swept1 : Swept 1 skip1 := ⟨⟨_, (.cons arc1_0a arc1_0b (.cons arc1_1a arc1_1b (.cons arc1_2a arc1_2b (.cons arc1_3a arc1_3b (.cons arc1_4a
  arc1_4b (.cons arc1_5a arc1_5b (.cons arc1_6a arc1_6b (.cons arc1_7a arc1_7b (.cons arc1_8a arc1_8b (.cons arc1_9a arc1_9b (.cons arc1_10a arc1_10b
  (.cons arc1_11a arc1_11b (.cons arc1_12a arc1_12b (.cons arc1_13a arc1_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail1a⟩, ⟨_, _, tail1b⟩⟩

theorem arc2_0a : arcOk 2 skip2 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_0b : arcOk 2 skip2 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_1a : arcOk 2 skip2 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_1b : arcOk 2 skip2 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_2a : arcOk 2 skip2 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_2b : arcOk 2 skip2 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_3a : arcOk 2 skip2 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_3b : arcOk 2 skip2 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_4a : arcOk 2 skip2 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_4b : arcOk 2 skip2 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_5a : arcOk 2 skip2 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_5b : arcOk 2 skip2 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_6a : arcOk 2 skip2 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_6b : arcOk 2 skip2 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_7a : arcOk 2 skip2 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_7b : arcOk 2 skip2 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_8a : arcOk 2 skip2 8 false ⟨1, 0, 14, 0, 3, 2, 17, 66⟩ = true := by decide +kernel
theorem arc2_8b : arcOk 2 skip2 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_9a : arcOk 2 skip2 9 false ⟨1, 0, 14, 0, 3, 2, 17, 66⟩ = true := by decide +kernel
theorem arc2_9b : arcOk 2 skip2 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_10a : arcOk 2 skip2 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_10b : arcOk 2 skip2 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_11a : arcOk 2 skip2 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_11b : arcOk 2 skip2 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_12a : arcOk 2 skip2 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_12b : arcOk 2 skip2 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_13a : arcOk 2 skip2 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc2_13b : arcOk 2 skip2 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail2a : tailOk 2 skip2 false 1 0 = true := by decide +kernel
theorem tail2b : tailOk 2 skip2 true 1 0 = true := by decide +kernel
theorem swept2 : Swept 2 skip2 := ⟨⟨_, (.cons arc2_0a arc2_0b (.cons arc2_1a arc2_1b (.cons arc2_2a arc2_2b (.cons arc2_3a arc2_3b (.cons arc2_4a
  arc2_4b (.cons arc2_5a arc2_5b (.cons arc2_6a arc2_6b (.cons arc2_7a arc2_7b (.cons arc2_8a arc2_8b (.cons arc2_9a arc2_9b (.cons arc2_10a arc2_10b
  (.cons arc2_11a arc2_11b (.cons arc2_12a arc2_12b (.cons arc2_13a arc2_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail2a⟩, ⟨_, _, tail2b⟩⟩

theorem arc3_0a : arcOk 3 skip3 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_0b : arcOk 3 skip3 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_1a : arcOk 3 skip3 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_1b : arcOk 3 skip3 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_2a : arcOk 3 skip3 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_2b : arcOk 3 skip3 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_3a : arcOk 3 skip3 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_3b : arcOk 3 skip3 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_4a : arcOk 3 skip3 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_4b : arcOk 3 skip3 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_5a : arcOk 3 skip3 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_5b : arcOk 3 skip3 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_6a : arcOk 3 skip3 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_6b : arcOk 3 skip3 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_7a : arcOk 3 skip3 7 false ⟨1, 0, 14, 0, 3, 2, 16, 66⟩ = true := by decide +kernel
theorem arc3_7b : arcOk 3 skip3 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_8a : arcOk 3 skip3 8 false ⟨1, 0, 14, 0, 3, 2, 16, 66⟩ = true := by decide +kernel
theorem arc3_8b : arcOk 3 skip3 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_9a : arcOk 3 skip3 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_9b : arcOk 3 skip3 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_10a : arcOk 3 skip3 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_10b : arcOk 3 skip3 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_11a : arcOk 3 skip3 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_11b : arcOk 3 skip3 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_12a : arcOk 3 skip3 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_12b : arcOk 3 skip3 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_13a : arcOk 3 skip3 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc3_13b : arcOk 3 skip3 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail3a : tailOk 3 skip3 false 1 0 = true := by decide +kernel
theorem tail3b : tailOk 3 skip3 true 1 0 = true := by decide +kernel
theorem swept3 : Swept 3 skip3 := ⟨⟨_, (.cons arc3_0a arc3_0b (.cons arc3_1a arc3_1b (.cons arc3_2a arc3_2b (.cons arc3_3a arc3_3b (.cons arc3_4a
  arc3_4b (.cons arc3_5a arc3_5b (.cons arc3_6a arc3_6b (.cons arc3_7a arc3_7b (.cons arc3_8a arc3_8b (.cons arc3_9a arc3_9b (.cons arc3_10a arc3_10b
  (.cons arc3_11a arc3_11b (.cons arc3_12a arc3_12b (.cons arc3_13a arc3_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail3a⟩, ⟨_, _, tail3b⟩⟩

theorem sweeps1 : ∀ t, 0 ≤ t → t < 4 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept0
  · exact swept1
  · exact swept2
  · exact swept3

end AsIf.Tanf
