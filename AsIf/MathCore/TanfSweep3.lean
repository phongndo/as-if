import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 8 ≤ t < 12: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc8_0a : arcOk 8 skip8 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_0b : arcOk 8 skip8 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_1a : arcOk 8 skip8 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_1b : arcOk 8 skip8 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_2a : arcOk 8 skip8 2 false ⟨1, 0, 14, 0, 3, 3, 11, 66⟩ = true := by decide +kernel
theorem arc8_2b : arcOk 8 skip8 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_3a : arcOk 8 skip8 3 false ⟨1, 0, 14, 0, 3, 3, 11, 66⟩ = true := by decide +kernel
theorem arc8_3b : arcOk 8 skip8 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_4a : arcOk 8 skip8 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_4b : arcOk 8 skip8 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_5a : arcOk 8 skip8 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_5b : arcOk 8 skip8 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_6a : arcOk 8 skip8 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_6b : arcOk 8 skip8 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_7a : arcOk 8 skip8 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_7b : arcOk 8 skip8 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_8a : arcOk 8 skip8 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_8b : arcOk 8 skip8 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_9a : arcOk 8 skip8 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_9b : arcOk 8 skip8 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_10a : arcOk 8 skip8 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_10b : arcOk 8 skip8 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_11a : arcOk 8 skip8 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_11b : arcOk 8 skip8 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_12a : arcOk 8 skip8 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_12b : arcOk 8 skip8 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_13a : arcOk 8 skip8 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc8_13b : arcOk 8 skip8 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail8a : tailOk 8 skip8 false 1 0 = true := by decide +kernel
theorem tail8b : tailOk 8 skip8 true 1 0 = true := by decide +kernel
theorem swept8 : Swept 8 skip8 := ⟨⟨_, (.cons arc8_0a arc8_0b (.cons arc8_1a arc8_1b (.cons arc8_2a arc8_2b (.cons arc8_3a arc8_3b (.cons arc8_4a
  arc8_4b (.cons arc8_5a arc8_5b (.cons arc8_6a arc8_6b (.cons arc8_7a arc8_7b (.cons arc8_8a arc8_8b (.cons arc8_9a arc8_9b (.cons arc8_10a arc8_10b
  (.cons arc8_11a arc8_11b (.cons arc8_12a arc8_12b (.cons arc8_13a arc8_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail8a⟩, ⟨_, _, tail8b⟩⟩

theorem arc9_0a : arcOk 9 skip9 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_0b : arcOk 9 skip9 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_1a : arcOk 9 skip9 1 false ⟨1, 0, 14, 0, 4, 3, 10, 66⟩ = true := by decide +kernel
theorem arc9_1b : arcOk 9 skip9 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_2a : arcOk 9 skip9 2 false ⟨1, 0, 14, 0, 4, 3, 10, 66⟩ = true := by decide +kernel
theorem arc9_2b : arcOk 9 skip9 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_3a : arcOk 9 skip9 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_3b : arcOk 9 skip9 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_4a : arcOk 9 skip9 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_4b : arcOk 9 skip9 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_5a : arcOk 9 skip9 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_5b : arcOk 9 skip9 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_6a : arcOk 9 skip9 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_6b : arcOk 9 skip9 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_7a : arcOk 9 skip9 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_7b : arcOk 9 skip9 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_8a : arcOk 9 skip9 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_8b : arcOk 9 skip9 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_9a : arcOk 9 skip9 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_9b : arcOk 9 skip9 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_10a : arcOk 9 skip9 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_10b : arcOk 9 skip9 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_11a : arcOk 9 skip9 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_11b : arcOk 9 skip9 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_12a : arcOk 9 skip9 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_12b : arcOk 9 skip9 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_13a : arcOk 9 skip9 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc9_13b : arcOk 9 skip9 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail9a : tailOk 9 skip9 false 1 0 = true := by decide +kernel
theorem tail9b : tailOk 9 skip9 true 1 0 = true := by decide +kernel
theorem swept9 : Swept 9 skip9 := ⟨⟨_, (.cons arc9_0a arc9_0b (.cons arc9_1a arc9_1b (.cons arc9_2a arc9_2b (.cons arc9_3a arc9_3b (.cons arc9_4a
  arc9_4b (.cons arc9_5a arc9_5b (.cons arc9_6a arc9_6b (.cons arc9_7a arc9_7b (.cons arc9_8a arc9_8b (.cons arc9_9a arc9_9b (.cons arc9_10a arc9_10b
  (.cons arc9_11a arc9_11b (.cons arc9_12a arc9_12b (.cons arc9_13a arc9_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail9a⟩, ⟨_, _, tail9b⟩⟩

theorem arc10_0a : arcOk 10 skip10 0 false ⟨1, 0, 14, 0, 4, 4, 9, 67⟩ = true := by decide +kernel
theorem arc10_0b : arcOk 10 skip10 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_1a : arcOk 10 skip10 1 false ⟨1, 0, 14, 0, 4, 3, 9, 68⟩ = true := by decide +kernel
theorem arc10_1b : arcOk 10 skip10 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_2a : arcOk 10 skip10 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_2b : arcOk 10 skip10 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_3a : arcOk 10 skip10 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_3b : arcOk 10 skip10 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_4a : arcOk 10 skip10 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_4b : arcOk 10 skip10 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_5a : arcOk 10 skip10 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_5b : arcOk 10 skip10 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_6a : arcOk 10 skip10 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_6b : arcOk 10 skip10 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_7a : arcOk 10 skip10 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_7b : arcOk 10 skip10 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_8a : arcOk 10 skip10 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_8b : arcOk 10 skip10 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_9a : arcOk 10 skip10 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_9b : arcOk 10 skip10 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_10a : arcOk 10 skip10 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_10b : arcOk 10 skip10 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_11a : arcOk 10 skip10 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_11b : arcOk 10 skip10 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_12a : arcOk 10 skip10 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_12b : arcOk 10 skip10 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_13a : arcOk 10 skip10 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc10_13b : arcOk 10 skip10 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail10a : tailOk 10 skip10 false 1 0 = true := by decide +kernel
theorem tail10b : tailOk 10 skip10 true 1 0 = true := by decide +kernel
theorem swept10 : Swept 10 skip10 := ⟨⟨_, (.cons arc10_0a arc10_0b (.cons arc10_1a arc10_1b (.cons arc10_2a arc10_2b (.cons arc10_3a arc10_3b (.cons
  arc10_4a arc10_4b (.cons arc10_5a arc10_5b (.cons arc10_6a arc10_6b (.cons arc10_7a arc10_7b (.cons arc10_8a arc10_8b (.cons arc10_9a arc10_9b
  (.cons arc10_10a arc10_10b (.cons arc10_11a arc10_11b (.cons arc10_12a arc10_12b (.cons arc10_13a arc10_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail10a⟩, ⟨_, _, tail10b⟩⟩

theorem arc11_0a : arcOk 11 skip11 0 false ⟨1, 0, 14, 0, 5, 4, 8, 66⟩ = true := by decide +kernel
theorem arc11_0b : arcOk 11 skip11 0 true ⟨1, 0, 14, 0, 5, 4, 8, 70⟩ = true := by decide +kernel
theorem arc11_1a : arcOk 11 skip11 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_1b : arcOk 11 skip11 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_2a : arcOk 11 skip11 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_2b : arcOk 11 skip11 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_3a : arcOk 11 skip11 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_3b : arcOk 11 skip11 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_4a : arcOk 11 skip11 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_4b : arcOk 11 skip11 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_5a : arcOk 11 skip11 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_5b : arcOk 11 skip11 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_6a : arcOk 11 skip11 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_6b : arcOk 11 skip11 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_7a : arcOk 11 skip11 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_7b : arcOk 11 skip11 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_8a : arcOk 11 skip11 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_8b : arcOk 11 skip11 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_9a : arcOk 11 skip11 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_9b : arcOk 11 skip11 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_10a : arcOk 11 skip11 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_10b : arcOk 11 skip11 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_11a : arcOk 11 skip11 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_11b : arcOk 11 skip11 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_12a : arcOk 11 skip11 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_12b : arcOk 11 skip11 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_13a : arcOk 11 skip11 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc11_13b : arcOk 11 skip11 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail11a : tailOk 11 skip11 false 1 0 = true := by decide +kernel
theorem tail11b : tailOk 11 skip11 true 1 0 = true := by decide +kernel
theorem swept11 : Swept 11 skip11 := ⟨⟨_, (.cons arc11_0a arc11_0b (.cons arc11_1a arc11_1b (.cons arc11_2a arc11_2b (.cons arc11_3a arc11_3b (.cons
  arc11_4a arc11_4b (.cons arc11_5a arc11_5b (.cons arc11_6a arc11_6b (.cons arc11_7a arc11_7b (.cons arc11_8a arc11_8b (.cons arc11_9a arc11_9b
  (.cons arc11_10a arc11_10b (.cons arc11_11a arc11_11b (.cons arc11_12a arc11_12b (.cons arc11_13a arc11_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail11a⟩, ⟨_, _, tail11b⟩⟩

theorem sweeps3 : ∀ t, 8 ≤ t → t < 12 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept8
  · exact swept9
  · exact swept10
  · exact swept11

end AsIf.Tanf
