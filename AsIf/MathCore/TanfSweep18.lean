import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 68 ≤ t < 72: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc68_0a : arcOk 68 skip68 0 false ⟨34315, 5204, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc68_0b : arcOk 68 skip68 0 true ⟨34315, 5204, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc68_1a : arcOk 68 skip68 1 false ⟨34315, 5204, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc68_1b : arcOk 68 skip68 1 true ⟨34315, 5204, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc68_2a : arcOk 68 skip68 2 false ⟨34315, 5204, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc68_2b : arcOk 68 skip68 2 true ⟨73834, 34315, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc68_3a : arcOk 68 skip68 3 false ⟨34315, 5204, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc68_3b : arcOk 68 skip68 3 true ⟨73834, 34315, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc68_4a : arcOk 68 skip68 4 false ⟨73834, 34315, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc68_4b : arcOk 68 skip68 4 true ⟨73834, 34315, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc68_5a : arcOk 68 skip68 5 false ⟨73834, 34315, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc68_5b : arcOk 68 skip68 5 true ⟨73834, 34315, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc68_6a : arcOk 68 skip68 6 false ⟨73834, 34315, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc68_6b : arcOk 68 skip68 6 true ⟨73834, 34315, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc68_7a : arcOk 68 skip68 7 false ⟨73834, 34315, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc68_7b : arcOk 68 skip68 7 true ⟨73834, 34315, 6, 3, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc68_8a : arcOk 68 skip68 8 false ⟨73834, 34315, 6, 3, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc68_8b : arcOk 68 skip68 8 true ⟨73834, 34315, 6, 2, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc68_9a : arcOk 68 skip68 9 false ⟨73834, 34315, 6, 2, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc68_9b : arcOk 68 skip68 9 true ⟨73834, 34315, 6, 0, 5, 5, 15, 74⟩ = true := by decide +kernel
theorem arc68_10a : arcOk 68 skip68 10 false ⟨73834, 34315, 6, 1, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc68_10b : arcOk 68 skip68 10 true ⟨73834, 34315, 6, 0, 6, 6, 15, 74⟩ = true := by decide +kernel
theorem arc68_11a : arcOk 68 skip68 11 false ⟨73834, 34315, 6, 0, 3, 2, 15, 67⟩ = true := by decide +kernel
theorem arc68_11b : arcOk 68 skip68 11 true ⟨73834, 34315, 6, 0, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc68_12a : arcOk 68 skip68 12 false ⟨73834, 34315, 6, 0, 3, 2, 15, 67⟩ = true := by decide +kernel
theorem arc68_12b : arcOk 68 skip68 12 true ⟨73834, 34315, 5, 0, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc68_13a : arcOk 68 skip68 13 false ⟨73834, 34315, 6, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc68_13b : arcOk 68 skip68 13 true ⟨73834, 34315, 5, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail68a : tailOk 68 skip68 false 73834 34315 = true := by decide +kernel
theorem tail68b : tailOk 68 skip68 true 73834 34315 = true := by decide +kernel
theorem swept68 : Swept 68 skip68 := ⟨⟨_, (.cons arc68_0a arc68_0b (.cons arc68_1a arc68_1b (.cons arc68_2a arc68_2b (.cons arc68_3a arc68_3b (.cons
  arc68_4a arc68_4b (.cons arc68_5a arc68_5b (.cons arc68_6a arc68_6b (.cons arc68_7a arc68_7b (.cons arc68_8a arc68_8b (.cons arc68_9a arc68_9b
  (.cons arc68_10a arc68_10b (.cons arc68_11a arc68_11b (.cons arc68_12a arc68_12b (.cons arc68_13a arc68_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail68a⟩, ⟨_, _, tail68b⟩⟩

theorem arc69_0a : arcOk 69 skip69 0 false ⟨34315, 2602, 6, 8, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc69_0b : arcOk 69 skip69 0 true ⟨34315, 2602, 6, 8, 10, 9, 4, 69⟩ = true := by decide +kernel
theorem arc69_1a : arcOk 69 skip69 1 false ⟨36917, 34315, 7, 6, 6, 4, 6, 71⟩ = true := by decide +kernel
theorem arc69_1b : arcOk 69 skip69 1 true ⟨36917, 34315, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc69_2a : arcOk 69 skip69 2 false ⟨36917, 34315, 7, 5, 5, 4, 7, 67⟩ = true := by decide +kernel
theorem arc69_2b : arcOk 69 skip69 2 true ⟨36917, 34315, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc69_3a : arcOk 69 skip69 3 false ⟨36917, 34315, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc69_3b : arcOk 69 skip69 3 true ⟨36917, 34315, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc69_4a : arcOk 69 skip69 4 false ⟨36917, 34315, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc69_4b : arcOk 69 skip69 4 true ⟨36917, 34315, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc69_5a : arcOk 69 skip69 5 false ⟨36917, 34315, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc69_5b : arcOk 69 skip69 5 true ⟨36917, 34315, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc69_6a : arcOk 69 skip69 6 false ⟨36917, 34315, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc69_6b : arcOk 69 skip69 6 true ⟨36917, 34315, 7, 3, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc69_7a : arcOk 69 skip69 7 false ⟨36917, 34315, 7, 3, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc69_7b : arcOk 69 skip69 7 true ⟨36917, 34315, 7, 2, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc69_8a : arcOk 69 skip69 8 false ⟨36917, 34315, 7, 2, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc69_8b : arcOk 69 skip69 8 true ⟨36917, 34315, 7, 0, 5, 5, 14, 74⟩ = true := by decide +kernel
theorem arc69_9a : arcOk 69 skip69 9 false ⟨36917, 34315, 7, 1, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc69_9b : arcOk 69 skip69 9 true ⟨36917, 34315, 7, 0, 6, 6, 14, 74⟩ = true := by decide +kernel
theorem arc69_10a : arcOk 69 skip69 10 false ⟨36917, 34315, 7, 0, 3, 2, 14, 66⟩ = true := by decide +kernel
theorem arc69_10b : arcOk 69 skip69 10 true ⟨36917, 34315, 7, 0, 8, 8, 14, 72⟩ = true := by decide +kernel
theorem arc69_11a : arcOk 69 skip69 11 false ⟨36917, 34315, 7, 0, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc69_11b : arcOk 69 skip69 11 true ⟨36917, 34315, 6, 0, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc69_12a : arcOk 69 skip69 12 false ⟨36917, 34315, 7, 0, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc69_12b : arcOk 69 skip69 12 true ⟨36917, 34315, 6, 0, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc69_13a : arcOk 69 skip69 13 false ⟨36917, 34315, 6, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc69_13b : arcOk 69 skip69 13 true ⟨36917, 34315, 5, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail69a : tailOk 69 skip69 false 36917 34315 = true := by decide +kernel
theorem tail69b : tailOk 69 skip69 true 36917 34315 = true := by decide +kernel
theorem swept69 : Swept 69 skip69 := ⟨⟨_, (.cons arc69_0a arc69_0b (.cons arc69_1a arc69_1b (.cons arc69_2a arc69_2b (.cons arc69_3a arc69_3b (.cons
  arc69_4a arc69_4b (.cons arc69_5a arc69_5b (.cons arc69_6a arc69_6b (.cons arc69_7a arc69_7b (.cons arc69_8a arc69_8b (.cons arc69_9a arc69_9b
  (.cons arc69_10a arc69_10b (.cons arc69_11a arc69_11b (.cons arc69_12a arc69_12b (.cons arc69_13a arc69_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail69a⟩, ⟨_, _, tail69b⟩⟩

theorem arc70_0a : arcOk 70 skip70 0 false ⟨35616, 1301, 6, 8, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc70_0b : arcOk 70 skip70 0 true ⟨35616, 1301, 6, 8, 10, 9, 4, 69⟩ = true := by decide +kernel
theorem arc70_1a : arcOk 70 skip70 1 false ⟨35616, 1301, 5, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc70_1b : arcOk 70 skip70 1 true ⟨36917, 35616, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc70_2a : arcOk 70 skip70 2 false ⟨36917, 35616, 7, 5, 5, 4, 7, 67⟩ = true := by decide +kernel
theorem arc70_2b : arcOk 70 skip70 2 true ⟨36917, 35616, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc70_3a : arcOk 70 skip70 3 false ⟨36917, 35616, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc70_3b : arcOk 70 skip70 3 true ⟨36917, 35616, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc70_4a : arcOk 70 skip70 4 false ⟨36917, 35616, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc70_4b : arcOk 70 skip70 4 true ⟨36917, 35616, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc70_5a : arcOk 70 skip70 5 false ⟨36917, 35616, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc70_5b : arcOk 70 skip70 5 true ⟨36917, 35616, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc70_6a : arcOk 70 skip70 6 false ⟨36917, 35616, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc70_6b : arcOk 70 skip70 6 true ⟨36917, 35616, 7, 3, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc70_7a : arcOk 70 skip70 7 false ⟨36917, 35616, 7, 3, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc70_7b : arcOk 70 skip70 7 true ⟨36917, 35616, 7, 2, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc70_8a : arcOk 70 skip70 8 false ⟨36917, 35616, 7, 2, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc70_8b : arcOk 70 skip70 8 true ⟨36917, 35616, 7, 1, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc70_9a : arcOk 70 skip70 9 false ⟨36917, 35616, 7, 1, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc70_9b : arcOk 70 skip70 9 true ⟨36917, 35616, 7, 0, 8, 8, 13, 72⟩ = true := by decide +kernel
theorem arc70_10a : arcOk 70 skip70 10 false ⟨36917, 35616, 7, 0, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc70_10b : arcOk 70 skip70 10 true ⟨36917, 35616, 7, 0, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc70_11a : arcOk 70 skip70 11 false ⟨36917, 35616, 7, 0, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc70_11b : arcOk 70 skip70 11 true ⟨36917, 35616, 6, 0, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc70_12a : arcOk 70 skip70 12 false ⟨36917, 35616, 6, 0, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc70_12b : arcOk 70 skip70 12 true ⟨36917, 35616, 5, 0, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc70_13a : arcOk 70 skip70 13 false ⟨36917, 7123680, 5, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc70_13b : arcOk 70 skip70 13 true ⟨36917, 7123680, 4, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail70a : tailOk 70 skip70 false 36917 35616 = true := by decide +kernel
theorem tail70b : tailOk 70 skip70 true 36917 35616 = true := by decide +kernel
theorem swept70 : Swept 70 skip70 := ⟨⟨_, (.cons arc70_0a arc70_0b (.cons arc70_1a arc70_1b (.cons arc70_2a arc70_2b (.cons arc70_3a arc70_3b (.cons
  arc70_4a arc70_4b (.cons arc70_5a arc70_5b (.cons arc70_6a arc70_6b (.cons arc70_7a arc70_7b (.cons arc70_8a arc70_8b (.cons arc70_9a arc70_9b
  (.cons arc70_10a arc70_10b (.cons arc70_11a arc70_11b (.cons arc70_12a arc70_12b (.cons arc70_13a arc70_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail70a⟩, ⟨_, _, tail70b⟩⟩

theorem arc71_0a : arcOk 71 skip71 0 false ⟨36917, 17808, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc71_0b : arcOk 71 skip71 0 true ⟨36917, 17808, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc71_1a : arcOk 71 skip71 1 false ⟨36917, 17808, 7, 6, 6, 4, 6, 71⟩ = true := by decide +kernel
theorem arc71_1b : arcOk 71 skip71 1 true ⟨36917, 17808, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc71_2a : arcOk 71 skip71 2 false ⟨36917, 17808, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc71_2b : arcOk 71 skip71 2 true ⟨36917, 17808, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc71_3a : arcOk 71 skip71 3 false ⟨36917, 17808, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc71_3b : arcOk 71 skip71 3 true ⟨36917, 17808, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc71_4a : arcOk 71 skip71 4 false ⟨36917, 17808, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc71_4b : arcOk 71 skip71 4 true ⟨36917, 17808, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc71_5a : arcOk 71 skip71 5 false ⟨36917, 17808, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc71_5b : arcOk 71 skip71 5 true ⟨36917, 17808, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc71_6a : arcOk 71 skip71 6 false ⟨36917, 17808, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc71_6b : arcOk 71 skip71 6 true ⟨36917, 17808, 7, 3, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc71_7a : arcOk 71 skip71 7 false ⟨36917, 17808, 7, 3, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc71_7b : arcOk 71 skip71 7 true ⟨36917, 17808, 7, 2, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc71_8a : arcOk 71 skip71 8 false ⟨36917, 17808, 7, 2, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc71_8b : arcOk 71 skip71 8 true ⟨36917, 460812, 7, 1, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc71_9a : arcOk 71 skip71 9 false ⟨36917, 903816, 7, 1, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc71_9b : arcOk 71 skip71 9 true ⟨36917, 17808, 7, 0, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc71_10a : arcOk 71 skip71 10 false ⟨3561840, 36917, 1, 6, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc71_10b : arcOk 71 skip71 10 true ⟨36917, 17808, 6, 0, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc71_11a : arcOk 71 skip71 11 false ⟨3561840, 36917, 1, 5, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc71_11b : arcOk 71 skip71 11 true ⟨36917, 17808, 5, 0, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc71_12a : arcOk 71 skip71 12 false ⟨36917, 4447848, 5, 0, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc71_12b : arcOk 71 skip71 12 true ⟨36917, 4447848, 4, 0, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc71_13a : arcOk 71 skip71 13 false ⟨36917, 4447848, 4, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc71_13b : arcOk 71 skip71 13 true ⟨36917, 4447848, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail71a : tailOk 71 skip71 false 36917 17808 = true := by decide +kernel
theorem tail71b : tailOk 71 skip71 true 36917 17808 = true := by decide +kernel
theorem swept71 : Swept 71 skip71 := ⟨⟨_, (.cons arc71_0a arc71_0b (.cons arc71_1a arc71_1b (.cons arc71_2a arc71_2b (.cons arc71_3a arc71_3b (.cons
  arc71_4a arc71_4b (.cons arc71_5a arc71_5b (.cons arc71_6a arc71_6b (.cons arc71_7a arc71_7b (.cons arc71_8a arc71_8b (.cons arc71_9a arc71_9b
  (.cons arc71_10a arc71_10b (.cons arc71_11a arc71_11b (.cons arc71_12a arc71_12b (.cons arc71_13a arc71_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail71a⟩, ⟨_, _, tail71b⟩⟩

theorem sweeps18 : ∀ t, 68 ≤ t → t < 72 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 68 ∨ t = 69 ∨ t = 70 ∨ t = 71 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept68
  · exact swept69
  · exact swept70
  · exact swept71

end AsIf.Tanf
