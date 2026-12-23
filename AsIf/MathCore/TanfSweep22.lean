import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 84 ≤ t < 88: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc84_0a : arcOk 84 skip84 0 false ⟨9701, 1512, 8, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc84_0b : arcOk 84 skip84 0 true ⟨9701, 1512, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc84_1a : arcOk 84 skip84 1 false ⟨9701, 1512, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc84_1b : arcOk 84 skip84 1 true ⟨9701, 1512, 8, 5, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc84_2a : arcOk 84 skip84 2 false ⟨9701, 1512, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc84_2b : arcOk 84 skip84 2 true ⟨244037, 9701, 5, 8, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc84_3a : arcOk 84 skip84 3 false ⟨244037, 9701, 5, 8, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc84_3b : arcOk 84 skip84 3 true ⟨244037, 9701, 5, 8, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc84_4a : arcOk 84 skip84 4 false ⟨244037, 9701, 5, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc84_4b : arcOk 84 skip84 4 true ⟨244037, 9701, 4, 7, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc84_5a : arcOk 84 skip84 5 false ⟨253738, 9701, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc84_5b : arcOk 84 skip84 5 true ⟨263439, 9701, 4, 6, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc84_6a : arcOk 84 skip84 6 false ⟨263439, 9701, 4, 7, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc84_6b : arcOk 84 skip84 6 true ⟨263439, 9701, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc84_7a : arcOk 84 skip84 7 false ⟨263439, 9701, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc84_7b : arcOk 84 skip84 7 true ⟨263439, 9701, 4, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc84_8a : arcOk 84 skip84 8 false ⟨263439, 9701, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc84_8b : arcOk 84 skip84 8 true ⟨263439, 9701, 3, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc84_9a : arcOk 84 skip84 9 false ⟨263439, 9701, 3, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc84_9b : arcOk 84 skip84 9 true ⟨263439, 9701, 4, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc84_10a : arcOk 84 skip84 10 false ⟨263439, 9701, 4, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc84_10b : arcOk 84 skip84 10 true ⟨800018, 536579, 3, 2, 7, 7, 14, 77⟩ = true := by decide +kernel
theorem arc84_11a : arcOk 84 skip84 11 false ⟨263439, 536579, 3, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc84_11b : arcOk 84 skip84 11 true ⟨800018, 536579, 3, 2, 10, 10, 14, 74⟩ = true := by decide +kernel
theorem arc84_12a : arcOk 84 skip84 12 false ⟨800018, 536579, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc84_12b : arcOk 84 skip84 12 true ⟨800018, 536579, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc84_13a : arcOk 84 skip84 13 false ⟨800018, 536579, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc84_13b : arcOk 84 skip84 13 true ⟨800018, 536579, 3, 0, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail84a : tailOk 84 skip84 false 263439 9701 = true := by decide +kernel
theorem tail84b : tailOk 84 skip84 true 263439 9701 = true := by decide +kernel
theorem swept84 : Swept 84 skip84 := ⟨⟨_, (.cons arc84_0a arc84_0b (.cons arc84_1a arc84_1b (.cons arc84_2a arc84_2b (.cons arc84_3a arc84_3b (.cons
  arc84_4a arc84_4b (.cons arc84_5a arc84_5b (.cons arc84_6a arc84_6b (.cons arc84_7a arc84_7b (.cons arc84_8a arc84_8b (.cons arc84_9a arc84_9b
  (.cons arc84_10a arc84_10b (.cons arc84_11a arc84_11b (.cons arc84_12a arc84_12b (.cons arc84_13a arc84_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail84a⟩, ⟨_, _, tail84b⟩⟩

theorem arc85_0a : arcOk 85 skip85 0 false ⟨9701, 756, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc85_0b : arcOk 85 skip85 0 true ⟨9701, 10457, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc85_1a : arcOk 85 skip85 1 false ⟨9701, 10457, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc85_1b : arcOk 85 skip85 1 true ⟨9701, 10457, 8, 5, 9, 9, 5, 69⟩ = true := by decide +kernel
theorem arc85_2a : arcOk 85 skip85 2 false ⟨9701, 10457, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc85_2b : arcOk 85 skip85 2 true ⟨126869, 9701, 5, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc85_3a : arcOk 85 skip85 3 false ⟨126869, 9701, 5, 7, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc85_3b : arcOk 85 skip85 3 true ⟨126869, 9701, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc85_4a : arcOk 85 skip85 4 false ⟨126869, 9701, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc85_4b : arcOk 85 skip85 4 true ⟨126869, 9701, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc85_5a : arcOk 85 skip85 5 false ⟨126869, 9701, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc85_5b : arcOk 85 skip85 5 true ⟨126869, 9701, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc85_6a : arcOk 85 skip85 6 false ⟨126869, 9701, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc85_6b : arcOk 85 skip85 6 true ⟨136570, 126869, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc85_7a : arcOk 85 skip85 7 false ⟨136570, 126869, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc85_7b : arcOk 85 skip85 7 true ⟨400009, 136570, 4, 4, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc85_8a : arcOk 85 skip85 8 false ⟨126869, 136570, 4, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc85_8b : arcOk 85 skip85 8 true ⟨400009, 136570, 4, 4, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc85_9a : arcOk 85 skip85 9 false ⟨400009, 136570, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc85_9b : arcOk 85 skip85 9 true ⟨400009, 136570, 4, 3, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc85_10a : arcOk 85 skip85 10 false ⟨400009, 136570, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc85_10b : arcOk 85 skip85 10 true ⟨400009, 136570, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc85_11a : arcOk 85 skip85 11 false ⟨400009, 136570, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc85_11b : arcOk 85 skip85 11 true ⟨400009, 136570, 4, 1, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc85_12a : arcOk 85 skip85 12 false ⟨400009, 136570, 4, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc85_12b : arcOk 85 skip85 12 true ⟨400009, 136570, 4, 0, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc85_13a : arcOk 85 skip85 13 false ⟨400009, 136570, 4, 0, 3, 2, 16, 68⟩ = true := by decide +kernel
theorem arc85_13b : arcOk 85 skip85 13 true ⟨400009, 136570, 4, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail85a : tailOk 85 skip85 false 400009 136570 = true := by decide +kernel
theorem tail85b : tailOk 85 skip85 true 400009 136570 = true := by decide +kernel
theorem swept85 : Swept 85 skip85 := ⟨⟨_, (.cons arc85_0a arc85_0b (.cons arc85_1a arc85_1b (.cons arc85_2a arc85_2b (.cons arc85_3a arc85_3b (.cons
  arc85_4a arc85_4b (.cons arc85_5a arc85_5b (.cons arc85_6a arc85_6b (.cons arc85_7a arc85_7b (.cons arc85_8a arc85_8b (.cons arc85_9a arc85_9b
  (.cons arc85_10a arc85_10b (.cons arc85_11a arc85_11b (.cons arc85_12a arc85_12b (.cons arc85_13a arc85_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail85a⟩, ⟨_, _, tail85b⟩⟩

theorem arc86_0a : arcOk 86 skip86 0 false ⟨9701, 10079, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc86_0b : arcOk 86 skip86 0 true ⟨39182, 9701, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc86_1a : arcOk 86 skip86 1 false ⟨39182, 9701, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc86_1b : arcOk 86 skip86 1 true ⟨39182, 9701, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc86_2a : arcOk 86 skip86 2 false ⟨39182, 9701, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc86_2b : arcOk 86 skip86 2 true ⟨58584, 9701, 5, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc86_3a : arcOk 86 skip86 3 false ⟨48883, 9701, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc86_3b : arcOk 86 skip86 3 true ⟨58584, 9701, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc86_4a : arcOk 86 skip86 4 false ⟨68285, 58584, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc86_4b : arcOk 86 skip86 4 true ⟨68285, 58584, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc86_5a : arcOk 86 skip86 5 false ⟨68285, 58584, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc86_5b : arcOk 86 skip86 5 true ⟨68285, 58584, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc86_6a : arcOk 86 skip86 6 false ⟨68285, 58584, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc86_6b : arcOk 86 skip86 6 true ⟨68285, 195154, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc86_7a : arcOk 86 skip86 7 false ⟨68285, 195154, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc86_7b : arcOk 86 skip86 7 true ⟨400009, 68285, 4, 5, 10, 10, 10, 74⟩ = true := by decide +kernel
theorem arc86_8a : arcOk 86 skip86 8 false ⟨331724, 68285, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc86_8b : arcOk 86 skip86 8 true ⟨400009, 68285, 4, 4, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc86_9a : arcOk 86 skip86 9 false ⟨400009, 68285, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc86_9b : arcOk 86 skip86 9 true ⟨400009, 68285, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc86_10a : arcOk 86 skip86 10 false ⟨400009, 68285, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc86_10b : arcOk 86 skip86 10 true ⟨400009, 68285, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc86_11a : arcOk 86 skip86 11 false ⟨400009, 68285, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc86_11b : arcOk 86 skip86 11 true ⟨400009, 68285, 4, 1, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc86_12a : arcOk 86 skip86 12 false ⟨400009, 468294, 4, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc86_12b : arcOk 86 skip86 12 true ⟨3668366, 400009, 1, 3, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc86_13a : arcOk 86 skip86 13 false ⟨400009, 68285, 4, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc86_13b : arcOk 86 skip86 13 true ⟨3668366, 400009, 1, 3, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail86a : tailOk 86 skip86 false 68285 58584 = true := by decide +kernel
theorem tail86b : tailOk 86 skip86 true 68285 58584 = true := by decide +kernel
theorem swept86 : Swept 86 skip86 := ⟨⟨_, (.cons arc86_0a arc86_0b (.cons arc86_1a arc86_1b (.cons arc86_2a arc86_2b (.cons arc86_3a arc86_3b (.cons
  arc86_4a arc86_4b (.cons arc86_5a arc86_5b (.cons arc86_6a arc86_6b (.cons arc86_7a arc86_7b (.cons arc86_8a arc86_8b (.cons arc86_9a arc86_9b
  (.cons arc86_10a arc86_10b (.cons arc86_11a arc86_11b (.cons arc86_12a arc86_12b (.cons arc86_13a arc86_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail86a⟩, ⟨_, _, tail86b⟩⟩

theorem arc87_0a : arcOk 87 skip87 0 false ⟨29292, 9701, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc87_0b : arcOk 87 skip87 0 true ⟨29292, 9701, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc87_1a : arcOk 87 skip87 1 false ⟨29292, 9701, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc87_1b : arcOk 87 skip87 1 true ⟨29292, 9701, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc87_2a : arcOk 87 skip87 2 false ⟨9701, 29292, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc87_2b : arcOk 87 skip87 2 true ⟨68285, 29292, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc87_3a : arcOk 87 skip87 3 false ⟨68285, 29292, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc87_3b : arcOk 87 skip87 3 true ⟨68285, 29292, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc87_4a : arcOk 87 skip87 4 false ⟨68285, 29292, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc87_4b : arcOk 87 skip87 4 true ⟨68285, 29292, 6, 6, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc87_5a : arcOk 87 skip87 5 false ⟨68285, 29292, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc87_5b : arcOk 87 skip87 5 true ⟨68285, 97577, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc87_6a : arcOk 87 skip87 6 false ⟨68285, 97577, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc87_6b : arcOk 87 skip87 6 true ⟨165862, 68285, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc87_7a : arcOk 87 skip87 7 false ⟨165862, 68285, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc87_7b : arcOk 87 skip87 7 true ⟨165862, 234147, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc87_8a : arcOk 87 skip87 8 false ⟨165862, 234147, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc87_8b : arcOk 87 skip87 8 true ⟨400009, 234147, 4, 4, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc87_9a : arcOk 87 skip87 9 false ⟨400009, 234147, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc87_9b : arcOk 87 skip87 9 true ⟨400009, 234147, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc87_10a : arcOk 87 skip87 10 false ⟨400009, 234147, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc87_10b : arcOk 87 skip87 10 true ⟨400009, 234147, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc87_11a : arcOk 87 skip87 11 false ⟨400009, 234147, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc87_11b : arcOk 87 skip87 11 true ⟨1834183, 400009, 2, 3, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc87_12a : arcOk 87 skip87 12 false ⟨1034165, 400009, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc87_12b : arcOk 87 skip87 12 true ⟨1834183, 400009, 2, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc87_13a : arcOk 87 skip87 13 false ⟨1834183, 400009, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc87_13b : arcOk 87 skip87 13 true ⟨1834183, 400009, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail87a : tailOk 87 skip87 false 400009 234147 = true := by decide +kernel
theorem tail87b : tailOk 87 skip87 true 400009 234147 = true := by decide +kernel
theorem swept87 : Swept 87 skip87 := ⟨⟨_, (.cons arc87_0a arc87_0b (.cons arc87_1a arc87_1b (.cons arc87_2a arc87_2b (.cons arc87_3a arc87_3b (.cons
  arc87_4a arc87_4b (.cons arc87_5a arc87_5b (.cons arc87_6a arc87_6b (.cons arc87_7a arc87_7b (.cons arc87_8a arc87_8b (.cons arc87_9a arc87_9b
  (.cons arc87_10a arc87_10b (.cons arc87_11a arc87_11b (.cons arc87_12a arc87_12b (.cons arc87_13a arc87_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail87a⟩, ⟨_, _, tail87b⟩⟩

theorem sweeps22 : ∀ t, 84 ≤ t → t < 88 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 84 ∨ t = 85 ∨ t = 86 ∨ t = 87 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept84
  · exact swept85
  · exact swept86
  · exact swept87

end AsIf.Tanf
