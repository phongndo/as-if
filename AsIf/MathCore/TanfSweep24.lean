import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 92 ≤ t < 96: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc92_0a : arcOk 92 skip92 0 false ⟨9451, 16774, 8, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc92_0b : arcOk 92 skip92 0 true ⟨9451, 16774, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc92_1a : arcOk 92 skip92 1 false ⟨9451, 16774, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc92_1b : arcOk 92 skip92 1 true ⟨9451, 16774, 8, 5, 9, 9, 5, 69⟩ = true := by decide +kernel
theorem arc92_2a : arcOk 92 skip92 2 false ⟨9451, 16774, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc92_2b : arcOk 92 skip92 2 true ⟨130186, 9451, 5, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc92_3a : arcOk 92 skip92 3 false ⟨130186, 9451, 5, 7, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc92_3b : arcOk 92 skip92 3 true ⟨130186, 9451, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc92_4a : arcOk 92 skip92 4 false ⟨139637, 9451, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc92_4b : arcOk 92 skip92 4 true ⟨139637, 9451, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc92_5a : arcOk 92 skip92 5 false ⟨139637, 9451, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc92_5b : arcOk 92 skip92 5 true ⟨139637, 9451, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc92_6a : arcOk 92 skip92 6 false ⟨139637, 9451, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc92_6b : arcOk 92 skip92 6 true ⟨139637, 9451, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc92_7a : arcOk 92 skip92 7 false ⟨139637, 9451, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc92_7b : arcOk 92 skip92 7 true ⟨139637, 9451, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc92_8a : arcOk 92 skip92 8 false ⟨139637, 9451, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc92_8b : arcOk 92 skip92 8 true ⟨139637, 288725, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc92_9a : arcOk 92 skip92 9 false ⟨139637, 288725, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc92_9b : arcOk 92 skip92 9 true ⟨986910, 139637, 3, 4, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc92_10a : arcOk 92 skip92 10 false ⟨847273, 139637, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc92_10b : arcOk 92 skip92 10 true ⟨986910, 139637, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc92_11a : arcOk 92 skip92 11 false ⟨1126547, 139637, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc92_11b : arcOk 92 skip92 11 true ⟨1126547, 139637, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc92_12a : arcOk 92 skip92 12 false ⟨1126547, 139637, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc92_12b : arcOk 92 skip92 12 true ⟨1126547, 139637, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc92_13a : arcOk 92 skip92 13 false ⟨1126547, 139637, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc92_13b : arcOk 92 skip92 13 true ⟨1126547, 139637, 2, 0, 3, 3, 23, 71⟩ = true := by decide +kernel
theorem tail92a : tailOk 92 skip92 false 139637 9451 = true := by decide +kernel
theorem tail92b : tailOk 92 skip92 true 139637 9451 = true := by decide +kernel
theorem swept92 : Swept 92 skip92 := ⟨⟨_, (.cons arc92_0a arc92_0b (.cons arc92_1a arc92_1b (.cons arc92_2a arc92_2b (.cons arc92_3a arc92_3b (.cons
  arc92_4a arc92_4b (.cons arc92_5a arc92_5b (.cons arc92_6a arc92_6b (.cons arc92_7a arc92_7b (.cons arc92_8a arc92_8b (.cons arc92_9a arc92_9b
  (.cons arc92_10a arc92_10b (.cons arc92_11a arc92_11b (.cons arc92_12a arc92_12b (.cons arc92_13a arc92_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail92a⟩, ⟨_, _, tail92b⟩⟩

theorem arc93_0a : arcOk 93 skip93 0 false ⟨65093, 9451, 6, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc93_0b : arcOk 93 skip93 0 true ⟨65093, 9451, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc93_1a : arcOk 93 skip93 1 false ⟨65093, 9451, 6, 7, 6, 4, 6, 71⟩ = true := by decide +kernel
theorem arc93_1b : arcOk 93 skip93 1 true ⟨65093, 9451, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc93_2a : arcOk 93 skip93 2 false ⟨65093, 9451, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc93_2b : arcOk 93 skip93 2 true ⟨65093, 9451, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc93_3a : arcOk 93 skip93 3 false ⟨65093, 9451, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc93_3b : arcOk 93 skip93 3 true ⟨65093, 9451, 6, 7, 12, 12, 6, 68⟩ = true := by decide +kernel
theorem arc93_4a : arcOk 93 skip93 4 false ⟨74544, 65093, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc93_4b : arcOk 93 skip93 4 true ⟨65093, 9451, 5, 6, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc93_5a : arcOk 93 skip93 5 false ⟨74544, 65093, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc93_5b : arcOk 93 skip93 5 true ⟨139637, 74544, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc93_6a : arcOk 93 skip93 6 false ⟨74544, 65093, 5, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc93_6b : arcOk 93 skip93 6 true ⟨139637, 74544, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc93_7a : arcOk 93 skip93 7 false ⟨139637, 74544, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc93_7b : arcOk 93 skip93 7 true ⟨139637, 214181, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc93_8a : arcOk 93 skip93 8 false ⟨139637, 214181, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc93_8b : arcOk 93 skip93 8 true ⟨353818, 139637, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc93_9a : arcOk 93 skip93 9 false ⟨353818, 139637, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc93_9b : arcOk 93 skip93 9 true ⟨493455, 139637, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc93_10a : arcOk 93 skip93 10 false ⟨493455, 139637, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc93_10b : arcOk 93 skip93 10 true ⟨633092, 493455, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc93_11a : arcOk 93 skip93 11 false ⟨633092, 493455, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc93_11b : arcOk 93 skip93 11 true ⟨1126547, 633092, 2, 2, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc93_12a : arcOk 93 skip93 12 false ⟨633092, 493455, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc93_12b : arcOk 93 skip93 12 true ⟨1126547, 633092, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc93_13a : arcOk 93 skip93 13 false ⟨1126547, 633092, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc93_13b : arcOk 93 skip93 13 true ⟨1126547, 633092, 2, 0, 3, 3, 22, 75⟩ = true := by decide +kernel
theorem tail93a : tailOk 93 skip93 false 139637 74544 = true := by decide +kernel
theorem tail93b : tailOk 93 skip93 true 139637 74544 = true := by decide +kernel
theorem swept93 : Swept 93 skip93 := ⟨⟨_, (.cons arc93_0a arc93_0b (.cons arc93_1a arc93_1b (.cons arc93_2a arc93_2b (.cons arc93_3a arc93_3b (.cons
  arc93_4a arc93_4b (.cons arc93_5a arc93_5b (.cons arc93_6a arc93_6b (.cons arc93_7a arc93_7b (.cons arc93_8a arc93_8b (.cons arc93_9a arc93_9b
  (.cons arc93_10a arc93_10b (.cons arc93_11a arc93_11b (.cons arc93_12a arc93_12b (.cons arc93_13a arc93_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail93a⟩, ⟨_, _, tail93b⟩⟩

theorem arc94_0a : arcOk 94 skip94 0 false ⟨27821, 9451, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc94_0b : arcOk 94 skip94 0 true ⟨27821, 9451, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc94_1a : arcOk 94 skip94 1 false ⟨27821, 9451, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc94_1b : arcOk 94 skip94 1 true ⟨37272, 27821, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc94_2a : arcOk 94 skip94 2 false ⟨27821, 9451, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc94_2b : arcOk 94 skip94 2 true ⟨37272, 27821, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc94_3a : arcOk 94 skip94 3 false ⟨37272, 27821, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc94_3b : arcOk 94 skip94 3 true ⟨102365, 37272, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc94_4a : arcOk 94 skip94 4 false ⟨102365, 37272, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc94_4b : arcOk 94 skip94 4 true ⟨139637, 37272, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc94_5a : arcOk 94 skip94 5 false ⟨102365, 37272, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc94_5b : arcOk 94 skip94 5 true ⟨139637, 37272, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc94_6a : arcOk 94 skip94 6 false ⟨139637, 37272, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc94_6b : arcOk 94 skip94 6 true ⟨176909, 139637, 5, 4, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc94_7a : arcOk 94 skip94 7 false ⟨176909, 139637, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc94_7b : arcOk 94 skip94 7 true ⟨176909, 139637, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc94_8a : arcOk 94 skip94 8 false ⟨176909, 139637, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc94_8b : arcOk 94 skip94 8 true ⟨316546, 176909, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc94_9a : arcOk 94 skip94 9 false ⟨316546, 176909, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc94_9b : arcOk 94 skip94 9 true ⟨316546, 176909, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc94_10a : arcOk 94 skip94 10 false ⟨316546, 176909, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc94_10b : arcOk 94 skip94 10 true ⟨810001, 316546, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc94_11a : arcOk 94 skip94 11 false ⟨810001, 316546, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc94_11b : arcOk 94 skip94 11 true ⟨1126547, 316546, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc94_12a : arcOk 94 skip94 12 false ⟨1126547, 316546, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc94_12b : arcOk 94 skip94 12 true ⟨1126547, 316546, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc94_13a : arcOk 94 skip94 13 false ⟨1126547, 316546, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc94_13b : arcOk 94 skip94 13 true ⟨1126547, 316546, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail94a : tailOk 94 skip94 false 316546 176909 = true := by decide +kernel
theorem tail94b : tailOk 94 skip94 true 316546 176909 = true := by decide +kernel
theorem swept94 : Swept 94 skip94 := ⟨⟨_, (.cons arc94_0a arc94_0b (.cons arc94_1a arc94_1b (.cons arc94_2a arc94_2b (.cons arc94_3a arc94_3b (.cons
  arc94_4a arc94_4b (.cons arc94_5a arc94_5b (.cons arc94_6a arc94_6b (.cons arc94_7a arc94_7b (.cons arc94_8a arc94_8b (.cons arc94_9a arc94_9b
  (.cons arc94_10a arc94_10b (.cons arc94_11a arc94_11b (.cons arc94_12a arc94_12b (.cons arc94_13a arc94_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail94a⟩, ⟨_, _, tail94b⟩⟩

theorem arc95_0a : arcOk 95 skip95 0 false ⟨18636, 9185, 8, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc95_0b : arcOk 95 skip95 0 true ⟨18636, 9185, 8, 6, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc95_1a : arcOk 95 skip95 1 false ⟨18636, 9185, 8, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc95_1b : arcOk 95 skip95 1 true ⟨18636, 9185, 8, 6, 9, 9, 5, 69⟩ = true := by decide +kernel
theorem arc95_2a : arcOk 95 skip95 2 false ⟨18636, 9185, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc95_2b : arcOk 95 skip95 2 true ⟨18636, 9185, 7, 5, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc95_3a : arcOk 95 skip95 3 false ⟨18636, 9185, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc95_3b : arcOk 95 skip95 3 true ⟨121001, 18636, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc95_4a : arcOk 95 skip95 4 false ⟨121001, 18636, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc95_4b : arcOk 95 skip95 4 true ⟨158273, 18636, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc95_5a : arcOk 95 skip95 5 false ⟨139637, 18636, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc95_5b : arcOk 95 skip95 5 true ⟨158273, 18636, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc95_6a : arcOk 95 skip95 6 false ⟨158273, 18636, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc95_6b : arcOk 95 skip95 6 true ⟨158273, 18636, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc95_7a : arcOk 95 skip95 7 false ⟨158273, 18636, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc95_7b : arcOk 95 skip95 7 true ⟨158273, 18636, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc95_8a : arcOk 95 skip95 8 false ⟨158273, 18636, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc95_8b : arcOk 95 skip95 8 true ⟨158273, 176909, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc95_9a : arcOk 95 skip95 9 false ⟨158273, 176909, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc95_9b : arcOk 95 skip95 9 true ⟨651728, 158273, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc95_10a : arcOk 95 skip95 10 false ⟨651728, 158273, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc95_10b : arcOk 95 skip95 10 true ⟨968274, 158273, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc95_11a : arcOk 95 skip95 11 false ⟨968274, 158273, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc95_11b : arcOk 95 skip95 11 true ⟨1126547, 158273, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc95_12a : arcOk 95 skip95 12 false ⟨1126547, 158273, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc95_12b : arcOk 95 skip95 12 true ⟨1126547, 158273, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc95_13a : arcOk 95 skip95 13 false ⟨1126547, 158273, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc95_13b : arcOk 95 skip95 13 true ⟨1126547, 158273, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail95a : tailOk 95 skip95 false 158273 18636 = true := by decide +kernel
theorem tail95b : tailOk 95 skip95 true 158273 18636 = true := by decide +kernel
theorem swept95 : Swept 95 skip95 := ⟨⟨_, (.cons arc95_0a arc95_0b (.cons arc95_1a arc95_1b (.cons arc95_2a arc95_2b (.cons arc95_3a arc95_3b (.cons
  arc95_4a arc95_4b (.cons arc95_5a arc95_5b (.cons arc95_6a arc95_6b (.cons arc95_7a arc95_7b (.cons arc95_8a arc95_8b (.cons arc95_9a arc95_9b
  (.cons arc95_10a arc95_10b (.cons arc95_11a arc95_11b (.cons arc95_12a arc95_12b (.cons arc95_13a arc95_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail95a⟩, ⟨_, _, tail95b⟩⟩

theorem sweeps24 : ∀ t, 92 ≤ t → t < 96 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 92 ∨ t = 93 ∨ t = 94 ∨ t = 95 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept92
  · exact swept93
  · exact swept94
  · exact swept95

end AsIf.Tanf
