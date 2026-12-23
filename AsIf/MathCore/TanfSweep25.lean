import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 96 ≤ t < 100: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc96_0a : arcOk 96 skip96 0 false ⟨9318, 9185, 8, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc96_0b : arcOk 96 skip96 0 true ⟨9318, 9185, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc96_1a : arcOk 96 skip96 1 false ⟨9318, 9185, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc96_1b : arcOk 96 skip96 1 true ⟨9318, 9185, 8, 5, 9, 9, 5, 69⟩ = true := by decide +kernel
theorem arc96_2a : arcOk 96 skip96 2 false ⟨9318, 9185, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc96_2b : arcOk 96 skip96 2 true ⟨148955, 9318, 5, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc96_3a : arcOk 96 skip96 3 false ⟨148955, 9318, 5, 7, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc96_3b : arcOk 96 skip96 3 true ⟨148955, 9318, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc96_4a : arcOk 96 skip96 4 false ⟨148955, 9318, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc96_4b : arcOk 96 skip96 4 true ⟨158273, 9318, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc96_5a : arcOk 96 skip96 5 false ⟨158273, 9318, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc96_5b : arcOk 96 skip96 5 true ⟨158273, 9318, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc96_6a : arcOk 96 skip96 6 false ⟨158273, 9318, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc96_6b : arcOk 96 skip96 6 true ⟨158273, 9318, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc96_7a : arcOk 96 skip96 7 false ⟨158273, 9318, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc96_7b : arcOk 96 skip96 7 true ⟨158273, 167591, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc96_8a : arcOk 96 skip96 8 false ⟨158273, 167591, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc96_8b : arcOk 96 skip96 8 true ⟨325864, 158273, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc96_9a : arcOk 96 skip96 9 false ⟨325864, 158273, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc96_9b : arcOk 96 skip96 9 true ⟨484137, 158273, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc96_10a : arcOk 96 skip96 10 false ⟨484137, 158273, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc96_10b : arcOk 96 skip96 10 true ⟨642410, 484137, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc96_11a : arcOk 96 skip96 11 false ⟨642410, 484137, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc96_11b : arcOk 96 skip96 11 true ⟨1126547, 642410, 2, 2, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc96_12a : arcOk 96 skip96 12 false ⟨642410, 484137, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc96_12b : arcOk 96 skip96 12 true ⟨1126547, 642410, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc96_13a : arcOk 96 skip96 13 false ⟨1126547, 642410, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc96_13b : arcOk 96 skip96 13 true ⟨1126547, 642410, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail96a : tailOk 96 skip96 false 158273 9318 = true := by decide +kernel
theorem tail96b : tailOk 96 skip96 true 158273 9318 = true := by decide +kernel
theorem swept96 : Swept 96 skip96 := ⟨⟨_, (.cons arc96_0a arc96_0b (.cons arc96_1a arc96_1b (.cons arc96_2a arc96_2b (.cons arc96_3a arc96_3b (.cons
  arc96_4a arc96_4b (.cons arc96_5a arc96_5b (.cons arc96_6a arc96_6b (.cons arc96_7a arc96_7b (.cons arc96_8a arc96_8b (.cons arc96_9a arc96_9b
  (.cons arc96_10a arc96_10b (.cons arc96_11a arc96_11b (.cons arc96_12a arc96_12b (.cons arc96_13a arc96_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail96a⟩, ⟨_, _, tail96b⟩⟩

theorem arc97_0a : arcOk 97 skip97 0 false ⟨4659, 13844, 9, 5, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc97_0b : arcOk 97 skip97 0 true ⟨148955, 4659, 5, 8, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc97_1a : arcOk 97 skip97 1 false ⟨4659, 79070, 9, 4, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc97_1b : arcOk 97 skip97 1 true ⟨148955, 4659, 5, 8, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc97_2a : arcOk 97 skip97 2 false ⟨148955, 4659, 5, 8, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc97_2b : arcOk 97 skip97 2 true ⟨153614, 4659, 5, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc97_3a : arcOk 97 skip97 3 false ⟨153614, 4659, 5, 7, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc97_3b : arcOk 97 skip97 3 true ⟨153614, 4659, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc97_4a : arcOk 97 skip97 4 false ⟨158273, 4659, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc97_4b : arcOk 97 skip97 4 true ⟨158273, 4659, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc97_5a : arcOk 97 skip97 5 false ⟨158273, 4659, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc97_5b : arcOk 97 skip97 5 true ⟨158273, 4659, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc97_6a : arcOk 97 skip97 6 false ⟨158273, 4659, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc97_6b : arcOk 97 skip97 6 true ⟨162932, 158273, 5, 4, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc97_7a : arcOk 97 skip97 7 false ⟨162932, 158273, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc97_7b : arcOk 97 skip97 7 true ⟨162932, 158273, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc97_8a : arcOk 97 skip97 8 false ⟨162932, 158273, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc97_8b : arcOk 97 skip97 8 true ⟨321205, 162932, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc97_9a : arcOk 97 skip97 9 false ⟨321205, 162932, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc97_9b : arcOk 97 skip97 9 true ⟨321205, 162932, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc97_10a : arcOk 97 skip97 10 false ⟨321205, 162932, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc97_10b : arcOk 97 skip97 10 true ⟨805342, 321205, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc97_11a : arcOk 97 skip97 11 false ⟨805342, 321205, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc97_11b : arcOk 97 skip97 11 true ⟨1126547, 321205, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc97_12a : arcOk 97 skip97 12 false ⟨1126547, 321205, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc97_12b : arcOk 97 skip97 12 true ⟨1126547, 321205, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc97_13a : arcOk 97 skip97 13 false ⟨1126547, 321205, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc97_13b : arcOk 97 skip97 13 true ⟨1126547, 321205, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail97a : tailOk 97 skip97 false 321205 162932 = true := by decide +kernel
theorem tail97b : tailOk 97 skip97 true 321205 162932 = true := by decide +kernel
theorem swept97 : Swept 97 skip97 := ⟨⟨_, (.cons arc97_0a arc97_0b (.cons arc97_1a arc97_1b (.cons arc97_2a arc97_2b (.cons arc97_3a arc97_3b (.cons
  arc97_4a arc97_4b (.cons arc97_5a arc97_5b (.cons arc97_6a arc97_6b (.cons arc97_7a arc97_7b (.cons arc97_8a arc97_8b (.cons arc97_9a arc97_9b
  (.cons arc97_10a arc97_10b (.cons arc97_11a arc97_11b (.cons arc97_12a arc97_12b (.cons arc97_13a arc97_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail97a⟩, ⟨_, _, tail97b⟩⟩

theorem arc98_0a : arcOk 98 skip98 0 false ⟨76807, 4659, 6, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc98_0b : arcOk 98 skip98 0 true ⟨76807, 4659, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc98_1a : arcOk 98 skip98 1 false ⟨72148, 4659, 6, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc98_1b : arcOk 98 skip98 1 true ⟨76807, 4659, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc98_2a : arcOk 98 skip98 2 false ⟨76807, 4659, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc98_2b : arcOk 98 skip98 2 true ⟨76807, 4659, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc98_3a : arcOk 98 skip98 3 false ⟨76807, 4659, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc98_3b : arcOk 98 skip98 3 true ⟨76807, 4659, 5, 7, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc98_4a : arcOk 98 skip98 4 false ⟨76807, 4659, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc98_4b : arcOk 98 skip98 4 true ⟨81466, 76807, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc98_5a : arcOk 98 skip98 5 false ⟨76807, 4659, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc98_5b : arcOk 98 skip98 5 true ⟨81466, 76807, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc98_6a : arcOk 98 skip98 6 false ⟨81466, 76807, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc98_6b : arcOk 98 skip98 6 true ⟨81466, 158273, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc98_7a : arcOk 98 skip98 7 false ⟨81466, 158273, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc98_7b : arcOk 98 skip98 7 true ⟨321205, 81466, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc98_8a : arcOk 98 skip98 8 false ⟨321205, 81466, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc98_8b : arcOk 98 skip98 8 true ⟨321205, 81466, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc98_9a : arcOk 98 skip98 9 false ⟨321205, 81466, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc98_9b : arcOk 98 skip98 9 true ⟨321205, 402671, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc98_10a : arcOk 98 skip98 10 false ⟨321205, 402671, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc98_10b : arcOk 98 skip98 10 true ⟨723876, 402671, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc98_11a : arcOk 98 skip98 11 false ⟨723876, 402671, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc98_11b : arcOk 98 skip98 11 true ⟨723876, 402671, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc98_12a : arcOk 98 skip98 12 false ⟨723876, 402671, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc98_12b : arcOk 98 skip98 12 true ⟨1126547, 723876, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc98_13a : arcOk 98 skip98 13 false ⟨1126547, 723876, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc98_13b : arcOk 98 skip98 13 true ⟨1126547, 1850423, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail98a : tailOk 98 skip98 false 81466 76807 = true := by decide +kernel
theorem tail98b : tailOk 98 skip98 true 81466 76807 = true := by decide +kernel
theorem swept98 : Swept 98 skip98 := ⟨⟨_, (.cons arc98_0a arc98_0b (.cons arc98_1a arc98_1b (.cons arc98_2a arc98_2b (.cons arc98_3a arc98_3b (.cons
  arc98_4a arc98_4b (.cons arc98_5a arc98_5b (.cons arc98_6a arc98_6b (.cons arc98_7a arc98_7b (.cons arc98_8a arc98_8b (.cons arc98_9a arc98_9b
  (.cons arc98_10a arc98_10b (.cons arc98_11a arc98_11b (.cons arc98_12a arc98_12b (.cons arc98_13a arc98_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail98a⟩, ⟨_, _, tail98b⟩⟩

theorem arc99_0a : arcOk 99 skip99 0 false ⟨36074, 4659, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc99_0b : arcOk 99 skip99 0 true ⟨36074, 4659, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc99_1a : arcOk 99 skip99 1 false ⟨36074, 4659, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc99_1b : arcOk 99 skip99 1 true ⟨36074, 4659, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc99_2a : arcOk 99 skip99 2 false ⟨36074, 4659, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc99_2b : arcOk 99 skip99 2 true ⟨40733, 36074, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc99_3a : arcOk 99 skip99 3 false ⟨40733, 36074, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc99_3b : arcOk 99 skip99 3 true ⟨40733, 36074, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc99_4a : arcOk 99 skip99 4 false ⟨40733, 36074, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc99_4b : arcOk 99 skip99 4 true ⟨40733, 36074, 7, 5, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc99_5a : arcOk 99 skip99 5 false ⟨40733, 36074, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc99_5b : arcOk 99 skip99 5 true ⟨40733, 117540, 7, 4, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc99_6a : arcOk 99 skip99 6 false ⟨199006, 40733, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc99_6b : arcOk 99 skip99 6 true ⟨280472, 40733, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc99_7a : arcOk 99 skip99 7 false ⟨280472, 40733, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc99_7b : arcOk 99 skip99 7 true ⟨361938, 40733, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc99_8a : arcOk 99 skip99 8 false ⟨361938, 40733, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc99_8b : arcOk 99 skip99 8 true ⟨361938, 40733, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc99_9a : arcOk 99 skip99 9 false ⟨361938, 40733, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc99_9b : arcOk 99 skip99 9 true ⟨361938, 40733, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc99_10a : arcOk 99 skip99 10 false ⟨361938, 40733, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc99_10b : arcOk 99 skip99 10 true ⟨361938, 402671, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc99_11a : arcOk 99 skip99 11 false ⟨764609, 361938, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc99_11b : arcOk 99 skip99 11 true ⟨1126547, 361938, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc99_12a : arcOk 99 skip99 12 false ⟨1126547, 361938, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc99_12b : arcOk 99 skip99 12 true ⟨1488485, 1126547, 2, 1, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc99_13a : arcOk 99 skip99 13 false ⟨1126547, 361938, 1, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc99_13b : arcOk 99 skip99 13 true ⟨1488485, 1126547, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail99a : tailOk 99 skip99 false 40733 36074 = true := by decide +kernel
theorem tail99b : tailOk 99 skip99 true 40733 36074 = true := by decide +kernel
theorem swept99 : Swept 99 skip99 := ⟨⟨_, (.cons arc99_0a arc99_0b (.cons arc99_1a arc99_1b (.cons arc99_2a arc99_2b (.cons arc99_3a arc99_3b (.cons
  arc99_4a arc99_4b (.cons arc99_5a arc99_5b (.cons arc99_6a arc99_6b (.cons arc99_7a arc99_7b (.cons arc99_8a arc99_8b (.cons arc99_9a arc99_9b
  (.cons arc99_10a arc99_10b (.cons arc99_11a arc99_11b (.cons arc99_12a arc99_12b (.cons arc99_13a arc99_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail99a⟩, ⟨_, _, tail99b⟩⟩

theorem sweeps25 : ∀ t, 96 ≤ t → t < 100 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 96 ∨ t = 97 ∨ t = 98 ∨ t = 99 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept96
  · exact swept97
  · exact swept98
  · exact swept99

end AsIf.Tanf
