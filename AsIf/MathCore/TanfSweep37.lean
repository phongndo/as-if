import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 22 ≤ t < 24: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc22_0a : arcOk 22 skip22 0 false ⟨25735, 1, 6, 7, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc22_0b : arcOk 22 skip22 0 true ⟨25736, 25735, 8, 5, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc22_1a : arcOk 22 skip22 1 false ⟨25736, 25735, 8, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc22_1b : arcOk 22 skip22 1 true ⟨25736, 25735, 8, 5, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc22_2a : arcOk 22 skip22 2 false ⟨25736, 25735, 8, 5, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc22_2b : arcOk 22 skip22 2 true ⟨25736, 25735, 8, 5, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc22_3a : arcOk 22 skip22 3 false ⟨25736, 25735, 8, 5, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc22_3b : arcOk 22 skip22 3 true ⟨25736, 77207, 8, 4, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc22_4a : arcOk 22 skip22 4 false ⟨25736, 77207, 8, 4, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc22_4b : arcOk 22 skip22 4 true ⟨231623, 25736, 4, 7, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc22_5a : arcOk 22 skip22 5 false ⟨128679, 25736, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc22_5b : arcOk 22 skip22 5 true ⟨283095, 25736, 4, 6, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc22_6a : arcOk 22 skip22 6 false ⟨231623, 25736, 4, 7, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc22_6b : arcOk 22 skip22 6 true ⟨308831, 25736, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc22_7a : arcOk 22 skip22 7 false ⟨334567, 25736, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc22_7b : arcOk 22 skip22 7 true ⟨334567, 25736, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc22_8a : arcOk 22 skip22 8 false ⟨334567, 25736, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc22_8b : arcOk 22 skip22 8 true ⟨334567, 25736, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc22_9a : arcOk 22 skip22 9 false ⟨334567, 25736, 3, 4, 3, 2, 11, 68⟩ = true := by decide +kernel
theorem arc22_9b : arcOk 22 skip22 9 true ⟨334567, 360303, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc22_10a : arcOk 22 skip22 10 false ⟨360303, 334567, 4, 3, 3, 2, 12, 67⟩ = true := by decide +kernel
theorem arc22_10b : arcOk 22 skip22 10 true ⟨694870, 360303, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc22_11a : arcOk 22 skip22 11 false ⟨694870, 360303, 3, 3, 3, 2, 13, 68⟩ = true := by decide +kernel
theorem arc22_11b : arcOk 22 skip22 11 true ⟨1055173, 360303, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc22_12a : arcOk 22 skip22 12 false ⟨1055173, 360303, 2, 3, 3, 2, 14, 69⟩ = true := by decide +kernel
theorem arc22_12b : arcOk 22 skip22 12 true ⟨1055173, 360303, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc22_13a : arcOk 22 skip22 13 false ⟨360303, 1055173, 2, 1, 3, 2, 15, 70⟩ = true := by decide +kernel
theorem arc22_13b : arcOk 22 skip22 13 true ⟨1055173, 1415476, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail22a : tailOk 22 skip22 false 25736 25735 = true := by decide +kernel
theorem tail22b : tailOk 22 skip22 true 25736 25735 = true := by decide +kernel
theorem swept22 : Swept 22 skip22 := ⟨⟨_, (.cons arc22_0a arc22_0b (.cons arc22_1a arc22_1b (.cons arc22_2a arc22_2b (.cons arc22_3a arc22_3b (.cons
  arc22_4a arc22_4b (.cons arc22_5a arc22_5b (.cons arc22_6a arc22_6b (.cons arc22_7a arc22_7b (.cons arc22_8a arc22_8b (.cons arc22_9a arc22_9b
  (.cons arc22_10a arc22_10b (.cons arc22_11a arc22_11b (.cons arc22_12a arc22_12b (.cons arc22_13a arc22_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail22a⟩, ⟨_, _, tail22b⟩⟩

theorem arc23_0a : arcOk 23 skip23 0 false ⟨12868, 12867, 9, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc23_0b : arcOk 23 skip23 0 true ⟨12868, 12867, 9, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc23_1a : arcOk 23 skip23 1 false ⟨12868, 12867, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc23_1b : arcOk 23 skip23 1 true ⟨12868, 64339, 9, 4, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc23_2a : arcOk 23 skip23 2 false ⟨12868, 12867, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc23_2b : arcOk 23 skip23 2 true ⟨12868, 64339, 9, 4, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc23_3a : arcOk 23 skip23 3 false ⟨12868, 12867, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc23_3b : arcOk 23 skip23 3 true ⟨218755, 12868, 4, 8, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc23_4a : arcOk 23 skip23 4 false ⟨218755, 12868, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc23_4b : arcOk 23 skip23 4 true ⟨321699, 12868, 4, 7, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc23_5a : arcOk 23 skip23 5 false ⟨321699, 12868, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc23_5b : arcOk 23 skip23 5 true ⟨321699, 12868, 4, 7, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc23_6a : arcOk 23 skip23 6 false ⟨347435, 12868, 4, 7, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc23_6b : arcOk 23 skip23 6 true ⟨347435, 12868, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc23_7a : arcOk 23 skip23 7 false ⟨347435, 12868, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc23_7b : arcOk 23 skip23 7 true ⟨347435, 12868, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc23_8a : arcOk 23 skip23 8 false ⟨347435, 12868, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc23_8b : arcOk 23 skip23 8 true ⟨347435, 12868, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc23_9a : arcOk 23 skip23 9 false ⟨347435, 12868, 4, 4, 3, 2, 11, 68⟩ = true := by decide +kernel
theorem arc23_9b : arcOk 23 skip23 9 true ⟨347435, 360303, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc23_10a : arcOk 23 skip23 10 false ⟨347435, 360303, 4, 3, 3, 2, 12, 68⟩ = true := by decide +kernel
theorem arc23_10b : arcOk 23 skip23 10 true ⟨707738, 347435, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc23_11a : arcOk 23 skip23 11 false ⟨707738, 347435, 3, 3, 3, 2, 13, 69⟩ = true := by decide +kernel
theorem arc23_11b : arcOk 23 skip23 11 true ⟨707738, 347435, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc23_12a : arcOk 23 skip23 12 false ⟨707738, 347435, 3, 2, 3, 2, 14, 70⟩ = true := by decide +kernel
theorem arc23_12b : arcOk 23 skip23 12 true ⟨1762911, 707738, 2, 2, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc23_13a : arcOk 23 skip23 13 false ⟨1762911, 707738, 2, 2, 3, 2, 16, 71⟩ = true := by decide +kernel
theorem arc23_13b : arcOk 23 skip23 13 true ⟨1762911, 707738, 2, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail23a : tailOk 23 skip23 false 12868 12867 = true := by decide +kernel
theorem tail23b : tailOk 23 skip23 true 12868 12867 = true := by decide +kernel
theorem swept23 : Swept 23 skip23 := ⟨⟨_, (.cons arc23_0a arc23_0b (.cons arc23_1a arc23_1b (.cons arc23_2a arc23_2b (.cons arc23_3a arc23_3b (.cons
  arc23_4a arc23_4b (.cons arc23_5a arc23_5b (.cons arc23_6a arc23_6b (.cons arc23_7a arc23_7b (.cons arc23_8a arc23_8b (.cons arc23_9a arc23_9b
  (.cons arc23_10a arc23_10b (.cons arc23_11a arc23_11b (.cons arc23_12a arc23_12b (.cons arc23_13a arc23_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail23a⟩, ⟨_, _, tail23b⟩⟩

theorem sweeps37 : ∀ t, 22 ≤ t → t < 24 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 22 ∨ t = 23 := by omega
  rcases h with rfl | rfl
  · exact swept22
  · exact swept23

end AsIf.Tanf
