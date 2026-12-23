import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 72 ≤ t < 76: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc72_0a : arcOk 72 skip72 0 false ⟨36917, 8904, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc72_0b : arcOk 72 skip72 0 true ⟨36917, 8904, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc72_1a : arcOk 72 skip72 1 false ⟨36917, 8904, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc72_1b : arcOk 72 skip72 1 true ⟨36917, 8904, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc72_2a : arcOk 72 skip72 2 false ⟨36917, 8904, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc72_2b : arcOk 72 skip72 2 true ⟨36917, 8904, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc72_3a : arcOk 72 skip72 3 false ⟨36917, 8904, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc72_3b : arcOk 72 skip72 3 true ⟨36917, 8904, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc72_4a : arcOk 72 skip72 4 false ⟨36917, 8904, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc72_4b : arcOk 72 skip72 4 true ⟨36917, 8904, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc72_5a : arcOk 72 skip72 5 false ⟨36917, 8904, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc72_5b : arcOk 72 skip72 5 true ⟨36917, 8904, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc72_6a : arcOk 72 skip72 6 false ⟨36917, 8904, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc72_6b : arcOk 72 skip72 6 true ⟨36917, 8904, 7, 3, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc72_7a : arcOk 72 skip72 7 false ⟨36917, 8904, 7, 3, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc72_7b : arcOk 72 skip72 7 true ⟨36917, 230406, 7, 2, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc72_8a : arcOk 72 skip72 8 false ⟨36917, 451908, 7, 2, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc72_8b : arcOk 72 skip72 8 true ⟨1780920, 36917, 2, 6, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc72_9a : arcOk 72 skip72 9 false ⟨1780920, 36917, 2, 6, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc72_9b : arcOk 72 skip72 9 true ⟨2150090, 36917, 1, 6, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc72_10a : arcOk 72 skip72 10 false ⟨2223924, 36917, 1, 6, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc72_10b : arcOk 72 skip72 10 true ⟨2223924, 36917, 1, 5, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc72_11a : arcOk 72 skip72 11 false ⟨2223924, 36917, 1, 5, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc72_11b : arcOk 72 skip72 11 true ⟨2223924, 36917, 1, 4, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc72_12a : arcOk 72 skip72 12 false ⟨2223924, 36917, 1, 4, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc72_12b : arcOk 72 skip72 12 true ⟨2223924, 36917, 1, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc72_13a : arcOk 72 skip72 13 false ⟨2223924, 36917, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc72_13b : arcOk 72 skip72 13 true ⟨2223924, 36917, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail72a : tailOk 72 skip72 false 36917 8904 = true := by decide +kernel
theorem tail72b : tailOk 72 skip72 true 36917 8904 = true := by decide +kernel
theorem swept72 : Swept 72 skip72 := ⟨⟨_, (.cons arc72_0a arc72_0b (.cons arc72_1a arc72_1b (.cons arc72_2a arc72_2b (.cons arc72_3a arc72_3b (.cons
  arc72_4a arc72_4b (.cons arc72_5a arc72_5b (.cons arc72_6a arc72_6b (.cons arc72_7a arc72_7b (.cons arc72_8a arc72_8b (.cons arc72_9a arc72_9b
  (.cons arc72_10a arc72_10b (.cons arc72_11a arc72_11b (.cons arc72_12a arc72_12b (.cons arc72_13a arc72_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail72a⟩, ⟨_, _, tail72b⟩⟩

theorem arc73_0a : arcOk 73 skip73 0 false ⟨36917, 4452, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc73_0b : arcOk 73 skip73 0 true ⟨36917, 4452, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc73_1a : arcOk 73 skip73 1 false ⟨36917, 4452, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc73_1b : arcOk 73 skip73 1 true ⟨36917, 4452, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc73_2a : arcOk 73 skip73 2 false ⟨36917, 4452, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc73_2b : arcOk 73 skip73 2 true ⟨36917, 4452, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc73_3a : arcOk 73 skip73 3 false ⟨36917, 4452, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc73_3b : arcOk 73 skip73 3 true ⟨36917, 4452, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc73_4a : arcOk 73 skip73 4 false ⟨36917, 4452, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc73_4b : arcOk 73 skip73 4 true ⟨36917, 4452, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc73_5a : arcOk 73 skip73 5 false ⟨36917, 4452, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc73_5b : arcOk 73 skip73 5 true ⟨36917, 4452, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc73_6a : arcOk 73 skip73 6 false ⟨36917, 4452, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc73_6b : arcOk 73 skip73 6 true ⟨36917, 115203, 7, 3, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc73_7a : arcOk 73 skip73 7 false ⟨36917, 225954, 7, 3, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc73_7b : arcOk 73 skip73 7 true ⟨1038128, 36917, 3, 6, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc73_8a : arcOk 73 skip73 8 false ⟨1038128, 36917, 3, 6, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc73_8b : arcOk 73 skip73 8 true ⟨1038128, 36917, 3, 6, 11, 11, 11, 72⟩ = true := by decide +kernel
theorem arc73_9a : arcOk 73 skip73 9 false ⟨1038128, 36917, 3, 6, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc73_9b : arcOk 73 skip73 9 true ⟨1111962, 36917, 2, 5, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc73_10a : arcOk 73 skip73 10 false ⟨1111962, 36917, 2, 5, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc73_10b : arcOk 73 skip73 10 true ⟨1111962, 36917, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc73_11a : arcOk 73 skip73 11 false ⟨1111962, 36917, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc73_11b : arcOk 73 skip73 11 true ⟨1111962, 36917, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc73_12a : arcOk 73 skip73 12 false ⟨1111962, 36917, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc73_12b : arcOk 73 skip73 12 true ⟨1111962, 36917, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc73_13a : arcOk 73 skip73 13 false ⟨1111962, 36917, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc73_13b : arcOk 73 skip73 13 true ⟨1111962, 36917, 2, 0, 3, 3, 22, 75⟩ = true := by decide +kernel
theorem tail73a : tailOk 73 skip73 false 36917 4452 = true := by decide +kernel
theorem tail73b : tailOk 73 skip73 true 36917 4452 = true := by decide +kernel
theorem swept73 : Swept 73 skip73 := ⟨⟨_, (.cons arc73_0a arc73_0b (.cons arc73_1a arc73_1b (.cons arc73_2a arc73_2b (.cons arc73_3a arc73_3b (.cons
  arc73_4a arc73_4b (.cons arc73_5a arc73_5b (.cons arc73_6a arc73_6b (.cons arc73_7a arc73_7b (.cons arc73_8a arc73_8b (.cons arc73_9a arc73_9b
  (.cons arc73_10a arc73_10b (.cons arc73_11a arc73_11b (.cons arc73_12a arc73_12b (.cons arc73_13a arc73_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail73a⟩, ⟨_, _, tail73b⟩⟩

theorem arc74_0a : arcOk 74 skip74 0 false ⟨36917, 2226, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc74_0b : arcOk 74 skip74 0 true ⟨36917, 2226, 7, 7, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc74_1a : arcOk 74 skip74 1 false ⟨36917, 2226, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc74_1b : arcOk 74 skip74 1 true ⟨36917, 2226, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc74_2a : arcOk 74 skip74 2 false ⟨36917, 2226, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc74_2b : arcOk 74 skip74 2 true ⟨36917, 2226, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc74_3a : arcOk 74 skip74 3 false ⟨36917, 2226, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc74_3b : arcOk 74 skip74 3 true ⟨36917, 2226, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc74_4a : arcOk 74 skip74 4 false ⟨36917, 2226, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc74_4b : arcOk 74 skip74 4 true ⟨36917, 2226, 7, 5, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc74_5a : arcOk 74 skip74 5 false ⟨36917, 2226, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc74_5b : arcOk 74 skip74 5 true ⟨36917, 76060, 7, 4, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc74_6a : arcOk 74 skip74 6 false ⟨36917, 112977, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc74_6b : arcOk 74 skip74 6 true ⟨519064, 36917, 4, 6, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc74_7a : arcOk 74 skip74 7 false ⟨519064, 36917, 4, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc74_7b : arcOk 74 skip74 7 true ⟨519064, 36917, 4, 6, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc74_8a : arcOk 74 skip74 8 false ⟨519064, 36917, 4, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc74_8b : arcOk 74 skip74 8 true ⟨555981, 36917, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc74_9a : arcOk 74 skip74 9 false ⟨555981, 36917, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc74_9b : arcOk 74 skip74 9 true ⟨555981, 36917, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc74_10a : arcOk 74 skip74 10 false ⟨555981, 36917, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc74_10b : arcOk 74 skip74 10 true ⟨555981, 36917, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc74_11a : arcOk 74 skip74 11 false ⟨555981, 36917, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc74_11b : arcOk 74 skip74 11 true ⟨555981, 36917, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc74_12a : arcOk 74 skip74 12 false ⟨555981, 36917, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc74_12b : arcOk 74 skip74 12 true ⟨555981, 36917, 3, 0, 3, 3, 21, 75⟩ = true := by decide +kernel
theorem arc74_13a : arcOk 74 skip74 13 false ⟨555981, 36917, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc74_13b : arcOk 74 skip74 13 true ⟨555981, 36917, 3, 0, 4, 4, 21, 70⟩ = true := by decide +kernel
theorem tail74a : tailOk 74 skip74 false 36917 2226 = true := by decide +kernel
theorem tail74b : tailOk 74 skip74 true 36917 2226 = true := by decide +kernel
theorem swept74 : Swept 74 skip74 := ⟨⟨_, (.cons arc74_0a arc74_0b (.cons arc74_1a arc74_1b (.cons arc74_2a arc74_2b (.cons arc74_3a arc74_3b (.cons
  arc74_4a arc74_4b (.cons arc74_5a arc74_5b (.cons arc74_6a arc74_6b (.cons arc74_7a arc74_7b (.cons arc74_8a arc74_8b (.cons arc74_9a arc74_9b
  (.cons arc74_10a arc74_10b (.cons arc74_11a arc74_11b (.cons arc74_12a arc74_12b (.cons arc74_13a arc74_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail74a⟩, ⟨_, _, tail74b⟩⟩

theorem arc75_0a : arcOk 75 skip75 0 false ⟨36917, 1113, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc75_0b : arcOk 75 skip75 0 true ⟨36917, 1113, 7, 7, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc75_1a : arcOk 75 skip75 1 false ⟨36917, 1113, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc75_1b : arcOk 75 skip75 1 true ⟨36917, 1113, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc75_2a : arcOk 75 skip75 2 false ⟨36917, 1113, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc75_2b : arcOk 75 skip75 2 true ⟨36917, 1113, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc75_3a : arcOk 75 skip75 3 false ⟨36917, 1113, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc75_3b : arcOk 75 skip75 3 true ⟨36917, 38030, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc75_4a : arcOk 75 skip75 4 false ⟨36917, 38030, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc75_4b : arcOk 75 skip75 4 true ⟨259532, 36917, 5, 6, 7, 7, 9, 69⟩ = true := by decide +kernel
theorem arc75_5a : arcOk 75 skip75 5 false ⟨36917, 74947, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc75_5b : arcOk 75 skip75 5 true ⟨259532, 36917, 5, 6, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc75_6a : arcOk 75 skip75 6 false ⟨185698, 36917, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc75_6b : arcOk 75 skip75 6 true ⟨259532, 36917, 5, 6, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc75_7a : arcOk 75 skip75 7 false ⟨259532, 36917, 5, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc75_7b : arcOk 75 skip75 7 true ⟨259532, 36917, 4, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc75_8a : arcOk 75 skip75 8 false ⟨259532, 36917, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc75_8b : arcOk 75 skip75 8 true ⟨296449, 259532, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc75_9a : arcOk 75 skip75 9 false ⟨296449, 259532, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc75_9b : arcOk 75 skip75 9 true ⟨555981, 296449, 3, 3, 8, 8, 13, 72⟩ = true := by decide +kernel
theorem arc75_10a : arcOk 75 skip75 10 false ⟨296449, 259532, 3, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc75_10b : arcOk 75 skip75 10 true ⟨555981, 296449, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc75_11a : arcOk 75 skip75 11 false ⟨555981, 296449, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc75_11b : arcOk 75 skip75 11 true ⟨555981, 296449, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc75_12a : arcOk 75 skip75 12 false ⟨555981, 296449, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc75_12b : arcOk 75 skip75 12 true ⟨555981, 296449, 3, 0, 4, 4, 20, 70⟩ = true := by decide +kernel
theorem arc75_13a : arcOk 75 skip75 13 false ⟨555981, 296449, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc75_13b : arcOk 75 skip75 13 true ⟨555981, 296449, 3, 0, 4, 4, 20, 75⟩ = true := by decide +kernel
theorem tail75a : tailOk 75 skip75 false 259532 36917 = true := by decide +kernel
theorem tail75b : tailOk 75 skip75 true 259532 36917 = true := by decide +kernel
theorem swept75 : Swept 75 skip75 := ⟨⟨_, (.cons arc75_0a arc75_0b (.cons arc75_1a arc75_1b (.cons arc75_2a arc75_2b (.cons arc75_3a arc75_3b (.cons
  arc75_4a arc75_4b (.cons arc75_5a arc75_5b (.cons arc75_6a arc75_6b (.cons arc75_7a arc75_7b (.cons arc75_8a arc75_8b (.cons arc75_9a arc75_9b
  (.cons arc75_10a arc75_10b (.cons arc75_11a arc75_11b (.cons arc75_12a arc75_12b (.cons arc75_13a arc75_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail75a⟩, ⟨_, _, tail75b⟩⟩

theorem sweeps19 : ∀ t, 72 ≤ t → t < 76 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 72 ∨ t = 73 ∨ t = 74 ∨ t = 75 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept72
  · exact swept73
  · exact swept74
  · exact swept75

end AsIf.Tanf
