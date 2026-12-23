import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 124 ≤ t < 128: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc124_0a : arcOk 124 skip124 0 false ⟨29363, 12855, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc124_0b : arcOk 124 skip124 0 true ⟨29363, 12855, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc124_1a : arcOk 124 skip124 1 false ⟨12855, 29363, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc124_1b : arcOk 124 skip124 1 true ⟨42218, 29363, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc124_2a : arcOk 124 skip124 2 false ⟨12855, 29363, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc124_2b : arcOk 124 skip124 2 true ⟨42218, 29363, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc124_3a : arcOk 124 skip124 3 false ⟨12855, 29363, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc124_3b : arcOk 124 skip124 3 true ⟨42218, 71581, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc124_4a : arcOk 124 skip124 4 false ⟨42218, 71581, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc124_4b : arcOk 124 skip124 4 true ⟨156017, 42218, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc124_5a : arcOk 124 skip124 5 false ⟨113799, 42218, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc124_5b : arcOk 124 skip124 5 true ⟨156017, 42218, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc124_6a : arcOk 124 skip124 6 false ⟨156017, 42218, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc124_6b : arcOk 124 skip124 6 true ⟨156017, 42218, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc124_7a : arcOk 124 skip124 7 false ⟨156017, 42218, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc124_7b : arcOk 124 skip124 7 true ⟨156017, 198235, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc124_8a : arcOk 124 skip124 8 false ⟨156017, 198235, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc124_8b : arcOk 124 skip124 8 true ⟨354252, 156017, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc124_9a : arcOk 124 skip124 9 false ⟨354252, 156017, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc124_9b : arcOk 124 skip124 9 true ⟨510269, 354252, 4, 3, 8, 8, 13, 72⟩ = true := by decide +kernel
theorem arc124_10a : arcOk 124 skip124 10 false ⟨354252, 510269, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc124_10b : arcOk 124 skip124 10 true ⟨510269, 354252, 4, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc124_11a : arcOk 124 skip124 11 false ⟨354252, 510269, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc124_11b : arcOk 124 skip124 11 true ⟨510269, 354252, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc124_12a : arcOk 124 skip124 12 false ⟨510269, 354252, 4, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc124_12b : arcOk 124 skip124 12 true ⟨3415866, 510269, 1, 3, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc124_13a : arcOk 124 skip124 13 false ⟨1885059, 510269, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc124_13b : arcOk 124 skip124 13 true ⟨3415866, 510269, 1, 3, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail124a : tailOk 124 skip124 false 156017 42218 = true := by decide +kernel
theorem tail124b : tailOk 124 skip124 true 156017 42218 = true := by decide +kernel
theorem swept124 : Swept 124 skip124 := ⟨⟨_, (.cons arc124_0a arc124_0b (.cons arc124_1a arc124_1b (.cons arc124_2a arc124_2b (.cons arc124_3a
  arc124_3b (.cons arc124_4a arc124_4b (.cons arc124_5a arc124_5b (.cons arc124_6a arc124_6b (.cons arc124_7a arc124_7b (.cons arc124_8a arc124_8b
  (.cons arc124_9a arc124_9b (.cons arc124_10a arc124_10b (.cons arc124_11a arc124_11b (.cons arc124_12a arc124_12b (.cons arc124_13a arc124_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail124a⟩, ⟨_, _, tail124b⟩⟩

theorem arc125_0a : arcOk 125 skip125 0 false ⟨21109, 8254, 8, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc125_0b : arcOk 125 skip125 0 true ⟨21109, 8254, 8, 6, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc125_1a : arcOk 125 skip125 1 false ⟨21109, 8254, 8, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc125_1b : arcOk 125 skip125 1 true ⟨21109, 8254, 8, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc125_2a : arcOk 125 skip125 2 false ⟨21109, 8254, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc125_2b : arcOk 125 skip125 2 true ⟨21109, 8254, 7, 5, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc125_3a : arcOk 125 skip125 3 false ⟨21109, 8254, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc125_3b : arcOk 125 skip125 3 true ⟨134908, 21109, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc125_4a : arcOk 125 skip125 4 false ⟨134908, 21109, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc125_4b : arcOk 125 skip125 4 true ⟨156017, 21109, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc125_5a : arcOk 125 skip125 5 false ⟨134908, 21109, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc125_5b : arcOk 125 skip125 5 true ⟨156017, 21109, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc125_6a : arcOk 125 skip125 6 false ⟨156017, 21109, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc125_6b : arcOk 125 skip125 6 true ⟨177126, 156017, 5, 4, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc125_7a : arcOk 125 skip125 7 false ⟨177126, 156017, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc125_7b : arcOk 125 skip125 7 true ⟨177126, 156017, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc125_8a : arcOk 125 skip125 8 false ⟨177126, 156017, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc125_8b : arcOk 125 skip125 8 true ⟨510269, 177126, 4, 4, 8, 8, 12, 72⟩ = true := by decide +kernel
theorem arc125_9a : arcOk 125 skip125 9 false ⟨333143, 177126, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc125_9b : arcOk 125 skip125 9 true ⟨510269, 177126, 4, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc125_10a : arcOk 125 skip125 10 false ⟨177126, 510269, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc125_10b : arcOk 125 skip125 10 true ⟨510269, 177126, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc125_11a : arcOk 125 skip125 11 false ⟨510269, 177126, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc125_11b : arcOk 125 skip125 11 true ⟨1707933, 510269, 2, 3, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc125_12a : arcOk 125 skip125 12 false ⟨1197664, 510269, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc125_12b : arcOk 125 skip125 12 true ⟨1707933, 510269, 2, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc125_13a : arcOk 125 skip125 13 false ⟨1707933, 510269, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc125_13b : arcOk 125 skip125 13 true ⟨1707933, 510269, 2, 1, 10, 10, 16, 74⟩ = true := by decide +kernel
theorem tail125a : tailOk 125 skip125 false 177126 156017 = true := by decide +kernel
theorem tail125b : tailOk 125 skip125 true 177126 156017 = true := by decide +kernel
theorem swept125 : Swept 125 skip125 := ⟨⟨_, (.cons arc125_0a arc125_0b (.cons arc125_1a arc125_1b (.cons arc125_2a arc125_2b (.cons arc125_3a
  arc125_3b (.cons arc125_4a arc125_4b (.cons arc125_5a arc125_5b (.cons arc125_6a arc125_6b (.cons arc125_7a arc125_7b (.cons arc125_8a arc125_8b
  (.cons arc125_9a arc125_9b (.cons arc125_10a arc125_10b (.cons arc125_11a arc125_11b (.cons arc125_12a arc125_12b (.cons arc125_13a arc125_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail125a⟩, ⟨_, _, tail125b⟩⟩

theorem arc126_0a : arcOk 126 skip126 0 false ⟨21109, 4127, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc126_0b : arcOk 126 skip126 0 true ⟨21109, 4127, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc126_1a : arcOk 126 skip126 1 false ⟨21109, 4127, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc126_1b : arcOk 126 skip126 1 true ⟨21109, 4127, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc126_2a : arcOk 126 skip126 2 false ⟨21109, 4127, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc126_2b : arcOk 126 skip126 2 true ⟨67454, 21109, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc126_3a : arcOk 126 skip126 3 false ⟨21109, 4127, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc126_3b : arcOk 126 skip126 3 true ⟨46345, 21109, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc126_4a : arcOk 126 skip126 4 false ⟨67454, 21109, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc126_4b : arcOk 126 skip126 4 true ⟨88563, 67454, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc126_5a : arcOk 126 skip126 5 false ⟨21109, 67454, 6, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc126_5b : arcOk 126 skip126 5 true ⟨88563, 67454, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc126_6a : arcOk 126 skip126 6 false ⟨88563, 67454, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc126_6b : arcOk 126 skip126 6 true ⟨88563, 67454, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc126_7a : arcOk 126 skip126 7 false ⟨88563, 67454, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc126_7b : arcOk 126 skip126 7 true ⟨510269, 88563, 4, 5, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc126_8a : arcOk 126 skip126 8 false ⟨333143, 88563, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc126_8b : arcOk 126 skip126 8 true ⟨510269, 88563, 4, 5, 11, 11, 11, 72⟩ = true := by decide +kernel
theorem arc126_9a : arcOk 126 skip126 9 false ⟨510269, 88563, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc126_9b : arcOk 126 skip126 9 true ⟨510269, 88563, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc126_10a : arcOk 126 skip126 10 false ⟨510269, 88563, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc126_10b : arcOk 126 skip126 10 true ⟨598832, 510269, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc126_11a : arcOk 126 skip126 11 false ⟨598832, 510269, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc126_11b : arcOk 126 skip126 11 true ⟨598832, 510269, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc126_12a : arcOk 126 skip126 12 false ⟨510269, 598832, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc126_12b : arcOk 126 skip126 12 true ⟨1109101, 598832, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc126_13a : arcOk 126 skip126 13 false ⟨1109101, 598832, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc126_13b : arcOk 126 skip126 13 true ⟨1109101, 1707933, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail126a : tailOk 126 skip126 false 88563 67454 = true := by decide +kernel
theorem tail126b : tailOk 126 skip126 true 88563 67454 = true := by decide +kernel
theorem swept126 : Swept 126 skip126 := ⟨⟨_, (.cons arc126_0a arc126_0b (.cons arc126_1a arc126_1b (.cons arc126_2a arc126_2b (.cons arc126_3a
  arc126_3b (.cons arc126_4a arc126_4b (.cons arc126_5a arc126_5b (.cons arc126_6a arc126_6b (.cons arc126_7a arc126_7b (.cons arc126_8a arc126_8b
  (.cons arc126_9a arc126_9b (.cons arc126_10a arc126_10b (.cons arc126_11a arc126_11b (.cons arc126_12a arc126_12b (.cons arc126_13a arc126_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail126a⟩, ⟨_, _, tail126b⟩⟩

theorem arc127_0a : arcOk 127 skip127 0 false ⟨33727, 21109, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc127_0b : arcOk 127 skip127 0 true ⟨33727, 21109, 7, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc127_1a : arcOk 127 skip127 1 false ⟨33727, 21109, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc127_1b : arcOk 127 skip127 1 true ⟨33727, 54836, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc127_2a : arcOk 127 skip127 2 false ⟨21109, 33727, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc127_2b : arcOk 127 skip127 2 true ⟨88563, 33727, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc127_3a : arcOk 127 skip127 3 false ⟨88563, 33727, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc127_3b : arcOk 127 skip127 3 true ⟨88563, 33727, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc127_4a : arcOk 127 skip127 4 false ⟨88563, 33727, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc127_4b : arcOk 127 skip127 4 true ⟨88563, 33727, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc127_5a : arcOk 127 skip127 5 false ⟨88563, 33727, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc127_5b : arcOk 127 skip127 5 true ⟨88563, 33727, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc127_6a : arcOk 127 skip127 6 false ⟨88563, 33727, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc127_6b : arcOk 127 skip127 6 true ⟨210853, 88563, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc127_7a : arcOk 127 skip127 7 false ⟨210853, 88563, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc127_7b : arcOk 127 skip127 7 true ⟨210853, 88563, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc127_8a : arcOk 127 skip127 8 false ⟨210853, 88563, 4, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc127_8b : arcOk 127 skip127 8 true ⟨299416, 210853, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc127_9a : arcOk 127 skip127 9 false ⟨299416, 210853, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc127_9b : arcOk 127 skip127 9 true ⟨299416, 210853, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc127_10a : arcOk 127 skip127 10 false ⟨299416, 210853, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc127_10b : arcOk 127 skip127 10 true ⟨299416, 510269, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc127_11a : arcOk 127 skip127 11 false ⟨809685, 299416, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc127_11b : arcOk 127 skip127 11 true ⟨1109101, 299416, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc127_12a : arcOk 127 skip127 12 false ⟨1109101, 299416, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc127_12b : arcOk 127 skip127 12 true ⟨1408517, 299416, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc127_13a : arcOk 127 skip127 13 false ⟨1408517, 299416, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc127_13b : arcOk 127 skip127 13 true ⟨1408517, 1707933, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail127a : tailOk 127 skip127 false 299416 210853 = true := by decide +kernel
theorem tail127b : tailOk 127 skip127 true 299416 210853 = true := by decide +kernel
theorem swept127 : Swept 127 skip127 := ⟨⟨_, (.cons arc127_0a arc127_0b (.cons arc127_1a arc127_1b (.cons arc127_2a arc127_2b (.cons arc127_3a
  arc127_3b (.cons arc127_4a arc127_4b (.cons arc127_5a arc127_5b (.cons arc127_6a arc127_6b (.cons arc127_7a arc127_7b (.cons arc127_8a arc127_8b
  (.cons arc127_9a arc127_9b (.cons arc127_10a arc127_10b (.cons arc127_11a arc127_11b (.cons arc127_12a arc127_12b (.cons arc127_13a arc127_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail127a⟩, ⟨_, _, tail127b⟩⟩

theorem sweeps32 : ∀ t, 124 ≤ t → t < 128 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 124 ∨ t = 125 ∨ t = 126 ∨ t = 127 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept124
  · exact swept125
  · exact swept126
  · exact swept127

end AsIf.Tanf
