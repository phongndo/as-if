import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 112 ≤ t < 114: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc112_0a : arcOk 112 skip112 0 false ⟨19216, 10363, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc112_0b : arcOk 112 skip112 0 true ⟨19216, 10363, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc112_1a : arcOk 112 skip112 1 false ⟨19216, 10363, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc112_1b : arcOk 112 skip112 1 true ⟨19216, 10363, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc112_2a : arcOk 112 skip112 2 false ⟨19216, 10363, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc112_2b : arcOk 112 skip112 2 true ⟨87227, 19216, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc112_3a : arcOk 112 skip112 3 false ⟨87227, 19216, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc112_3b : arcOk 112 skip112 3 true ⟨87227, 19216, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc112_4a : arcOk 112 skip112 4 false ⟨87227, 19216, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc112_4b : arcOk 112 skip112 4 true ⟨87227, 19216, 6, 6, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc112_5a : arcOk 112 skip112 5 false ⟨87227, 19216, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc112_5b : arcOk 112 skip112 5 true ⟨106443, 87227, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc112_6a : arcOk 112 skip112 6 false ⟨87227, 106443, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc112_6b : arcOk 112 skip112 6 true ⟨106443, 87227, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc112_7a : arcOk 112 skip112 7 false ⟨106443, 87227, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc112_7b : arcOk 112 skip112 7 true ⟨512999, 106443, 4, 5, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc112_8a : arcOk 112 skip112 8 false ⟨300113, 106443, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc112_8b : arcOk 112 skip112 8 true ⟨512999, 106443, 4, 5, 11, 11, 11, 72⟩ = true := by decide +kernel
theorem arc112_9a : arcOk 112 skip112 9 false ⟨512999, 106443, 4, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc112_9b : arcOk 112 skip112 9 true ⟨512999, 106443, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc112_10a : arcOk 112 skip112 10 false ⟨512999, 106443, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc112_10b : arcOk 112 skip112 10 true ⟨619442, 512999, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc112_11a : arcOk 112 skip112 11 false ⟨619442, 512999, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc112_11b : arcOk 112 skip112 11 true ⟨1132441, 512999, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc112_12a : arcOk 112 skip112 12 false ⟨1132441, 512999, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc112_12b : arcOk 112 skip112 12 true ⟨1132441, 512999, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc112_13a : arcOk 112 skip112 13 false ⟨1132441, 512999, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc112_13b : arcOk 112 skip112 13 true ⟨1132441, 512999, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail112a : tailOk 112 skip112 false 106443 87227 = true := by decide +kernel
theorem tail112b : tailOk 112 skip112 true 106443 87227 = true := by decide +kernel
theorem swept112 : Swept 112 skip112 := ⟨⟨_, (.cons arc112_0a arc112_0b (.cons arc112_1a arc112_1b (.cons arc112_2a arc112_2b (.cons arc112_3a
  arc112_3b (.cons arc112_4a arc112_4b (.cons arc112_5a arc112_5b (.cons arc112_6a arc112_6b (.cons arc112_7a arc112_7b (.cons arc112_8a arc112_8b
  (.cons arc112_9a arc112_9b (.cons arc112_10a arc112_10b (.cons arc112_11a arc112_11b (.cons arc112_12a arc112_12b (.cons arc112_13a arc112_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail112a⟩, ⟨_, _, tail112b⟩⟩

theorem arc113_0a : arcOk 113 skip113 0 false ⟨9608, 755, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc113_0b : arcOk 113 skip113 0 true ⟨9608, 755, 8, 6, 10, 9, 4, 69⟩ = true := by decide +kernel
theorem arc113_1a : arcOk 113 skip113 1 false ⟨9608, 29579, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc113_1b : arcOk 113 skip113 1 true ⟨87227, 9608, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc113_2a : arcOk 113 skip113 2 false ⟨9608, 29579, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc113_2b : arcOk 113 skip113 2 true ⟨96835, 9608, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc113_3a : arcOk 113 skip113 3 false ⟨96835, 9608, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc113_3b : arcOk 113 skip113 3 true ⟨96835, 9608, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc113_4a : arcOk 113 skip113 4 false ⟨96835, 9608, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc113_4b : arcOk 113 skip113 4 true ⟨96835, 9608, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc113_5a : arcOk 113 skip113 5 false ⟨96835, 9608, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc113_5b : arcOk 113 skip113 5 true ⟨96835, 106443, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc113_6a : arcOk 113 skip113 6 false ⟨96835, 106443, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc113_6b : arcOk 113 skip113 6 true ⟨203278, 106443, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc113_7a : arcOk 113 skip113 7 false ⟨203278, 106443, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc113_7b : arcOk 113 skip113 7 true ⟨203278, 106443, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc113_8a : arcOk 113 skip113 8 false ⟨203278, 106443, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc113_8b : arcOk 113 skip113 8 true ⟨309721, 203278, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc113_9a : arcOk 113 skip113 9 false ⟨309721, 203278, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc113_9b : arcOk 113 skip113 9 true ⟨309721, 203278, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc113_10a : arcOk 113 skip113 10 false ⟨309721, 203278, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc113_10b : arcOk 113 skip113 10 true ⟨822720, 309721, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc113_11a : arcOk 113 skip113 11 false ⟨822720, 309721, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc113_11b : arcOk 113 skip113 11 true ⟨1132441, 822720, 2, 2, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc113_12a : arcOk 113 skip113 12 false ⟨822720, 309721, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc113_12b : arcOk 113 skip113 12 true ⟨1132441, 822720, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc113_13a : arcOk 113 skip113 13 false ⟨1132441, 822720, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc113_13b : arcOk 113 skip113 13 true ⟨1132441, 822720, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail113a : tailOk 113 skip113 false 309721 203278 = true := by decide +kernel
theorem tail113b : tailOk 113 skip113 true 309721 203278 = true := by decide +kernel
theorem swept113 : Swept 113 skip113 := ⟨⟨_, (.cons arc113_0a arc113_0b (.cons arc113_1a arc113_1b (.cons arc113_2a arc113_2b (.cons arc113_3a
  arc113_3b (.cons arc113_4a arc113_4b (.cons arc113_5a arc113_5b (.cons arc113_6a arc113_6b (.cons arc113_7a arc113_7b (.cons arc113_8a arc113_8b
  (.cons arc113_9a arc113_9b (.cons arc113_10a arc113_10b (.cons arc113_11a arc113_11b (.cons arc113_12a arc113_12b (.cons arc113_13a arc113_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail113a⟩, ⟨_, _, tail113b⟩⟩

theorem sweeps29 : ∀ t, 112 ≤ t → t < 114 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 112 ∨ t = 113 := by omega
  rcases h with rfl | rfl
  · exact swept112
  · exact swept113

end AsIf.Tanf
