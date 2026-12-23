import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 100 ≤ t < 104: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc100_0a : arcOk 100 skip100 0 false ⟨18037, 4659, 7, 7, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc100_0b : arcOk 100 skip100 0 true ⟨40733, 18037, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc100_1a : arcOk 100 skip100 1 false ⟨18037, 22696, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc100_1b : arcOk 100 skip100 1 true ⟨40733, 18037, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc100_2a : arcOk 100 skip100 2 false ⟨18037, 22696, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc100_2b : arcOk 100 skip100 2 true ⟨40733, 18037, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc100_3a : arcOk 100 skip100 3 false ⟨40733, 18037, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc100_3b : arcOk 100 skip100 3 true ⟨40733, 58770, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc100_4a : arcOk 100 skip100 4 false ⟨40733, 58770, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc100_4b : arcOk 100 skip100 4 true ⟨140236, 40733, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc100_5a : arcOk 100 skip100 5 false ⟨99503, 40733, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc100_5b : arcOk 100 skip100 5 true ⟨140236, 40733, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc100_6a : arcOk 100 skip100 6 false ⟨140236, 40733, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc100_6b : arcOk 100 skip100 6 true ⟨180969, 40733, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc100_7a : arcOk 100 skip100 7 false ⟨180969, 40733, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc100_7b : arcOk 100 skip100 7 true ⟨180969, 40733, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc100_8a : arcOk 100 skip100 8 false ⟨180969, 40733, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc100_8b : arcOk 100 skip100 8 true ⟨180969, 40733, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc100_9a : arcOk 100 skip100 9 false ⟨180969, 40733, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc100_9b : arcOk 100 skip100 9 true ⟨180969, 402671, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc100_10a : arcOk 100 skip100 10 false ⟨764609, 180969, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc100_10b : arcOk 100 skip100 10 true ⟨945578, 180969, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc100_11a : arcOk 100 skip100 11 false ⟨1126547, 180969, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc100_11b : arcOk 100 skip100 11 true ⟨1307516, 180969, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc100_12a : arcOk 100 skip100 12 false ⟨1307516, 180969, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc100_12b : arcOk 100 skip100 12 true ⟨1307516, 180969, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc100_13a : arcOk 100 skip100 13 false ⟨1307516, 180969, 1, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc100_13b : arcOk 100 skip100 13 true ⟨1307516, 1488485, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail100a : tailOk 100 skip100 false 180969 40733 = true := by decide +kernel
theorem tail100b : tailOk 100 skip100 true 180969 40733 = true := by decide +kernel
theorem swept100 : Swept 100 skip100 := ⟨⟨_, (.cons arc100_0a arc100_0b (.cons arc100_1a arc100_1b (.cons arc100_2a arc100_2b (.cons arc100_3a
  arc100_3b (.cons arc100_4a arc100_4b (.cons arc100_5a arc100_5b (.cons arc100_6a arc100_6b (.cons arc100_7a arc100_7b (.cons arc100_8a arc100_8b
  (.cons arc100_9a arc100_9b (.cons arc100_10a arc100_10b (.cons arc100_11a arc100_11b (.cons arc100_12a arc100_12b (.cons arc100_13a arc100_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail100a⟩, ⟨_, _, tail100b⟩⟩

theorem arc101_0a : arcOk 101 skip101 0 false ⟨29385, 11348, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc101_0b : arcOk 101 skip101 0 true ⟨29385, 11348, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc101_1a : arcOk 101 skip101 1 false ⟨29385, 11348, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc101_1b : arcOk 101 skip101 1 true ⟨40733, 29385, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc101_2a : arcOk 101 skip101 2 false ⟨11348, 29385, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc101_2b : arcOk 101 skip101 2 true ⟨40733, 29385, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc101_3a : arcOk 101 skip101 3 false ⟨11348, 29385, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc101_3b : arcOk 101 skip101 3 true ⟨70118, 40733, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc101_4a : arcOk 101 skip101 4 false ⟨70118, 40733, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc101_4b : arcOk 101 skip101 4 true ⟨70118, 40733, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc101_5a : arcOk 101 skip101 5 false ⟨70118, 40733, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc101_5b : arcOk 101 skip101 5 true ⟨70118, 110851, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc101_6a : arcOk 101 skip101 6 false ⟨70118, 110851, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc101_6b : arcOk 101 skip101 6 true ⟨180969, 110851, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc101_7a : arcOk 101 skip101 7 false ⟨180969, 110851, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc101_7b : arcOk 101 skip101 7 true ⟨180969, 110851, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc101_8a : arcOk 101 skip101 8 false ⟨180969, 110851, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc101_8b : arcOk 101 skip101 8 true ⟨291820, 180969, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc101_9a : arcOk 101 skip101 9 false ⟨180969, 291820, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc101_9b : arcOk 101 skip101 9 true ⟨472789, 180969, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc101_10a : arcOk 101 skip101 10 false ⟨653758, 180969, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc101_10b : arcOk 101 skip101 10 true ⟨653758, 180969, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc101_11a : arcOk 101 skip101 11 false ⟨653758, 180969, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc101_11b : arcOk 101 skip101 11 true ⟨653758, 180969, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc101_12a : arcOk 101 skip101 12 false ⟨653758, 834727, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc101_12b : arcOk 101 skip101 12 true ⟨1488485, 653758, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc101_13a : arcOk 101 skip101 13 false ⟨1488485, 653758, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc101_13b : arcOk 101 skip101 13 true ⟨2142243, 1488485, 1, 1, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail101a : tailOk 101 skip101 false 180969 110851 = true := by decide +kernel
theorem tail101b : tailOk 101 skip101 true 180969 110851 = true := by decide +kernel
theorem swept101 : Swept 101 skip101 := ⟨⟨_, (.cons arc101_0a arc101_0b (.cons arc101_1a arc101_1b (.cons arc101_2a arc101_2b (.cons arc101_3a
  arc101_3b (.cons arc101_4a arc101_4b (.cons arc101_5a arc101_5b (.cons arc101_6a arc101_6b (.cons arc101_7a arc101_7b (.cons arc101_8a arc101_8b
  (.cons arc101_9a arc101_9b (.cons arc101_10a arc101_10b (.cons arc101_11a arc101_11b (.cons arc101_12a arc101_12b (.cons arc101_13a arc101_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail101a⟩, ⟨_, _, tail101b⟩⟩

theorem arc102_0a : arcOk 102 skip102 0 false ⟨35059, 5674, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc102_0b : arcOk 102 skip102 0 true ⟨35059, 5674, 7, 7, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc102_1a : arcOk 102 skip102 1 false ⟨35059, 5674, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc102_1b : arcOk 102 skip102 1 true ⟨35059, 5674, 7, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc102_2a : arcOk 102 skip102 2 false ⟨35059, 5674, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc102_2b : arcOk 102 skip102 2 true ⟨35059, 5674, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc102_3a : arcOk 102 skip102 3 false ⟨5674, 35059, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc102_3b : arcOk 102 skip102 3 true ⟨35059, 5674, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc102_4a : arcOk 102 skip102 4 false ⟨110851, 35059, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc102_4b : arcOk 102 skip102 4 true ⟨145910, 35059, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc102_5a : arcOk 102 skip102 5 false ⟨110851, 35059, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc102_5b : arcOk 102 skip102 5 true ⟨145910, 35059, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc102_6a : arcOk 102 skip102 6 false ⟨145910, 35059, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc102_6b : arcOk 102 skip102 6 true ⟨145910, 35059, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc102_7a : arcOk 102 skip102 7 false ⟨145910, 180969, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc102_7b : arcOk 102 skip102 7 true ⟨145910, 180969, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc102_8a : arcOk 102 skip102 8 false ⟨180969, 145910, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc102_8b : arcOk 102 skip102 8 true ⟨326879, 180969, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc102_9a : arcOk 102 skip102 9 false ⟨326879, 180969, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc102_9b : arcOk 102 skip102 9 true ⟨326879, 180969, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc102_10a : arcOk 102 skip102 10 false ⟨326879, 180969, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc102_10b : arcOk 102 skip102 10 true ⟨326879, 180969, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc102_11a : arcOk 102 skip102 11 false ⟨326879, 507848, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc102_11b : arcOk 102 skip102 11 true ⟨1161606, 326879, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc102_12a : arcOk 102 skip102 12 false ⟨1488485, 326879, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc102_12b : arcOk 102 skip102 12 true ⟨1815364, 326879, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc102_13a : arcOk 102 skip102 13 false ⟨1815364, 326879, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc102_13b : arcOk 102 skip102 13 true ⟨1815364, 326879, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail102a : tailOk 102 skip102 false 326879 180969 = true := by decide +kernel
theorem tail102b : tailOk 102 skip102 true 326879 180969 = true := by decide +kernel
theorem swept102 : Swept 102 skip102 := ⟨⟨_, (.cons arc102_0a arc102_0b (.cons arc102_1a arc102_1b (.cons arc102_2a arc102_2b (.cons arc102_3a
  arc102_3b (.cons arc102_4a arc102_4b (.cons arc102_5a arc102_5b (.cons arc102_6a arc102_6b (.cons arc102_7a arc102_7b (.cons arc102_8a arc102_8b
  (.cons arc102_9a arc102_9b (.cons arc102_10a arc102_10b (.cons arc102_11a arc102_11b (.cons arc102_12a arc102_12b (.cons arc102_13a arc102_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail102a⟩, ⟨_, _, tail102b⟩⟩

theorem arc103_0a : arcOk 103 skip103 0 false ⟨35059, 2837, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc103_0b : arcOk 103 skip103 0 true ⟨35059, 2837, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc103_1a : arcOk 103 skip103 1 false ⟨35059, 2837, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc103_1b : arcOk 103 skip103 1 true ⟨35059, 2837, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc103_2a : arcOk 103 skip103 2 false ⟨35059, 2837, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc103_2b : arcOk 103 skip103 2 true ⟨72955, 35059, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc103_3a : arcOk 103 skip103 3 false ⟨35059, 2837, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc103_3b : arcOk 103 skip103 3 true ⟨72955, 35059, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc103_4a : arcOk 103 skip103 4 false ⟨72955, 35059, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc103_4b : arcOk 103 skip103 4 true ⟨72955, 35059, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc103_5a : arcOk 103 skip103 5 false ⟨72955, 35059, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc103_5b : arcOk 103 skip103 5 true ⟨72955, 35059, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc103_6a : arcOk 103 skip103 6 false ⟨72955, 108014, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc103_6b : arcOk 103 skip103 6 true ⟨180969, 72955, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc103_7a : arcOk 103 skip103 7 false ⟨180969, 72955, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc103_7b : arcOk 103 skip103 7 true ⟨253924, 72955, 4, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc103_8a : arcOk 103 skip103 8 false ⟨253924, 72955, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc103_8b : arcOk 103 skip103 8 true ⟨326879, 253924, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc103_9a : arcOk 103 skip103 9 false ⟨326879, 253924, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc103_9b : arcOk 103 skip103 9 true ⟨326879, 253924, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc103_10a : arcOk 103 skip103 10 false ⟨326879, 253924, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc103_10b : arcOk 103 skip103 10 true ⟨580803, 326879, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc103_11a : arcOk 103 skip103 11 false ⟨907682, 326879, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc103_11b : arcOk 103 skip103 11 true ⟨326879, 907682, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc103_12a : arcOk 103 skip103 12 false ⟨907682, 326879, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc103_12b : arcOk 103 skip103 12 true ⟨907682, 326879, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc103_13a : arcOk 103 skip103 13 false ⟨907682, 326879, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc103_13b : arcOk 103 skip103 13 true ⟨907682, 326879, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail103a : tailOk 103 skip103 false 326879 253924 = true := by decide +kernel
theorem tail103b : tailOk 103 skip103 true 326879 253924 = true := by decide +kernel
theorem swept103 : Swept 103 skip103 := ⟨⟨_, (.cons arc103_0a arc103_0b (.cons arc103_1a arc103_1b (.cons arc103_2a arc103_2b (.cons arc103_3a
  arc103_3b (.cons arc103_4a arc103_4b (.cons arc103_5a arc103_5b (.cons arc103_6a arc103_6b (.cons arc103_7a arc103_7b (.cons arc103_8a arc103_8b
  (.cons arc103_9a arc103_9b (.cons arc103_10a arc103_10b (.cons arc103_11a arc103_11b (.cons arc103_12a arc103_12b (.cons arc103_13a arc103_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail103a⟩, ⟨_, _, tail103b⟩⟩

theorem sweeps26 : ∀ t, 100 ≤ t → t < 104 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 100 ∨ t = 101 ∨ t = 102 ∨ t = 103 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept100
  · exact swept101
  · exact swept102
  · exact swept103

end AsIf.Tanf
