import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 114 ≤ t < 116: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc114_0a : arcOk 114 skip114 0 false ⟨96835, 4804, 6, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc114_0b : arcOk 114 skip114 0 true ⟨96835, 4804, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc114_1a : arcOk 114 skip114 1 false ⟨77619, 4804, 5, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc114_1b : arcOk 114 skip114 1 true ⟨96835, 4804, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc114_2a : arcOk 114 skip114 2 false ⟨77619, 4804, 5, 8, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc114_2b : arcOk 114 skip114 2 true ⟨96835, 4804, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc114_3a : arcOk 114 skip114 3 false ⟨101639, 4804, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc114_3b : arcOk 114 skip114 3 true ⟨101639, 4804, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc114_4a : arcOk 114 skip114 4 false ⟨101639, 4804, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc114_4b : arcOk 114 skip114 4 true ⟨101639, 4804, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc114_5a : arcOk 114 skip114 5 false ⟨101639, 4804, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc114_5b : arcOk 114 skip114 5 true ⟨101639, 4804, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc114_6a : arcOk 114 skip114 6 false ⟨101639, 4804, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc114_6b : arcOk 114 skip114 6 true ⟨101639, 106443, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc114_7a : arcOk 114 skip114 7 false ⟨101639, 106443, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc114_7b : arcOk 114 skip114 7 true ⟨309721, 101639, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc114_8a : arcOk 114 skip114 8 false ⟨309721, 101639, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc114_8b : arcOk 114 skip114 8 true ⟨309721, 101639, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc114_9a : arcOk 114 skip114 9 false ⟨309721, 101639, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc114_9b : arcOk 114 skip114 9 true ⟨309721, 411360, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc114_10a : arcOk 114 skip114 10 false ⟨309721, 411360, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc114_10b : arcOk 114 skip114 10 true ⟨721081, 411360, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc114_11a : arcOk 114 skip114 11 false ⟨721081, 411360, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc114_11b : arcOk 114 skip114 11 true ⟨1132441, 411360, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc114_12a : arcOk 114 skip114 12 false ⟨1132441, 411360, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc114_12b : arcOk 114 skip114 12 true ⟨1132441, 411360, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc114_13a : arcOk 114 skip114 13 false ⟨1132441, 411360, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc114_13b : arcOk 114 skip114 13 true ⟨1132441, 1543801, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail114a : tailOk 114 skip114 false 101639 4804 = true := by decide +kernel
theorem tail114b : tailOk 114 skip114 true 101639 4804 = true := by decide +kernel
theorem swept114 : Swept 114 skip114 := ⟨⟨_, (.cons arc114_0a arc114_0b (.cons arc114_1a arc114_1b (.cons arc114_2a arc114_2b (.cons arc114_3a
  arc114_3b (.cons arc114_4a arc114_4b (.cons arc114_5a arc114_5b (.cons arc114_6a arc114_6b (.cons arc114_7a arc114_7b (.cons arc114_8a arc114_8b
  (.cons arc114_9a arc114_9b (.cons arc114_10a arc114_10b (.cons arc114_11a arc114_11b (.cons arc114_12a arc114_12b (.cons arc114_13a arc114_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail114a⟩, ⟨_, _, tail114b⟩⟩

theorem arc115_0a : arcOk 115 skip115 0 false ⟨96835, 2402, 6, 8, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc115_0b : arcOk 115 skip115 0 true ⟨96835, 2402, 6, 8, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc115_1a : arcOk 115 skip115 1 false ⟨96835, 2402, 5, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc115_1b : arcOk 115 skip115 1 true ⟨99237, 2402, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc115_2a : arcOk 115 skip115 2 false ⟨101639, 2402, 5, 8, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc115_2b : arcOk 115 skip115 2 true ⟨101639, 2402, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc115_3a : arcOk 115 skip115 3 false ⟨101639, 2402, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc115_3b : arcOk 115 skip115 3 true ⟨101639, 2402, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc115_4a : arcOk 115 skip115 4 false ⟨101639, 2402, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc115_4b : arcOk 115 skip115 4 true ⟨101639, 2402, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc115_5a : arcOk 115 skip115 5 false ⟨101639, 2402, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc115_5b : arcOk 115 skip115 5 true ⟨101639, 104041, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc115_6a : arcOk 115 skip115 6 false ⟨101639, 104041, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc115_6b : arcOk 115 skip115 6 true ⟨205680, 104041, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc115_7a : arcOk 115 skip115 7 false ⟨205680, 104041, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc115_7b : arcOk 115 skip115 7 true ⟨205680, 104041, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc115_8a : arcOk 115 skip115 8 false ⟨205680, 104041, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc115_8b : arcOk 115 skip115 8 true ⟨205680, 104041, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc115_9a : arcOk 115 skip115 9 false ⟨205680, 104041, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc115_9b : arcOk 115 skip115 9 true ⟨515401, 205680, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc115_10a : arcOk 115 skip115 10 false ⟨515401, 205680, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc115_10b : arcOk 115 skip115 10 true ⟨926761, 205680, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc115_11a : arcOk 115 skip115 11 false ⟨926761, 205680, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc115_11b : arcOk 115 skip115 11 true ⟨1132441, 205680, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc115_12a : arcOk 115 skip115 12 false ⟨1132441, 205680, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc115_12b : arcOk 115 skip115 12 true ⟨1338121, 1132441, 2, 1, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc115_13a : arcOk 115 skip115 13 false ⟨1132441, 205680, 1, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc115_13b : arcOk 115 skip115 13 true ⟨1338121, 1132441, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail115a : tailOk 115 skip115 false 205680 104041 = true := by decide +kernel
theorem tail115b : tailOk 115 skip115 true 205680 104041 = true := by decide +kernel
theorem swept115 : Swept 115 skip115 := ⟨⟨_, (.cons arc115_0a arc115_0b (.cons arc115_1a arc115_1b (.cons arc115_2a arc115_2b (.cons arc115_3a
  arc115_3b (.cons arc115_4a arc115_4b (.cons arc115_5a arc115_5b (.cons arc115_6a arc115_6b (.cons arc115_7a arc115_7b (.cons arc115_8a arc115_8b
  (.cons arc115_9a arc115_9b (.cons arc115_10a arc115_10b (.cons arc115_11a arc115_11b (.cons arc115_12a arc115_12b (.cons arc115_13a arc115_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail115a⟩, ⟨_, _, tail115b⟩⟩

theorem sweeps43 : ∀ t, 114 ≤ t → t < 116 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 114 ∨ t = 115 := by omega
  rcases h with rfl | rfl
  · exact swept114
  · exact swept115

end AsIf.Tanf
