import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 40 ≤ t < 42: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc40_0a : arcOk 40 skip40 0 false ⟨42347, 16260, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc40_0b : arcOk 40 skip40 0 true ⟨42347, 16260, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc40_1a : arcOk 40 skip40 1 false ⟨16260, 26087, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc40_1b : arcOk 40 skip40 1 true ⟨42347, 16260, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc40_2a : arcOk 40 skip40 2 false ⟨42347, 16260, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc40_2b : arcOk 40 skip40 2 true ⟨42347, 16260, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc40_3a : arcOk 40 skip40 3 false ⟨42347, 16260, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc40_3b : arcOk 40 skip40 3 true ⟨100954, 42347, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc40_4a : arcOk 40 skip40 4 false ⟨100954, 42347, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc40_4b : arcOk 40 skip40 4 true ⟨100954, 42347, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc40_5a : arcOk 40 skip40 5 false ⟨100954, 42347, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc40_5b : arcOk 40 skip40 5 true ⟨143301, 100954, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc40_6a : arcOk 40 skip40 6 false ⟨100954, 42347, 5, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc40_6b : arcOk 40 skip40 6 true ⟨143301, 100954, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc40_7a : arcOk 40 skip40 7 false ⟨143301, 100954, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc40_7b : arcOk 40 skip40 7 true ⟨143301, 100954, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc40_8a : arcOk 40 skip40 8 false ⟨143301, 100954, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc40_8b : arcOk 40 skip40 8 true ⟨143301, 100954, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc40_9a : arcOk 40 skip40 9 false ⟨143301, 244255, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc40_9b : arcOk 40 skip40 9 true ⟨143301, 674158, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc40_10a : arcOk 40 skip40 10 false ⟨960760, 143301, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc40_10b : arcOk 40 skip40 10 true ⟨1104061, 143301, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc40_11a : arcOk 40 skip40 11 false ⟨1104061, 143301, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc40_11b : arcOk 40 skip40 11 true ⟨1247362, 143301, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc40_12a : arcOk 40 skip40 12 false ⟨1247362, 143301, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc40_12b : arcOk 40 skip40 12 true ⟨1247362, 143301, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc40_13a : arcOk 40 skip40 13 false ⟨1247362, 143301, 1, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc40_13b : arcOk 40 skip40 13 true ⟨1247362, 1390663, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail40a : tailOk 40 skip40 false 143301 100954 = true := by decide +kernel
theorem tail40b : tailOk 40 skip40 true 143301 100954 = true := by decide +kernel
theorem swept40 : Swept 40 skip40 := ⟨⟨_, (.cons arc40_0a arc40_0b (.cons arc40_1a arc40_1b (.cons arc40_2a arc40_2b (.cons arc40_3a arc40_3b (.cons
  arc40_4a arc40_4b (.cons arc40_5a arc40_5b (.cons arc40_6a arc40_6b (.cons arc40_7a arc40_7b (.cons arc40_8a arc40_8b (.cons arc40_9a arc40_9b
  (.cons arc40_10a arc40_10b (.cons arc40_11a arc40_11b (.cons arc40_12a arc40_12b (.cons arc40_13a arc40_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail40a⟩, ⟨_, _, tail40b⟩⟩

theorem arc41_0a : arcOk 41 skip41 0 false ⟨42347, 8130, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc41_0b : arcOk 41 skip41 0 true ⟨42347, 8130, 7, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc41_1a : arcOk 41 skip41 1 false ⟨42347, 8130, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc41_1b : arcOk 41 skip41 1 true ⟨42347, 8130, 7, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc41_2a : arcOk 41 skip41 2 false ⟨34217, 8130, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc41_2b : arcOk 41 skip41 2 true ⟨42347, 8130, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc41_3a : arcOk 41 skip41 3 false ⟨42347, 8130, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc41_3b : arcOk 41 skip41 3 true ⟨92824, 50477, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc41_4a : arcOk 41 skip41 4 false ⟨92824, 50477, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc41_4b : arcOk 41 skip41 4 true ⟨143301, 50477, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc41_5a : arcOk 41 skip41 5 false ⟨92824, 50477, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc41_5b : arcOk 41 skip41 5 true ⟨143301, 50477, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc41_6a : arcOk 41 skip41 6 false ⟨143301, 50477, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc41_6b : arcOk 41 skip41 6 true ⟨143301, 50477, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc41_7a : arcOk 41 skip41 7 false ⟨143301, 50477, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc41_7b : arcOk 41 skip41 7 true ⟨143301, 50477, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc41_8a : arcOk 41 skip41 8 false ⟨143301, 193778, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc41_8b : arcOk 41 skip41 8 true ⟨143301, 337079, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc41_9a : arcOk 41 skip41 9 false ⟨480380, 143301, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc41_9b : arcOk 41 skip41 9 true ⟨623681, 143301, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc41_10a : arcOk 41 skip41 10 false ⟨623681, 143301, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc41_10b : arcOk 41 skip41 10 true ⟨623681, 143301, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc41_11a : arcOk 41 skip41 11 false ⟨623681, 143301, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc41_11b : arcOk 41 skip41 11 true ⟨623681, 143301, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc41_12a : arcOk 41 skip41 12 false ⟨623681, 766982, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc41_12b : arcOk 41 skip41 12 true ⟨2014344, 623681, 2, 2, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc41_13a : arcOk 41 skip41 13 false ⟨1390663, 623681, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc41_13b : arcOk 41 skip41 13 true ⟨2014344, 623681, 2, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail41a : tailOk 41 skip41 false 143301 50477 = true := by decide +kernel
theorem tail41b : tailOk 41 skip41 true 143301 50477 = true := by decide +kernel
theorem swept41 : Swept 41 skip41 := ⟨⟨_, (.cons arc41_0a arc41_0b (.cons arc41_1a arc41_1b (.cons arc41_2a arc41_2b (.cons arc41_3a arc41_3b (.cons
  arc41_4a arc41_4b (.cons arc41_5a arc41_5b (.cons arc41_6a arc41_6b (.cons arc41_7a arc41_7b (.cons arc41_8a arc41_8b (.cons arc41_9a arc41_9b
  (.cons arc41_10a arc41_10b (.cons arc41_11a arc41_11b (.cons arc41_12a arc41_12b (.cons arc41_13a arc41_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail41a⟩, ⟨_, _, tail41b⟩⟩

theorem sweeps11 : ∀ t, 40 ≤ t → t < 42 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 40 ∨ t = 41 := by omega
  rcases h with rfl | rfl
  · exact swept40
  · exact swept41

end AsIf.Tanf
