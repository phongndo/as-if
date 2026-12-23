import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 134 ≤ t < 136: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc134_0a : arcOk 134 skip134 0 false ⟨34231, 3196, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc134_0b : arcOk 134 skip134 0 true ⟨34231, 3196, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc134_1a : arcOk 134 skip134 1 false ⟨34231, 3196, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc134_1b : arcOk 134 skip134 1 true ⟨34231, 3196, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc134_2a : arcOk 134 skip134 2 false ⟨34231, 3196, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc134_2b : arcOk 134 skip134 2 true ⟨37427, 34231, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc134_3a : arcOk 134 skip134 3 false ⟨34231, 3196, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc134_3b : arcOk 134 skip134 3 true ⟨71658, 37427, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc134_4a : arcOk 134 skip134 4 false ⟨71658, 37427, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc134_4b : arcOk 134 skip134 4 true ⟨71658, 37427, 6, 6, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc134_5a : arcOk 134 skip134 5 false ⟨71658, 37427, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc134_5b : arcOk 134 skip134 5 true ⟨109085, 71658, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc134_6a : arcOk 134 skip134 6 false ⟨71658, 109085, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc134_6b : arcOk 134 skip134 6 true ⟨109085, 71658, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc134_7a : arcOk 134 skip134 7 false ⟨180743, 109085, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc134_7b : arcOk 134 skip134 7 true ⟨289828, 109085, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc134_8a : arcOk 134 skip134 8 false ⟨289828, 109085, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc134_8b : arcOk 134 skip134 8 true ⟨289828, 109085, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc134_9a : arcOk 134 skip134 9 false ⟨289828, 109085, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc134_9b : arcOk 134 skip134 9 true ⟨289828, 398913, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc134_10a : arcOk 134 skip134 10 false ⟨289828, 398913, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc134_10b : arcOk 134 skip134 10 true ⟨688741, 398913, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc134_11a : arcOk 134 skip134 11 false ⟨688741, 398913, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc134_11b : arcOk 134 skip134 11 true ⟨688741, 398913, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc134_12a : arcOk 134 skip134 12 false ⟨688741, 398913, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc134_12b : arcOk 134 skip134 12 true ⟨688741, 1087654, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc134_13a : arcOk 134 skip134 13 false ⟨1776395, 688741, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc134_13b : arcOk 134 skip134 13 true ⟨2465136, 688741, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail134a : tailOk 134 skip134 false 109085 71658 = true := by decide +kernel
theorem tail134b : tailOk 134 skip134 true 109085 71658 = true := by decide +kernel
theorem swept134 : Swept 134 skip134 := ⟨⟨_, (.cons arc134_0a arc134_0b (.cons arc134_1a arc134_1b (.cons arc134_2a arc134_2b (.cons arc134_3a
  arc134_3b (.cons arc134_4a arc134_4b (.cons arc134_5a arc134_5b (.cons arc134_6a arc134_6b (.cons arc134_7a arc134_7b (.cons arc134_8a arc134_8b
  (.cons arc134_9a arc134_9b (.cons arc134_10a arc134_10b (.cons arc134_11a arc134_11b (.cons arc134_12a arc134_12b (.cons arc134_13a arc134_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail134a⟩, ⟨_, _, tail134b⟩⟩

theorem arc135_0a : arcOk 135 skip135 0 false ⟨35829, 1598, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc135_0b : arcOk 135 skip135 0 true ⟨35829, 1598, 7, 7, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc135_1a : arcOk 135 skip135 1 false ⟨35829, 1598, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc135_1b : arcOk 135 skip135 1 true ⟨35829, 1598, 7, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc135_2a : arcOk 135 skip135 2 false ⟨35829, 1598, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc135_2b : arcOk 135 skip135 2 true ⟨35829, 1598, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc135_3a : arcOk 135 skip135 3 false ⟨35829, 1598, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc135_3b : arcOk 135 skip135 3 true ⟨35829, 1598, 6, 6, 12, 11, 6, 71⟩ = true := by decide +kernel
theorem arc135_4a : arcOk 135 skip135 4 false ⟨109085, 35829, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc135_4b : arcOk 135 skip135 4 true ⟨109085, 35829, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc135_5a : arcOk 135 skip135 5 false ⟨109085, 35829, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc135_5b : arcOk 135 skip135 5 true ⟨109085, 35829, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc135_6a : arcOk 135 skip135 6 false ⟨109085, 35829, 5, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc135_6b : arcOk 135 skip135 6 true ⟨144914, 109085, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc135_7a : arcOk 135 skip135 7 false ⟨144914, 109085, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc135_7b : arcOk 135 skip135 7 true ⟨144914, 109085, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc135_8a : arcOk 135 skip135 8 false ⟨144914, 109085, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc135_8b : arcOk 135 skip135 8 true ⟨398913, 144914, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc135_9a : arcOk 135 skip135 9 false ⟨398913, 144914, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc135_9b : arcOk 135 skip135 9 true ⟨543827, 144914, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc135_10a : arcOk 135 skip135 10 false ⟨543827, 144914, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc135_10b : arcOk 135 skip135 10 true ⟨688741, 543827, 3, 2, 7, 7, 14, 77⟩ = true := by decide +kernel
theorem arc135_11a : arcOk 135 skip135 11 false ⟨144914, 543827, 3, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc135_11b : arcOk 135 skip135 11 true ⟨688741, 543827, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc135_12a : arcOk 135 skip135 12 false ⟨688741, 543827, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc135_12b : arcOk 135 skip135 12 true ⟨1232568, 688741, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc135_13a : arcOk 135 skip135 13 false ⟨1232568, 688741, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc135_13b : arcOk 135 skip135 13 true ⟨1232568, 688741, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail135a : tailOk 135 skip135 false 144914 109085 = true := by decide +kernel
theorem tail135b : tailOk 135 skip135 true 144914 109085 = true := by decide +kernel
theorem swept135 : Swept 135 skip135 := ⟨⟨_, (.cons arc135_0a arc135_0b (.cons arc135_1a arc135_1b (.cons arc135_2a arc135_2b (.cons arc135_3a
  arc135_3b (.cons arc135_4a arc135_4b (.cons arc135_5a arc135_5b (.cons arc135_6a arc135_6b (.cons arc135_7a arc135_7b (.cons arc135_8a arc135_8b
  (.cons arc135_9a arc135_9b (.cons arc135_10a arc135_10b (.cons arc135_11a arc135_11b (.cons arc135_12a arc135_12b (.cons arc135_13a arc135_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail135a⟩, ⟨_, _, tail135b⟩⟩

theorem sweeps45 : ∀ t, 134 ≤ t → t < 136 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 134 ∨ t = 135 := by omega
  rcases h with rfl | rfl
  · exact swept134
  · exact swept135

end AsIf.Tanf
