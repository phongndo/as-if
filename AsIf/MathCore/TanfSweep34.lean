import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 132 ≤ t < 134: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc132_0a : arcOk 132 skip132 0 false ⟨24643, 12784, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc132_0b : arcOk 132 skip132 0 true ⟨24643, 12784, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc132_1a : arcOk 132 skip132 1 false ⟨24643, 12784, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc132_1b : arcOk 132 skip132 1 true ⟨37427, 24643, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc132_2a : arcOk 132 skip132 2 false ⟨24643, 12784, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc132_2b : arcOk 132 skip132 2 true ⟨37427, 24643, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc132_3a : arcOk 132 skip132 3 false ⟨37427, 24643, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc132_3b : arcOk 132 skip132 3 true ⟨37427, 24643, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc132_4a : arcOk 132 skip132 4 false ⟨37427, 24643, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc132_4b : arcOk 132 skip132 4 true ⟨37427, 24643, 7, 5, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc132_5a : arcOk 132 skip132 5 false ⟨37427, 24643, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc132_5b : arcOk 132 skip132 5 true ⟨37427, 136924, 7, 4, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc132_6a : arcOk 132 skip132 6 false ⟨37427, 174351, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc132_6b : arcOk 132 skip132 6 true ⟨286632, 37427, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc132_7a : arcOk 132 skip132 7 false ⟨286632, 37427, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc132_7b : arcOk 132 skip132 7 true ⟨361486, 37427, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc132_8a : arcOk 132 skip132 8 false ⟨361486, 37427, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc132_8b : arcOk 132 skip132 8 true ⟨361486, 37427, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc132_9a : arcOk 132 skip132 9 false ⟨361486, 37427, 3, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc132_9b : arcOk 132 skip132 9 true ⟨398913, 361486, 4, 3, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc132_10a : arcOk 132 skip132 10 false ⟨398913, 361486, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc132_10b : arcOk 132 skip132 10 true ⟨398913, 361486, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc132_11a : arcOk 132 skip132 11 false ⟨398913, 361486, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc132_11b : arcOk 132 skip132 11 true ⟨398913, 361486, 4, 1, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc132_12a : arcOk 132 skip132 12 false ⟨1159312, 398913, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc132_12b : arcOk 132 skip132 12 true ⟨1957138, 398913, 1, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc132_13a : arcOk 132 skip132 13 false ⟨1957138, 398913, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc132_13b : arcOk 132 skip132 13 true ⟨2754964, 398913, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail132a : tailOk 132 skip132 false 37427 24643 = true := by decide +kernel
theorem tail132b : tailOk 132 skip132 true 37427 24643 = true := by decide +kernel
theorem swept132 : Swept 132 skip132 := ⟨⟨_, (.cons arc132_0a arc132_0b (.cons arc132_1a arc132_1b (.cons arc132_2a arc132_2b (.cons arc132_3a
  arc132_3b (.cons arc132_4a arc132_4b (.cons arc132_5a arc132_5b (.cons arc132_6a arc132_6b (.cons arc132_7a arc132_7b (.cons arc132_8a arc132_8b
  (.cons arc132_9a arc132_9b (.cons arc132_10a arc132_10b (.cons arc132_11a arc132_11b (.cons arc132_12a arc132_12b (.cons arc132_13a arc132_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail132a⟩, ⟨_, _, tail132b⟩⟩

theorem arc133_0a : arcOk 133 skip133 0 false ⟨31035, 6392, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc133_0b : arcOk 133 skip133 0 true ⟨31035, 6392, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc133_1a : arcOk 133 skip133 1 false ⟨31035, 6392, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc133_1b : arcOk 133 skip133 1 true ⟨37427, 31035, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc133_2a : arcOk 133 skip133 2 false ⟨31035, 6392, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc133_2b : arcOk 133 skip133 2 true ⟨37427, 31035, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc133_3a : arcOk 133 skip133 3 false ⟨37427, 68462, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc133_3b : arcOk 133 skip133 3 true ⟨37427, 68462, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc133_4a : arcOk 133 skip133 4 false ⟨37427, 68462, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc133_4b : arcOk 133 skip133 4 true ⟨143316, 37427, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc133_5a : arcOk 133 skip133 5 false ⟨105889, 37427, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc133_5b : arcOk 133 skip133 5 true ⟨180743, 37427, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc133_6a : arcOk 133 skip133 6 false ⟨143316, 37427, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc133_6b : arcOk 133 skip133 6 true ⟨180743, 37427, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc133_7a : arcOk 133 skip133 7 false ⟨180743, 37427, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc133_7b : arcOk 133 skip133 7 true ⟨180743, 37427, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc133_8a : arcOk 133 skip133 8 false ⟨180743, 218170, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc133_8b : arcOk 133 skip133 8 true ⟨398913, 180743, 4, 4, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc133_9a : arcOk 133 skip133 9 false ⟨398913, 180743, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc133_9b : arcOk 133 skip133 9 true ⟨398913, 180743, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc133_10a : arcOk 133 skip133 10 false ⟨398913, 180743, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc133_10b : arcOk 133 skip133 10 true ⟨398913, 180743, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc133_11a : arcOk 133 skip133 11 false ⟨579656, 398913, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc133_11b : arcOk 133 skip133 11 true ⟨978569, 398913, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc133_12a : arcOk 133 skip133 12 false ⟨978569, 398913, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc133_12b : arcOk 133 skip133 12 true ⟨1377482, 398913, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc133_13a : arcOk 133 skip133 13 false ⟨1377482, 398913, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc133_13b : arcOk 133 skip133 13 true ⟨1377482, 1776395, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail133a : tailOk 133 skip133 false 398913 180743 = true := by decide +kernel
theorem tail133b : tailOk 133 skip133 true 398913 180743 = true := by decide +kernel
theorem swept133 : Swept 133 skip133 := ⟨⟨_, (.cons arc133_0a arc133_0b (.cons arc133_1a arc133_1b (.cons arc133_2a arc133_2b (.cons arc133_3a
  arc133_3b (.cons arc133_4a arc133_4b (.cons arc133_5a arc133_5b (.cons arc133_6a arc133_6b (.cons arc133_7a arc133_7b (.cons arc133_8a arc133_8b
  (.cons arc133_9a arc133_9b (.cons arc133_10a arc133_10b (.cons arc133_11a arc133_11b (.cons arc133_12a arc133_12b (.cons arc133_13a arc133_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail133a⟩, ⟨_, _, tail133b⟩⟩

theorem sweeps34 : ∀ t, 132 ≤ t → t < 134 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 132 ∨ t = 133 := by omega
  rcases h with rfl | rfl
  · exact swept132
  · exact swept133

end AsIf.Tanf
