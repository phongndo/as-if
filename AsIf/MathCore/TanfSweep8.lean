import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 28 ≤ t < 30: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc28_0a : arcOk 28 skip28 0 false ⟨42223, 3217, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc28_0b : arcOk 28 skip28 0 true ⟨42223, 3217, 7, 7, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc28_1a : arcOk 28 skip28 1 false ⟨42223, 3217, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc28_1b : arcOk 28 skip28 1 true ⟨42223, 3217, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc28_2a : arcOk 28 skip28 2 false ⟨42223, 3217, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc28_2b : arcOk 28 skip28 2 true ⟨42223, 3217, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc28_3a : arcOk 28 skip28 3 false ⟨42223, 3217, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc28_3b : arcOk 28 skip28 3 true ⟨87663, 45440, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc28_4a : arcOk 28 skip28 4 false ⟨87663, 45440, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc28_4b : arcOk 28 skip28 4 true ⟨87663, 45440, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc28_5a : arcOk 28 skip28 5 false ⟨87663, 45440, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc28_5b : arcOk 28 skip28 5 true ⟨87663, 45440, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc28_6a : arcOk 28 skip28 6 false ⟨87663, 45440, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc28_6b : arcOk 28 skip28 6 true ⟨133103, 87663, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc28_7a : arcOk 28 skip28 7 false ⟨220766, 87663, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc28_7b : arcOk 28 skip28 7 true ⟨220766, 87663, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc28_8a : arcOk 28 skip28 8 false ⟨220766, 87663, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc28_8b : arcOk 28 skip28 8 true ⟨308429, 220766, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc28_9a : arcOk 28 skip28 9 false ⟨308429, 220766, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc28_9b : arcOk 28 skip28 9 true ⟨308429, 220766, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc28_10a : arcOk 28 skip28 10 false ⟨308429, 220766, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc28_10b : arcOk 28 skip28 10 true ⟨837624, 308429, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc28_11a : arcOk 28 skip28 11 false ⟨837624, 308429, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc28_11b : arcOk 28 skip28 11 true ⟨1146053, 837624, 2, 2, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc28_12a : arcOk 28 skip28 12 false ⟨837624, 308429, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc28_12b : arcOk 28 skip28 12 true ⟨1146053, 837624, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc28_13a : arcOk 28 skip28 13 false ⟨1146053, 837624, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc28_13b : arcOk 28 skip28 13 true ⟨1146053, 837624, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail28a : tailOk 28 skip28 false 308429 220766 = true := by decide +kernel
theorem tail28b : tailOk 28 skip28 true 308429 220766 = true := by decide +kernel
theorem swept28 : Swept 28 skip28 := ⟨⟨_, (.cons arc28_0a arc28_0b (.cons arc28_1a arc28_1b (.cons arc28_2a arc28_2b (.cons arc28_3a arc28_3b (.cons
  arc28_4a arc28_4b (.cons arc28_5a arc28_5b (.cons arc28_6a arc28_6b (.cons arc28_7a arc28_7b (.cons arc28_8a arc28_8b (.cons arc28_9a arc28_9b
  (.cons arc28_10a arc28_10b (.cons arc28_11a arc28_11b (.cons arc28_12a arc28_12b (.cons arc28_13a arc28_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail28a⟩, ⟨_, _, tail28b⟩⟩

theorem arc29_0a : arcOk 29 skip29 0 false ⟨22720, 19503, 8, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc29_0b : arcOk 29 skip29 0 true ⟨22720, 19503, 8, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc29_1a : arcOk 29 skip29 1 false ⟨22720, 19503, 8, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc29_1b : arcOk 29 skip29 1 true ⟨64943, 22720, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc29_2a : arcOk 29 skip29 2 false ⟨22720, 19503, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc29_2b : arcOk 29 skip29 2 true ⟨87663, 22720, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc29_3a : arcOk 29 skip29 3 false ⟨87663, 22720, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc29_3b : arcOk 29 skip29 3 true ⟨87663, 22720, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc29_4a : arcOk 29 skip29 4 false ⟨87663, 22720, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc29_4b : arcOk 29 skip29 4 true ⟨87663, 22720, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc29_5a : arcOk 29 skip29 5 false ⟨87663, 22720, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc29_5b : arcOk 29 skip29 5 true ⟨110383, 87663, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc29_6a : arcOk 29 skip29 6 false ⟨87663, 110383, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc29_6b : arcOk 29 skip29 6 true ⟨110383, 87663, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc29_7a : arcOk 29 skip29 7 false ⟨110383, 87663, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc29_7b : arcOk 29 skip29 7 true ⟨110383, 198046, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc29_8a : arcOk 29 skip29 8 false ⟨308429, 110383, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc29_8b : arcOk 29 skip29 8 true ⟨308429, 110383, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc29_9a : arcOk 29 skip29 9 false ⟨308429, 110383, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc29_9b : arcOk 29 skip29 9 true ⟨308429, 418812, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc29_10a : arcOk 29 skip29 10 false ⟨308429, 418812, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc29_10b : arcOk 29 skip29 10 true ⟨727241, 418812, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc29_11a : arcOk 29 skip29 11 false ⟨727241, 418812, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc29_11b : arcOk 29 skip29 11 true ⟨1146053, 418812, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc29_12a : arcOk 29 skip29 12 false ⟨1146053, 418812, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc29_12b : arcOk 29 skip29 12 true ⟨1146053, 418812, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc29_13a : arcOk 29 skip29 13 false ⟨1146053, 418812, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc29_13b : arcOk 29 skip29 13 true ⟨1146053, 418812, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail29a : tailOk 29 skip29 false 110383 87663 = true := by decide +kernel
theorem tail29b : tailOk 29 skip29 true 110383 87663 = true := by decide +kernel
theorem swept29 : Swept 29 skip29 := ⟨⟨_, (.cons arc29_0a arc29_0b (.cons arc29_1a arc29_1b (.cons arc29_2a arc29_2b (.cons arc29_3a arc29_3b (.cons
  arc29_4a arc29_4b (.cons arc29_5a arc29_5b (.cons arc29_6a arc29_6b (.cons arc29_7a arc29_7b (.cons arc29_8a arc29_8b (.cons arc29_9a arc29_9b
  (.cons arc29_10a arc29_10b (.cons arc29_11a arc29_11b (.cons arc29_12a arc29_12b (.cons arc29_13a arc29_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail29a⟩, ⟨_, _, tail29b⟩⟩

theorem sweeps8 : ∀ t, 28 ≤ t → t < 30 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 28 ∨ t = 29 := by omega
  rcases h with rfl | rfl
  · exact swept28
  · exact swept29

end AsIf.Tanf
