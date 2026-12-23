import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 104 ≤ t < 106: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc104_0a : arcOk 104 skip104 0 false ⟨18948, 16111, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc104_0b : arcOk 104 skip104 0 true ⟨18948, 16111, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc104_1a : arcOk 104 skip104 1 false ⟨18948, 16111, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc104_1b : arcOk 104 skip104 1 true ⟨54007, 18948, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc104_2a : arcOk 104 skip104 2 false ⟨18948, 16111, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc104_2b : arcOk 104 skip104 2 true ⟨54007, 18948, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc104_3a : arcOk 104 skip104 3 false ⟨18948, 16111, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc104_3b : arcOk 104 skip104 3 true ⟨72955, 54007, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc104_4a : arcOk 104 skip104 4 false ⟨72955, 54007, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc104_4b : arcOk 104 skip104 4 true ⟨72955, 54007, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc104_5a : arcOk 104 skip104 5 false ⟨72955, 54007, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc104_5b : arcOk 104 skip104 5 true ⟨126962, 72955, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc104_6a : arcOk 104 skip104 6 false ⟨72955, 126962, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc104_6b : arcOk 104 skip104 6 true ⟨126962, 72955, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc104_7a : arcOk 104 skip104 7 false ⟨126962, 72955, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc104_7b : arcOk 104 skip104 7 true ⟨126962, 199917, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc104_8a : arcOk 104 skip104 8 false ⟨126962, 199917, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc104_8b : arcOk 104 skip104 8 true ⟨326879, 126962, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc104_9a : arcOk 104 skip104 9 false ⟨326879, 126962, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc104_9b : arcOk 104 skip104 9 true ⟨453841, 326879, 4, 3, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc104_10a : arcOk 104 skip104 10 false ⟨326879, 453841, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc104_10b : arcOk 104 skip104 10 true ⟨326879, 453841, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc104_11a : arcOk 104 skip104 11 false ⟨453841, 326879, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc104_11b : arcOk 104 skip104 11 true ⟨453841, 326879, 4, 1, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc104_12a : arcOk 104 skip104 12 false ⟨453841, 326879, 4, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc104_12b : arcOk 104 skip104 12 true ⟨453841, 326879, 4, 0, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc104_13a : arcOk 104 skip104 13 false ⟨2142243, 453841, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc104_13b : arcOk 104 skip104 13 true ⟨453841, 326879, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail104a : tailOk 104 skip104 false 126962 72955 = true := by decide +kernel
theorem tail104b : tailOk 104 skip104 true 126962 72955 = true := by decide +kernel
theorem swept104 : Swept 104 skip104 := ⟨⟨_, (.cons arc104_0a arc104_0b (.cons arc104_1a arc104_1b (.cons arc104_2a arc104_2b (.cons arc104_3a
  arc104_3b (.cons arc104_4a arc104_4b (.cons arc104_5a arc104_5b (.cons arc104_6a arc104_6b (.cons arc104_7a arc104_7b (.cons arc104_8a arc104_8b
  (.cons arc104_9a arc104_9b (.cons arc104_10a arc104_10b (.cons arc104_11a arc104_11b (.cons arc104_12a arc104_12b (.cons arc104_13a arc104_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail104a⟩, ⟨_, _, tail104b⟩⟩

theorem arc105_0a : arcOk 105 skip105 0 false ⟨63481, 9474, 7, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc105_0b : arcOk 105 skip105 0 true ⟨63481, 9474, 7, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc105_1a : arcOk 105 skip105 1 false ⟨63481, 9474, 6, 7, 6, 4, 6, 71⟩ = true := by decide +kernel
theorem arc105_1b : arcOk 105 skip105 1 true ⟨63481, 9474, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc105_2a : arcOk 105 skip105 2 false ⟨63481, 9474, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc105_2b : arcOk 105 skip105 2 true ⟨63481, 9474, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc105_3a : arcOk 105 skip105 3 false ⟨63481, 9474, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc105_3b : arcOk 105 skip105 3 true ⟨63481, 9474, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc105_4a : arcOk 105 skip105 4 false ⟨63481, 9474, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc105_4b : arcOk 105 skip105 4 true ⟨63481, 9474, 6, 6, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc105_5a : arcOk 105 skip105 5 false ⟨63481, 9474, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc105_5b : arcOk 105 skip105 5 true ⟨63481, 9474, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc105_6a : arcOk 105 skip105 6 false ⟨63481, 9474, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc105_6b : arcOk 105 skip105 6 true ⟨63481, 199917, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc105_7a : arcOk 105 skip105 7 false ⟨63481, 199917, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc105_7b : arcOk 105 skip105 7 true ⟨326879, 63481, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc105_8a : arcOk 105 skip105 8 false ⟨326879, 63481, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc105_8b : arcOk 105 skip105 8 true ⟨390360, 63481, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc105_9a : arcOk 105 skip105 9 false ⟨390360, 63481, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc105_9b : arcOk 105 skip105 9 true ⟨453841, 390360, 4, 3, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc105_10a : arcOk 105 skip105 10 false ⟨390360, 453841, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc105_10b : arcOk 105 skip105 10 true ⟨390360, 453841, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc105_11a : arcOk 105 skip105 11 false ⟨453841, 390360, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc105_11b : arcOk 105 skip105 11 true ⟨453841, 844201, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc105_12a : arcOk 105 skip105 12 false ⟨1298042, 453841, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc105_12b : arcOk 105 skip105 12 true ⟨1298042, 453841, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc105_13a : arcOk 105 skip105 13 false ⟨1751883, 1298042, 2, 1, 1, 1, 17, 76⟩ = true := by decide +kernel
theorem arc105_13b : arcOk 105 skip105 13 true ⟨1751883, 1298042, 2, 1, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail105a : tailOk 105 skip105 false 63481 9474 = true := by decide +kernel
theorem tail105b : tailOk 105 skip105 true 63481 9474 = true := by decide +kernel
theorem swept105 : Swept 105 skip105 := ⟨⟨_, (.cons arc105_0a arc105_0b (.cons arc105_1a arc105_1b (.cons arc105_2a arc105_2b (.cons arc105_3a
  arc105_3b (.cons arc105_4a arc105_4b (.cons arc105_5a arc105_5b (.cons arc105_6a arc105_6b (.cons arc105_7a arc105_7b (.cons arc105_8a arc105_8b
  (.cons arc105_9a arc105_9b (.cons arc105_10a arc105_10b (.cons arc105_11a arc105_11b (.cons arc105_12a arc105_12b (.cons arc105_13a arc105_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail105a⟩, ⟨_, _, tail105b⟩⟩

theorem sweeps27 : ∀ t, 104 ≤ t → t < 106 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 104 ∨ t = 105 := by omega
  rcases h with rfl | rfl
  · exact swept104
  · exact swept105

end AsIf.Tanf
