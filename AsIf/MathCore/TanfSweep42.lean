import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 106 ≤ t < 108: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc106_0a : arcOk 106 skip106 0 false ⟨63481, 4737, 6, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc106_0b : arcOk 106 skip106 0 true ⟨63481, 4737, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc106_1a : arcOk 106 skip106 1 false ⟨63481, 4737, 6, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc106_1b : arcOk 106 skip106 1 true ⟨63481, 4737, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc106_2a : arcOk 106 skip106 2 false ⟨63481, 4737, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc106_2b : arcOk 106 skip106 2 true ⟨63481, 4737, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc106_3a : arcOk 106 skip106 3 false ⟨63481, 4737, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc106_3b : arcOk 106 skip106 3 true ⟨63481, 4737, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc106_4a : arcOk 106 skip106 4 false ⟨63481, 4737, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc106_4b : arcOk 106 skip106 4 true ⟨63481, 4737, 7, 5, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc106_5a : arcOk 106 skip106 5 false ⟨63481, 4737, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc106_5b : arcOk 106 skip106 5 true ⟨131699, 63481, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc106_6a : arcOk 106 skip106 6 false ⟨131699, 63481, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc106_6b : arcOk 106 skip106 6 true ⟨195180, 63481, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc106_7a : arcOk 106 skip106 7 false ⟨195180, 63481, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc106_7b : arcOk 106 skip106 7 true ⟨195180, 63481, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc106_8a : arcOk 106 skip106 8 false ⟨195180, 63481, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc106_8b : arcOk 106 skip106 8 true ⟨258661, 195180, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc106_9a : arcOk 106 skip106 9 false ⟨453841, 195180, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc106_9b : arcOk 106 skip106 9 true ⟨195180, 453841, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc106_10a : arcOk 106 skip106 10 false ⟨453841, 195180, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc106_10b : arcOk 106 skip106 10 true ⟨649021, 453841, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc106_11a : arcOk 106 skip106 11 false ⟨649021, 453841, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc106_11b : arcOk 106 skip106 11 true ⟨649021, 453841, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc106_12a : arcOk 106 skip106 12 false ⟨649021, 453841, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc106_12b : arcOk 106 skip106 12 true ⟨1751883, 649021, 2, 2, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc106_13a : arcOk 106 skip106 13 false ⟨1751883, 649021, 2, 2, 3, 2, 16, 68⟩ = true := by decide +kernel
theorem arc106_13b : arcOk 106 skip106 13 true ⟨1751883, 649021, 2, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail106a : tailOk 106 skip106 false 195180 63481 = true := by decide +kernel
theorem tail106b : tailOk 106 skip106 true 195180 63481 = true := by decide +kernel
theorem swept106 : Swept 106 skip106 := ⟨⟨_, (.cons arc106_0a arc106_0b (.cons arc106_1a arc106_1b (.cons arc106_2a arc106_2b (.cons arc106_3a
  arc106_3b (.cons arc106_4a arc106_4b (.cons arc106_5a arc106_5b (.cons arc106_6a arc106_6b (.cons arc106_7a arc106_7b (.cons arc106_8a arc106_8b
  (.cons arc106_9a arc106_9b (.cons arc106_10a arc106_10b (.cons arc106_11a arc106_11b (.cons arc106_12a arc106_12b (.cons arc106_13a arc106_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail106a⟩, ⟨_, _, tail106b⟩⟩

theorem arc107_0a : arcOk 107 skip107 0 false ⟨29372, 4737, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc107_0b : arcOk 107 skip107 0 true ⟨29372, 4737, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc107_1a : arcOk 107 skip107 1 false ⟨29372, 4737, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc107_1b : arcOk 107 skip107 1 true ⟨29372, 4737, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc107_2a : arcOk 107 skip107 2 false ⟨29372, 4737, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc107_2b : arcOk 107 skip107 2 true ⟨34109, 29372, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc107_3a : arcOk 107 skip107 3 false ⟨29372, 4737, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc107_3b : arcOk 107 skip107 3 true ⟨29372, 34109, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc107_4a : arcOk 107 skip107 4 false ⟨97590, 63481, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc107_4b : arcOk 107 skip107 4 true ⟨97590, 63481, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc107_5a : arcOk 107 skip107 5 false ⟨97590, 63481, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc107_5b : arcOk 107 skip107 5 true ⟨97590, 63481, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc107_6a : arcOk 107 skip107 6 false ⟨97590, 63481, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc107_6b : arcOk 107 skip107 6 true ⟨97590, 63481, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc107_7a : arcOk 107 skip107 7 false ⟨97590, 63481, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc107_7b : arcOk 107 skip107 7 true ⟨258661, 97590, 4, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc107_8a : arcOk 107 skip107 8 false ⟨356251, 97590, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc107_8b : arcOk 107 skip107 8 true ⟨453841, 97590, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc107_9a : arcOk 107 skip107 9 false ⟨453841, 97590, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc107_9b : arcOk 107 skip107 9 true ⟨551431, 97590, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc107_10a : arcOk 107 skip107 10 false ⟨551431, 97590, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc107_10b : arcOk 107 skip107 10 true ⟨551431, 97590, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc107_11a : arcOk 107 skip107 11 false ⟨551431, 97590, 2, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc107_11b : arcOk 107 skip107 11 true ⟨551431, 649021, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc107_12a : arcOk 107 skip107 12 false ⟨551431, 97590, 3, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc107_12b : arcOk 107 skip107 12 true ⟨1200452, 551431, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc107_13a : arcOk 107 skip107 13 false ⟨1200452, 551431, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc107_13b : arcOk 107 skip107 13 true ⟨1751883, 1200452, 2, 0, 4, 4, 20, 75⟩ = true := by decide +kernel
theorem tail107a : tailOk 107 skip107 false 97590 63481 = true := by decide +kernel
theorem tail107b : tailOk 107 skip107 true 97590 63481 = true := by decide +kernel
theorem swept107 : Swept 107 skip107 := ⟨⟨_, (.cons arc107_0a arc107_0b (.cons arc107_1a arc107_1b (.cons arc107_2a arc107_2b (.cons arc107_3a
  arc107_3b (.cons arc107_4a arc107_4b (.cons arc107_5a arc107_5b (.cons arc107_6a arc107_6b (.cons arc107_7a arc107_7b (.cons arc107_8a arc107_8b
  (.cons arc107_9a arc107_9b (.cons arc107_10a arc107_10b (.cons arc107_11a arc107_11b (.cons arc107_12a arc107_12b (.cons arc107_13a arc107_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail107a⟩, ⟨_, _, tail107b⟩⟩

theorem sweeps42 : ∀ t, 106 ≤ t → t < 108 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 106 ∨ t = 107 := by omega
  rcases h with rfl | rfl
  · exact swept106
  · exact swept107

end AsIf.Tanf
