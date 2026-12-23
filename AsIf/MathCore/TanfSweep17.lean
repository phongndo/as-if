import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 64 ≤ t < 68: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc64_0a : arcOk 64 skip64 0 false ⟨22929, 14477, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc64_0b : arcOk 64 skip64 0 true ⟨22929, 14477, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc64_1a : arcOk 64 skip64 1 false ⟨22929, 14477, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc64_1b : arcOk 64 skip64 1 true ⟨22929, 14477, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc64_2a : arcOk 64 skip64 2 false ⟨22929, 14477, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc64_2b : arcOk 64 skip64 2 true ⟨37406, 22929, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc64_3a : arcOk 64 skip64 3 false ⟨22929, 14477, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc64_3b : arcOk 64 skip64 3 true ⟨37406, 22929, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc64_4a : arcOk 64 skip64 4 false ⟨97741, 60335, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc64_4b : arcOk 64 skip64 4 true ⟨97741, 60335, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc64_5a : arcOk 64 skip64 5 false ⟨97741, 60335, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc64_5b : arcOk 64 skip64 5 true ⟨97741, 60335, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc64_6a : arcOk 64 skip64 6 false ⟨97741, 60335, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc64_6b : arcOk 64 skip64 6 true ⟨158076, 97741, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc64_7a : arcOk 64 skip64 7 false ⟨158076, 97741, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc64_7b : arcOk 64 skip64 7 true ⟨255817, 158076, 5, 4, 10, 10, 10, 74⟩ = true := by decide +kernel
theorem arc64_8a : arcOk 64 skip64 8 false ⟨158076, 255817, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc64_8b : arcOk 64 skip64 8 true ⟨255817, 158076, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc64_9a : arcOk 64 skip64 9 false ⟨158076, 255817, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc64_9b : arcOk 64 skip64 9 true ⟨255817, 413893, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc64_10a : arcOk 64 skip64 10 false ⟨413893, 255817, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc64_10b : arcOk 64 skip64 10 true ⟨925527, 255817, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc64_11a : arcOk 64 skip64 11 false ⟨925527, 255817, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc64_11b : arcOk 64 skip64 11 true ⟨1181344, 255817, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc64_12a : arcOk 64 skip64 12 false ⟨1181344, 255817, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc64_12b : arcOk 64 skip64 12 true ⟨1181344, 255817, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc64_13a : arcOk 64 skip64 13 false ⟨1181344, 255817, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc64_13b : arcOk 64 skip64 13 true ⟨1181344, 255817, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail64a : tailOk 64 skip64 false 255817 158076 = true := by decide +kernel
theorem tail64b : tailOk 64 skip64 true 255817 158076 = true := by decide +kernel
theorem swept64 : Swept 64 skip64 := ⟨⟨_, (.cons arc64_0a arc64_0b (.cons arc64_1a arc64_1b (.cons arc64_2a arc64_2b (.cons arc64_3a arc64_3b (.cons
  arc64_4a arc64_4b (.cons arc64_5a arc64_5b (.cons arc64_6a arc64_6b (.cons arc64_7a arc64_7b (.cons arc64_8a arc64_8b (.cons arc64_9a arc64_9b
  (.cons arc64_10a arc64_10b (.cons arc64_11a arc64_11b (.cons arc64_12a arc64_12b (.cons arc64_13a arc64_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail64a⟩, ⟨_, _, tail64b⟩⟩

theorem arc65_0a : arcOk 65 skip65 0 false ⟨18703, 4226, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc65_0b : arcOk 65 skip65 0 true ⟨18703, 4226, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc65_1a : arcOk 65 skip65 1 false ⟨18703, 4226, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc65_1b : arcOk 65 skip65 1 true ⟨18703, 4226, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc65_2a : arcOk 65 skip65 2 false ⟨18703, 4226, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc65_2b : arcOk 65 skip65 2 true ⟨79038, 18703, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc65_3a : arcOk 65 skip65 3 false ⟨79038, 18703, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc65_3b : arcOk 65 skip65 3 true ⟨79038, 18703, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc65_4a : arcOk 65 skip65 4 false ⟨79038, 18703, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc65_4b : arcOk 65 skip65 4 true ⟨79038, 18703, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc65_5a : arcOk 65 skip65 5 false ⟨79038, 18703, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc65_5b : arcOk 65 skip65 5 true ⟨79038, 18703, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc65_6a : arcOk 65 skip65 6 false ⟨79038, 97741, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc65_6b : arcOk 65 skip65 6 true ⟨176779, 79038, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc65_7a : arcOk 65 skip65 7 false ⟨176779, 79038, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc65_7b : arcOk 65 skip65 7 true ⟨255817, 79038, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc65_8a : arcOk 65 skip65 8 false ⟨255817, 79038, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc65_8b : arcOk 65 skip65 8 true ⟨334855, 255817, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc65_9a : arcOk 65 skip65 9 false ⟨334855, 255817, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc65_9b : arcOk 65 skip65 9 true ⟨590672, 255817, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc65_10a : arcOk 65 skip65 10 false ⟨590672, 255817, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc65_10b : arcOk 65 skip65 10 true ⟨590672, 255817, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc65_11a : arcOk 65 skip65 11 false ⟨590672, 255817, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc65_11b : arcOk 65 skip65 11 true ⟨590672, 255817, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc65_12a : arcOk 65 skip65 12 false ⟨590672, 255817, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc65_12b : arcOk 65 skip65 12 true ⟨590672, 255817, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc65_13a : arcOk 65 skip65 13 false ⟨590672, 255817, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc65_13b : arcOk 65 skip65 13 true ⟨590672, 255817, 3, 0, 6, 6, 18, 74⟩ = true := by decide +kernel
theorem tail65a : tailOk 65 skip65 false 255817 79038 = true := by decide +kernel
theorem tail65b : tailOk 65 skip65 true 255817 79038 = true := by decide +kernel
theorem swept65 : Swept 65 skip65 := ⟨⟨_, (.cons arc65_0a arc65_0b (.cons arc65_1a arc65_1b (.cons arc65_2a arc65_2b (.cons arc65_3a arc65_3b (.cons
  arc65_4a arc65_4b (.cons arc65_5a arc65_5b (.cons arc65_6a arc65_6b (.cons arc65_7a arc65_7b (.cons arc65_8a arc65_8b (.cons arc65_9a arc65_9b
  (.cons arc65_10a arc65_10b (.cons arc65_11a arc65_11b (.cons arc65_12a arc65_12b (.cons arc65_13a arc65_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail65a⟩, ⟨_, _, tail65b⟩⟩

theorem arc66_0a : arcOk 66 skip66 0 false ⟨18703, 2113, 7, 7, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc66_0b : arcOk 66 skip66 0 true ⟨39519, 18703, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc66_1a : arcOk 66 skip66 1 false ⟨18703, 20816, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc66_1b : arcOk 66 skip66 1 true ⟨39519, 18703, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc66_2a : arcOk 66 skip66 2 false ⟨18703, 20816, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc66_2b : arcOk 66 skip66 2 true ⟨39519, 18703, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc66_3a : arcOk 66 skip66 3 false ⟨39519, 18703, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc66_3b : arcOk 66 skip66 3 true ⟨39519, 18703, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc66_4a : arcOk 66 skip66 4 false ⟨39519, 18703, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc66_4b : arcOk 66 skip66 4 true ⟨39519, 18703, 7, 5, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc66_5a : arcOk 66 skip66 5 false ⟨39519, 58222, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc66_5b : arcOk 66 skip66 5 true ⟨176779, 39519, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc66_6a : arcOk 66 skip66 6 false ⟨176779, 39519, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc66_6b : arcOk 66 skip66 6 true ⟨255817, 39519, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc66_7a : arcOk 66 skip66 7 false ⟨255817, 39519, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc66_7b : arcOk 66 skip66 7 true ⟨295336, 255817, 4, 4, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc66_8a : arcOk 66 skip66 8 false ⟨255817, 39519, 4, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc66_8b : arcOk 66 skip66 8 true ⟨295336, 255817, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc66_9a : arcOk 66 skip66 9 false ⟨295336, 255817, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc66_9b : arcOk 66 skip66 9 true ⟨295336, 255817, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc66_10a : arcOk 66 skip66 10 false ⟨295336, 255817, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc66_10b : arcOk 66 skip66 10 true ⟨295336, 255817, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc66_11a : arcOk 66 skip66 11 false ⟨295336, 255817, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc66_11b : arcOk 66 skip66 11 true ⟨295336, 255817, 4, 1, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc66_12a : arcOk 66 skip66 12 false ⟨295336, 255817, 4, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc66_12b : arcOk 66 skip66 12 true ⟨295336, 255817, 4, 0, 6, 6, 17, 74⟩ = true := by decide +kernel
theorem arc66_13a : arcOk 66 skip66 13 false ⟨295336, 255817, 4, 0, 1, 1, 17, 76⟩ = true := by decide +kernel
theorem arc66_13b : arcOk 66 skip66 13 true ⟨295336, 255817, 4, 0, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail66a : tailOk 66 skip66 false 295336 255817 = true := by decide +kernel
theorem tail66b : tailOk 66 skip66 true 295336 255817 = true := by decide +kernel
theorem swept66 : Swept 66 skip66 := ⟨⟨_, (.cons arc66_0a arc66_0b (.cons arc66_1a arc66_1b (.cons arc66_2a arc66_2b (.cons arc66_3a arc66_3b (.cons
  arc66_4a arc66_4b (.cons arc66_5a arc66_5b (.cons arc66_6a arc66_6b (.cons arc66_7a arc66_7b (.cons arc66_8a arc66_8b (.cons arc66_9a arc66_9b
  (.cons arc66_10a arc66_10b (.cons arc66_11a arc66_11b (.cons arc66_12a arc66_12b (.cons arc66_13a arc66_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail66a⟩, ⟨_, _, tail66b⟩⟩

theorem arc67_0a : arcOk 67 skip67 0 false ⟨29111, 10408, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc67_0b : arcOk 67 skip67 0 true ⟨29111, 10408, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc67_1a : arcOk 67 skip67 1 false ⟨29111, 10408, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc67_1b : arcOk 67 skip67 1 true ⟨39519, 29111, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc67_2a : arcOk 67 skip67 2 false ⟨10408, 29111, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc67_2b : arcOk 67 skip67 2 true ⟨39519, 29111, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc67_3a : arcOk 67 skip67 3 false ⟨29111, 10408, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc67_3b : arcOk 67 skip67 3 true ⟨108149, 39519, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc67_4a : arcOk 67 skip67 4 false ⟨108149, 39519, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc67_4b : arcOk 67 skip67 4 true ⟨108149, 39519, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc67_5a : arcOk 67 skip67 5 false ⟨108149, 39519, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc67_5b : arcOk 67 skip67 5 true ⟨147668, 108149, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc67_6a : arcOk 67 skip67 6 false ⟨108149, 39519, 5, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc67_6b : arcOk 67 skip67 6 true ⟨147668, 108149, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc67_7a : arcOk 67 skip67 7 false ⟨147668, 108149, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc67_7b : arcOk 67 skip67 7 true ⟨147668, 108149, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc67_8a : arcOk 67 skip67 8 false ⟨147668, 108149, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc67_8b : arcOk 67 skip67 8 true ⟨147668, 108149, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc67_9a : arcOk 67 skip67 9 false ⟨147668, 108149, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc67_9b : arcOk 67 skip67 9 true ⟨147668, 108149, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc67_10a : arcOk 67 skip67 10 false ⟨147668, 108149, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc67_10b : arcOk 67 skip67 10 true ⟨147668, 108149, 5, 1, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc67_11a : arcOk 67 skip67 11 false ⟨147668, 108149, 5, 1, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc67_11b : arcOk 67 skip67 11 true ⟨147668, 108149, 5, 0, 6, 6, 16, 74⟩ = true := by decide +kernel
theorem arc67_12a : arcOk 67 skip67 12 false ⟨147668, 108149, 5, 0, 3, 2, 16, 67⟩ = true := by decide +kernel
theorem arc67_12b : arcOk 67 skip67 12 true ⟨147668, 108149, 5, 0, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc67_13a : arcOk 67 skip67 13 false ⟨147668, 108149, 5, 0, 3, 2, 16, 68⟩ = true := by decide +kernel
theorem arc67_13b : arcOk 67 skip67 13 true ⟨147668, 108149, 4, 0, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail67a : tailOk 67 skip67 false 147668 108149 = true := by decide +kernel
theorem tail67b : tailOk 67 skip67 true 147668 108149 = true := by decide +kernel
theorem swept67 : Swept 67 skip67 := ⟨⟨_, (.cons arc67_0a arc67_0b (.cons arc67_1a arc67_1b (.cons arc67_2a arc67_2b (.cons arc67_3a arc67_3b (.cons
  arc67_4a arc67_4b (.cons arc67_5a arc67_5b (.cons arc67_6a arc67_6b (.cons arc67_7a arc67_7b (.cons arc67_8a arc67_8b (.cons arc67_9a arc67_9b
  (.cons arc67_10a arc67_10b (.cons arc67_11a arc67_11b (.cons arc67_12a arc67_12b (.cons arc67_13a arc67_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail67a⟩, ⟨_, _, tail67b⟩⟩

theorem sweeps17 : ∀ t, 64 ≤ t → t < 68 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 64 ∨ t = 65 ∨ t = 66 ∨ t = 67 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept64
  · exact swept65
  · exact swept66
  · exact swept67

end AsIf.Tanf
