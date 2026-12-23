import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 60 ≤ t < 62: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc60_0a : arcOk 60 skip60 0 false ⟨26527, 9708, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc60_0b : arcOk 60 skip60 0 true ⟨26527, 9708, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc60_1a : arcOk 60 skip60 1 false ⟨26527, 9708, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc60_1b : arcOk 60 skip60 1 true ⟨26527, 9708, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc60_2a : arcOk 60 skip60 2 false ⟨26527, 9708, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc60_2b : arcOk 60 skip60 2 true ⟨62762, 26527, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc60_3a : arcOk 60 skip60 3 false ⟨26527, 9708, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc60_3b : arcOk 60 skip60 3 true ⟨36235, 26527, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc60_4a : arcOk 60 skip60 4 false ⟨89289, 62762, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc60_4b : arcOk 60 skip60 4 true ⟨89289, 62762, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc60_5a : arcOk 60 skip60 5 false ⟨89289, 62762, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc60_5b : arcOk 60 skip60 5 true ⟨89289, 62762, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc60_6a : arcOk 60 skip60 6 false ⟨89289, 62762, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc60_6b : arcOk 60 skip60 6 true ⟨152051, 89289, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc60_7a : arcOk 60 skip60 7 false ⟨152051, 89289, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc60_7b : arcOk 60 skip60 7 true ⟨241340, 89289, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc60_8a : arcOk 60 skip60 8 false ⟨89289, 241340, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc60_8b : arcOk 60 skip60 8 true ⟨330629, 241340, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc60_9a : arcOk 60 skip60 9 false ⟨330629, 241340, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc60_9b : arcOk 60 skip60 9 true ⟨571969, 330629, 3, 3, 8, 8, 13, 72⟩ = true := by decide +kernel
theorem arc60_10a : arcOk 60 skip60 10 false ⟨330629, 241340, 3, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc60_10b : arcOk 60 skip60 10 true ⟨571969, 330629, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc60_11a : arcOk 60 skip60 11 false ⟨571969, 330629, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc60_11b : arcOk 60 skip60 11 true ⟨571969, 330629, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc60_12a : arcOk 60 skip60 12 false ⟨571969, 902598, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc60_12b : arcOk 60 skip60 12 true ⟨1474567, 571969, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc60_13a : arcOk 60 skip60 13 false ⟨2046536, 571969, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc60_13b : arcOk 60 skip60 13 true ⟨2046536, 571969, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail60a : tailOk 60 skip60 false 241340 89289 = true := by decide +kernel
theorem tail60b : tailOk 60 skip60 true 241340 89289 = true := by decide +kernel
theorem swept60 : Swept 60 skip60 := ⟨⟨_, (.cons arc60_0a arc60_0b (.cons arc60_1a arc60_1b (.cons arc60_2a arc60_2b (.cons arc60_3a arc60_3b (.cons
  arc60_4a arc60_4b (.cons arc60_5a arc60_5b (.cons arc60_6a arc60_6b (.cons arc60_7a arc60_7b (.cons arc60_8a arc60_8b (.cons arc60_9a arc60_9b
  (.cons arc60_10a arc60_10b (.cons arc60_11a arc60_11b (.cons arc60_12a arc60_12b (.cons arc60_13a arc60_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail60a⟩, ⟨_, _, tail60b⟩⟩

theorem arc61_0a : arcOk 61 skip61 0 false ⟨26527, 4854, 7, 7, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc61_0b : arcOk 61 skip61 0 true ⟨26527, 4854, 7, 7, 10, 9, 4, 69⟩ = true := by decide +kernel
theorem arc61_1a : arcOk 61 skip61 1 false ⟨26527, 31381, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc61_1b : arcOk 61 skip61 1 true ⟨31381, 57908, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc61_2a : arcOk 61 skip61 2 false ⟨26527, 31381, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc61_2b : arcOk 61 skip61 2 true ⟨89289, 31381, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc61_3a : arcOk 61 skip61 3 false ⟨89289, 31381, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc61_3b : arcOk 61 skip61 3 true ⟨89289, 31381, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc61_4a : arcOk 61 skip61 4 false ⟨89289, 31381, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc61_4b : arcOk 61 skip61 4 true ⟨89289, 31381, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc61_5a : arcOk 61 skip61 5 false ⟨89289, 31381, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc61_5b : arcOk 61 skip61 5 true ⟨120670, 89289, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc61_6a : arcOk 61 skip61 6 false ⟨89289, 120670, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc61_6b : arcOk 61 skip61 6 true ⟨120670, 89289, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc61_7a : arcOk 61 skip61 7 false ⟨89289, 120670, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc61_7b : arcOk 61 skip61 7 true ⟨120670, 209959, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc61_8a : arcOk 61 skip61 8 false ⟨209959, 120670, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc61_8b : arcOk 61 skip61 8 true ⟨451299, 120670, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc61_9a : arcOk 61 skip61 9 false ⟨451299, 120670, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc61_9b : arcOk 61 skip61 9 true ⟨451299, 120670, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc61_10a : arcOk 61 skip61 10 false ⟨451299, 120670, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc61_10b : arcOk 61 skip61 10 true ⟨571969, 451299, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc61_11a : arcOk 61 skip61 11 false ⟨571969, 451299, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc61_11b : arcOk 61 skip61 11 true ⟨571969, 1023268, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc61_12a : arcOk 61 skip61 12 false ⟨571969, 1023268, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc61_12b : arcOk 61 skip61 12 true ⟨1023268, 571969, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc61_13a : arcOk 61 skip61 13 false ⟨1595237, 1023268, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc61_13b : arcOk 61 skip61 13 true ⟨1023268, 1595237, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail61a : tailOk 61 skip61 false 120670 89289 = true := by decide +kernel
theorem tail61b : tailOk 61 skip61 true 120670 89289 = true := by decide +kernel
theorem swept61 : Swept 61 skip61 := ⟨⟨_, (.cons arc61_0a arc61_0b (.cons arc61_1a arc61_1b (.cons arc61_2a arc61_2b (.cons arc61_3a arc61_3b (.cons
  arc61_4a arc61_4b (.cons arc61_5a arc61_5b (.cons arc61_6a arc61_6b (.cons arc61_7a arc61_7b (.cons arc61_8a arc61_8b (.cons arc61_9a arc61_9b
  (.cons arc61_10a arc61_10b (.cons arc61_11a arc61_11b (.cons arc61_12a arc61_12b (.cons arc61_13a arc61_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail61a⟩, ⟨_, _, tail61b⟩⟩

theorem sweeps16 : ∀ t, 60 ≤ t → t < 62 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 60 ∨ t = 61 := by omega
  rcases h with rfl | rfl
  · exact swept60
  · exact swept61

end AsIf.Tanf
