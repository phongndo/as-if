import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 30 ≤ t < 32: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc30_0a : arcOk 30 skip30 0 false ⟨11360, 19503, 8, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc30_0b : arcOk 30 skip30 0 true ⟨11360, 19503, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc30_1a : arcOk 30 skip30 1 false ⟨11360, 19503, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc30_1b : arcOk 30 skip30 1 true ⟨87663, 11360, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc30_2a : arcOk 30 skip30 2 false ⟨11360, 19503, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc30_2b : arcOk 30 skip30 2 true ⟨99023, 11360, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc30_3a : arcOk 30 skip30 3 false ⟨99023, 11360, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc30_3b : arcOk 30 skip30 3 true ⟨99023, 11360, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc30_4a : arcOk 30 skip30 4 false ⟨99023, 11360, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc30_4b : arcOk 30 skip30 4 true ⟨99023, 11360, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc30_5a : arcOk 30 skip30 5 false ⟨99023, 11360, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc30_5b : arcOk 30 skip30 5 true ⟨99023, 11360, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc30_6a : arcOk 30 skip30 6 false ⟨99023, 110383, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc30_6b : arcOk 30 skip30 6 true ⟨110383, 99023, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc30_7a : arcOk 30 skip30 7 false ⟨209406, 99023, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc30_7b : arcOk 30 skip30 7 true ⟨209406, 99023, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc30_8a : arcOk 30 skip30 8 false ⟨209406, 99023, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc30_8b : arcOk 30 skip30 8 true ⟨209406, 99023, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc30_9a : arcOk 30 skip30 9 false ⟨209406, 99023, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc30_9b : arcOk 30 skip30 9 true ⟨517835, 209406, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc30_10a : arcOk 30 skip30 10 false ⟨517835, 209406, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc30_10b : arcOk 30 skip30 10 true ⟨936647, 209406, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc30_11a : arcOk 30 skip30 11 false ⟨936647, 209406, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc30_11b : arcOk 30 skip30 11 true ⟨1146053, 209406, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc30_12a : arcOk 30 skip30 12 false ⟨1146053, 209406, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc30_12b : arcOk 30 skip30 12 true ⟨1146053, 209406, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc30_13a : arcOk 30 skip30 13 false ⟨1146053, 209406, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc30_13b : arcOk 30 skip30 13 true ⟨1146053, 1355459, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail30a : tailOk 30 skip30 false 209406 99023 = true := by decide +kernel
theorem tail30b : tailOk 30 skip30 true 209406 99023 = true := by decide +kernel
theorem swept30 : Swept 30 skip30 := ⟨⟨_, (.cons arc30_0a arc30_0b (.cons arc30_1a arc30_1b (.cons arc30_2a arc30_2b (.cons arc30_3a arc30_3b (.cons
  arc30_4a arc30_4b (.cons arc30_5a arc30_5b (.cons arc30_6a arc30_6b (.cons arc30_7a arc30_7b (.cons arc30_8a arc30_8b (.cons arc30_9a arc30_9b
  (.cons arc30_10a arc30_10b (.cons arc30_11a arc30_11b (.cons arc30_12a arc30_12b (.cons arc30_13a arc30_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail30a⟩, ⟨_, _, tail30b⟩⟩

theorem arc31_0a : arcOk 31 skip31 0 false ⟨93343, 5680, 6, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc31_0b : arcOk 31 skip31 0 true ⟨93343, 5680, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc31_1a : arcOk 31 skip31 1 false ⟨70623, 5680, 5, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc31_1b : arcOk 31 skip31 1 true ⟨93343, 5680, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc31_2a : arcOk 31 skip31 2 false ⟨70623, 5680, 5, 8, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc31_2b : arcOk 31 skip31 2 true ⟨93343, 5680, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc31_3a : arcOk 31 skip31 3 false ⟨99023, 5680, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc31_3b : arcOk 31 skip31 3 true ⟨99023, 5680, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc31_4a : arcOk 31 skip31 4 false ⟨99023, 5680, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc31_4b : arcOk 31 skip31 4 true ⟨99023, 5680, 6, 6, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc31_5a : arcOk 31 skip31 5 false ⟨99023, 5680, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc31_5b : arcOk 31 skip31 5 true ⟨99023, 104703, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc31_6a : arcOk 31 skip31 6 false ⟨104703, 99023, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc31_6b : arcOk 31 skip31 6 true ⟨104703, 99023, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc31_7a : arcOk 31 skip31 7 false ⟨104703, 99023, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc31_7b : arcOk 31 skip31 7 true ⟨104703, 99023, 6, 3, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc31_8a : arcOk 31 skip31 8 false ⟨104703, 99023, 6, 3, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc31_8b : arcOk 31 skip31 8 true ⟨1041350, 104703, 3, 5, 8, 8, 12, 72⟩ = true := by decide +kernel
theorem arc31_9a : arcOk 31 skip31 9 false ⟨517835, 104703, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc31_9b : arcOk 31 skip31 9 true ⟨1041350, 104703, 3, 5, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc31_10a : arcOk 31 skip31 10 false ⟨936647, 104703, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc31_10b : arcOk 31 skip31 10 true ⟨1041350, 104703, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc31_11a : arcOk 31 skip31 11 false ⟨1146053, 104703, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc31_11b : arcOk 31 skip31 11 true ⟨1146053, 104703, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc31_12a : arcOk 31 skip31 12 false ⟨1146053, 104703, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc31_12b : arcOk 31 skip31 12 true ⟨1250756, 1146053, 2, 1, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc31_13a : arcOk 31 skip31 13 false ⟨1146053, 104703, 1, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc31_13b : arcOk 31 skip31 13 true ⟨1250756, 1146053, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail31a : tailOk 31 skip31 false 104703 99023 = true := by decide +kernel
theorem tail31b : tailOk 31 skip31 true 104703 99023 = true := by decide +kernel
theorem swept31 : Swept 31 skip31 := ⟨⟨_, (.cons arc31_0a arc31_0b (.cons arc31_1a arc31_1b (.cons arc31_2a arc31_2b (.cons arc31_3a arc31_3b (.cons
  arc31_4a arc31_4b (.cons arc31_5a arc31_5b (.cons arc31_6a arc31_6b (.cons arc31_7a arc31_7b (.cons arc31_8a arc31_8b (.cons arc31_9a arc31_9b
  (.cons arc31_10a arc31_10b (.cons arc31_11a arc31_11b (.cons arc31_12a arc31_12b (.cons arc31_13a arc31_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail31a⟩, ⟨_, _, tail31b⟩⟩

theorem sweeps39 : ∀ t, 30 ≤ t → t < 32 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 30 ∨ t = 31 := by omega
  rcases h with rfl | rfl
  · exact swept30
  · exact swept31

end AsIf.Tanf
