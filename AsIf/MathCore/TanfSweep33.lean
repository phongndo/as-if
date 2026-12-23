import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 128 ≤ t < 132: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc128_0a : arcOk 128 skip128 0 false ⟨27418, 6309, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc128_0b : arcOk 128 skip128 0 true ⟨27418, 6309, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc128_1a : arcOk 128 skip128 1 false ⟨27418, 6309, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc128_1b : arcOk 128 skip128 1 true ⟨27418, 6309, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc128_2a : arcOk 128 skip128 2 false ⟨27418, 6309, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc128_2b : arcOk 128 skip128 2 true ⟨27418, 61145, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc128_3a : arcOk 128 skip128 3 false ⟨27418, 6309, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc128_3b : arcOk 128 skip128 3 true ⟨33727, 27418, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc128_4a : arcOk 128 skip128 4 false ⟨88563, 61145, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc128_4b : arcOk 128 skip128 4 true ⟨149708, 61145, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc128_5a : arcOk 128 skip128 5 false ⟨88563, 61145, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc128_5b : arcOk 128 skip128 5 true ⟨149708, 61145, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc128_6a : arcOk 128 skip128 6 false ⟨149708, 61145, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc128_6b : arcOk 128 skip128 6 true ⟨149708, 61145, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc128_7a : arcOk 128 skip128 7 false ⟨149708, 61145, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc128_7b : arcOk 128 skip128 7 true ⟨149708, 61145, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc128_8a : arcOk 128 skip128 8 false ⟨149708, 61145, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc128_8b : arcOk 128 skip128 8 true ⟨149708, 61145, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc128_9a : arcOk 128 skip128 9 false ⟨149708, 61145, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc128_9b : arcOk 128 skip128 9 true ⟨149708, 510269, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc128_10a : arcOk 128 skip128 10 false ⟨149708, 659977, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc128_10b : arcOk 128 skip128 10 true ⟨1258809, 149708, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc128_11a : arcOk 128 skip128 11 false ⟨1258809, 149708, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc128_11b : arcOk 128 skip128 11 true ⟨1558225, 149708, 2, 3, 10, 10, 14, 74⟩ = true := by decide +kernel
theorem arc128_12a : arcOk 128 skip128 12 false ⟨1558225, 149708, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc128_12b : arcOk 128 skip128 12 true ⟨1558225, 149708, 2, 2, 10, 10, 15, 74⟩ = true := by decide +kernel
theorem arc128_13a : arcOk 128 skip128 13 false ⟨1558225, 149708, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc128_13b : arcOk 128 skip128 13 true ⟨1558225, 149708, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail128a : tailOk 128 skip128 false 149708 61145 = true := by decide +kernel
theorem tail128b : tailOk 128 skip128 true 149708 61145 = true := by decide +kernel
theorem swept128 : Swept 128 skip128 := ⟨⟨_, (.cons arc128_0a arc128_0b (.cons arc128_1a arc128_1b (.cons arc128_2a arc128_2b (.cons arc128_3a
  arc128_3b (.cons arc128_4a arc128_4b (.cons arc128_5a arc128_5b (.cons arc128_6a arc128_6b (.cons arc128_7a arc128_7b (.cons arc128_8a arc128_8b
  (.cons arc128_9a arc128_9b (.cons arc128_10a arc128_10b (.cons arc128_11a arc128_11b (.cons arc128_12a arc128_12b (.cons arc128_13a arc128_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail128a⟩, ⟨_, _, tail128b⟩⟩

theorem arc129_0a : arcOk 129 skip129 0 false ⟨13709, 6309, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc129_0b : arcOk 129 skip129 0 true ⟨33727, 13709, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc129_1a : arcOk 129 skip129 1 false ⟨33727, 13709, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc129_1b : arcOk 129 skip129 1 true ⟨33727, 13709, 6, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc129_2a : arcOk 129 skip129 2 false ⟨33727, 13709, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc129_2b : arcOk 129 skip129 2 true ⟨61145, 13709, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc129_3a : arcOk 129 skip129 3 false ⟨33727, 13709, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc129_3b : arcOk 129 skip129 3 true ⟨61145, 13709, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc129_4a : arcOk 129 skip129 4 false ⟨74854, 61145, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc129_4b : arcOk 129 skip129 4 true ⟨74854, 61145, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc129_5a : arcOk 129 skip129 5 false ⟨74854, 61145, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc129_5b : arcOk 129 skip129 5 true ⟨74854, 61145, 6, 4, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc129_6a : arcOk 129 skip129 6 false ⟨74854, 61145, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc129_6b : arcOk 129 skip129 6 true ⟨74854, 61145, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc129_7a : arcOk 129 skip129 7 false ⟨74854, 61145, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc129_7b : arcOk 129 skip129 7 true ⟨74854, 61145, 6, 3, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc129_8a : arcOk 129 skip129 8 false ⟨74854, 61145, 6, 3, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc129_8b : arcOk 129 skip129 8 true ⟨74854, 510269, 6, 2, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc129_9a : arcOk 129 skip129 9 false ⟨959393, 74854, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc129_9b : arcOk 129 skip129 9 true ⟨1558225, 74854, 2, 5, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc129_10a : arcOk 129 skip129 10 false ⟨1258809, 74854, 2, 5, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc129_10b : arcOk 129 skip129 10 true ⟨1558225, 74854, 2, 4, 10, 10, 13, 74⟩ = true := by decide +kernel
theorem arc129_11a : arcOk 129 skip129 11 false ⟨1558225, 74854, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc129_11b : arcOk 129 skip129 11 true ⟨1558225, 74854, 2, 3, 10, 10, 14, 74⟩ = true := by decide +kernel
theorem arc129_12a : arcOk 129 skip129 12 false ⟨1558225, 74854, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc129_12b : arcOk 129 skip129 12 true ⟨1558225, 74854, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc129_13a : arcOk 129 skip129 13 false ⟨1558225, 74854, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc129_13b : arcOk 129 skip129 13 true ⟨1558225, 74854, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail129a : tailOk 129 skip129 false 74854 61145 = true := by decide +kernel
theorem tail129b : tailOk 129 skip129 true 74854 61145 = true := by decide +kernel
theorem swept129 : Swept 129 skip129 := ⟨⟨_, (.cons arc129_0a arc129_0b (.cons arc129_1a arc129_1b (.cons arc129_2a arc129_2b (.cons arc129_3a
  arc129_3b (.cons arc129_4a arc129_4b (.cons arc129_5a arc129_5b (.cons arc129_6a arc129_6b (.cons arc129_7a arc129_7b (.cons arc129_8a arc129_8b
  (.cons arc129_9a arc129_9b (.cons arc129_10a arc129_10b (.cons arc129_11a arc129_11b (.cons arc129_12a arc129_12b (.cons arc129_13a arc129_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail129a⟩, ⟨_, _, tail129b⟩⟩

theorem arc130_0a : arcOk 130 skip130 0 false ⟨37427, 23718, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc130_0b : arcOk 130 skip130 0 true ⟨37427, 23718, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc130_1a : arcOk 130 skip130 1 false ⟨37427, 23718, 7, 6, 6, 4, 6, 71⟩ = true := by decide +kernel
theorem arc130_1b : arcOk 130 skip130 1 true ⟨37427, 23718, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc130_2a : arcOk 130 skip130 2 false ⟨37427, 23718, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc130_2b : arcOk 130 skip130 2 true ⟨37427, 23718, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc130_3a : arcOk 130 skip130 3 false ⟨37427, 23718, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc130_3b : arcOk 130 skip130 3 true ⟨37427, 23718, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc130_4a : arcOk 130 skip130 4 false ⟨37427, 23718, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc130_4b : arcOk 130 skip130 4 true ⟨37427, 23718, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc130_5a : arcOk 130 skip130 5 false ⟨37427, 23718, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc130_5b : arcOk 130 skip130 5 true ⟨37427, 23718, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc130_6a : arcOk 130 skip130 6 false ⟨37427, 23718, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc130_6b : arcOk 130 skip130 6 true ⟨37427, 23718, 7, 3, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc130_7a : arcOk 130 skip130 7 false ⟨37427, 61145, 7, 3, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc130_7b : arcOk 130 skip130 7 true ⟨37427, 622550, 7, 2, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc130_8a : arcOk 130 skip130 8 false ⟨921966, 37427, 3, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc130_8b : arcOk 130 skip130 8 true ⟨1520798, 37427, 2, 6, 10, 10, 11, 74⟩ = true := by decide +kernel
theorem arc130_9a : arcOk 130 skip130 9 false ⟨1221382, 37427, 2, 6, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc130_9b : arcOk 130 skip130 9 true ⟨1558225, 37427, 2, 5, 10, 10, 12, 74⟩ = true := by decide +kernel
theorem arc130_10a : arcOk 130 skip130 10 false ⟨1558225, 37427, 2, 5, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc130_10b : arcOk 130 skip130 10 true ⟨1558225, 37427, 2, 4, 10, 10, 13, 74⟩ = true := by decide +kernel
theorem arc130_11a : arcOk 130 skip130 11 false ⟨1558225, 37427, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc130_11b : arcOk 130 skip130 11 true ⟨1558225, 37427, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc130_12a : arcOk 130 skip130 12 false ⟨1558225, 37427, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc130_12b : arcOk 130 skip130 12 true ⟨1558225, 37427, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc130_13a : arcOk 130 skip130 13 false ⟨1558225, 37427, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc130_13b : arcOk 130 skip130 13 true ⟨1558225, 1595652, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail130a : tailOk 130 skip130 false 37427 23718 = true := by decide +kernel
theorem tail130b : tailOk 130 skip130 true 37427 23718 = true := by decide +kernel
theorem swept130 : Swept 130 skip130 := ⟨⟨_, (.cons arc130_0a arc130_0b (.cons arc130_1a arc130_1b (.cons arc130_2a arc130_2b (.cons arc130_3a
  arc130_3b (.cons arc130_4a arc130_4b (.cons arc130_5a arc130_5b (.cons arc130_6a arc130_6b (.cons arc130_7a arc130_7b (.cons arc130_8a arc130_8b
  (.cons arc130_9a arc130_9b (.cons arc130_10a arc130_10b (.cons arc130_11a arc130_11b (.cons arc130_12a arc130_12b (.cons arc130_13a arc130_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail130a⟩, ⟨_, _, tail130b⟩⟩

theorem arc131_0a : arcOk 131 skip131 0 false ⟨37427, 11859, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc131_0b : arcOk 131 skip131 0 true ⟨37427, 11859, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc131_1a : arcOk 131 skip131 1 false ⟨37427, 11859, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc131_1b : arcOk 131 skip131 1 true ⟨37427, 11859, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc131_2a : arcOk 131 skip131 2 false ⟨37427, 11859, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc131_2b : arcOk 131 skip131 2 true ⟨37427, 11859, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc131_3a : arcOk 131 skip131 3 false ⟨37427, 11859, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc131_3b : arcOk 131 skip131 3 true ⟨37427, 11859, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc131_4a : arcOk 131 skip131 4 false ⟨37427, 11859, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc131_4b : arcOk 131 skip131 4 true ⟨37427, 11859, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc131_5a : arcOk 131 skip131 5 false ⟨37427, 11859, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc131_5b : arcOk 131 skip131 5 true ⟨37427, 11859, 7, 4, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc131_6a : arcOk 131 skip131 6 false ⟨37427, 49286, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc131_6b : arcOk 131 skip131 6 true ⟨37427, 311275, 7, 3, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc131_7a : arcOk 131 skip131 7 false ⟨460983, 37427, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc131_7b : arcOk 131 skip131 7 true ⟨760399, 37427, 3, 6, 10, 10, 10, 74⟩ = true := by decide +kernel
theorem arc131_8a : arcOk 131 skip131 8 false ⟨610691, 37427, 3, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc131_8b : arcOk 131 skip131 8 true ⟨685545, 37427, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc131_9a : arcOk 131 skip131 9 false ⟨760399, 37427, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc131_9b : arcOk 131 skip131 9 true ⟨760399, 37427, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc131_10a : arcOk 131 skip131 10 false ⟨760399, 37427, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc131_10b : arcOk 131 skip131 10 true ⟨760399, 37427, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc131_11a : arcOk 131 skip131 11 false ⟨760399, 37427, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc131_11b : arcOk 131 skip131 11 true ⟨760399, 797826, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc131_12a : arcOk 131 skip131 12 false ⟨760399, 797826, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc131_12b : arcOk 131 skip131 12 true ⟨797826, 760399, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc131_13a : arcOk 131 skip131 13 false ⟨797826, 760399, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc131_13b : arcOk 131 skip131 13 true ⟨2356051, 797826, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail131a : tailOk 131 skip131 false 37427 11859 = true := by decide +kernel
theorem tail131b : tailOk 131 skip131 true 37427 11859 = true := by decide +kernel
theorem swept131 : Swept 131 skip131 := ⟨⟨_, (.cons arc131_0a arc131_0b (.cons arc131_1a arc131_1b (.cons arc131_2a arc131_2b (.cons arc131_3a
  arc131_3b (.cons arc131_4a arc131_4b (.cons arc131_5a arc131_5b (.cons arc131_6a arc131_6b (.cons arc131_7a arc131_7b (.cons arc131_8a arc131_8b
  (.cons arc131_9a arc131_9b (.cons arc131_10a arc131_10b (.cons arc131_11a arc131_11b (.cons arc131_12a arc131_12b (.cons arc131_13a arc131_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail131a⟩, ⟨_, _, tail131b⟩⟩

theorem sweeps33 : ∀ t, 128 ≤ t → t < 132 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 128 ∨ t = 129 ∨ t = 130 ∨ t = 131 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept128
  · exact swept129
  · exact swept130
  · exact swept131

end AsIf.Tanf
