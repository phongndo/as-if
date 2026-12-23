import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 32 ≤ t < 36: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc32_0a : arcOk 32 skip32 0 false ⟨93343, 2840, 6, 8, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc32_0b : arcOk 32 skip32 0 true ⟨93343, 2840, 6, 8, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc32_1a : arcOk 32 skip32 1 false ⟨93343, 2840, 5, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc32_1b : arcOk 32 skip32 1 true ⟨99023, 2840, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc32_2a : arcOk 32 skip32 2 false ⟨101863, 2840, 5, 8, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc32_2b : arcOk 32 skip32 2 true ⟨101863, 2840, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc32_3a : arcOk 32 skip32 3 false ⟨101863, 2840, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc32_3b : arcOk 32 skip32 3 true ⟨101863, 2840, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc32_4a : arcOk 32 skip32 4 false ⟨101863, 2840, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc32_4b : arcOk 32 skip32 4 true ⟨101863, 2840, 6, 6, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc32_5a : arcOk 32 skip32 5 false ⟨101863, 2840, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc32_5b : arcOk 32 skip32 5 true ⟨101863, 104703, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc32_6a : arcOk 32 skip32 6 false ⟨101863, 104703, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc32_6b : arcOk 32 skip32 6 true ⟨104703, 101863, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc32_7a : arcOk 32 skip32 7 false ⟨104703, 101863, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc32_7b : arcOk 32 skip32 7 true ⟨520675, 104703, 4, 5, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc32_8a : arcOk 32 skip32 8 false ⟨311269, 104703, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc32_8b : arcOk 32 skip32 8 true ⟨520675, 104703, 4, 5, 11, 11, 11, 72⟩ = true := by decide +kernel
theorem arc32_9a : arcOk 32 skip32 9 false ⟨520675, 104703, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc32_9b : arcOk 32 skip32 9 true ⟨520675, 104703, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc32_10a : arcOk 32 skip32 10 false ⟨520675, 104703, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc32_10b : arcOk 32 skip32 10 true ⟨625378, 520675, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc32_11a : arcOk 32 skip32 11 false ⟨625378, 520675, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc32_11b : arcOk 32 skip32 11 true ⟨625378, 520675, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc32_12a : arcOk 32 skip32 12 false ⟨625378, 520675, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc32_12b : arcOk 32 skip32 12 true ⟨625378, 520675, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc32_13a : arcOk 32 skip32 13 false ⟨625378, 1146053, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc32_13b : arcOk 32 skip32 13 true ⟨625378, 520675, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail32a : tailOk 32 skip32 false 104703 101863 = true := by decide +kernel
theorem tail32b : tailOk 32 skip32 true 104703 101863 = true := by decide +kernel
theorem swept32 : Swept 32 skip32 := ⟨⟨_, (.cons arc32_0a arc32_0b (.cons arc32_1a arc32_1b (.cons arc32_2a arc32_2b (.cons arc32_3a arc32_3b (.cons
  arc32_4a arc32_4b (.cons arc32_5a arc32_5b (.cons arc32_6a arc32_6b (.cons arc32_7a arc32_7b (.cons arc32_8a arc32_8b (.cons arc32_9a arc32_9b
  (.cons arc32_10a arc32_10b (.cons arc32_11a arc32_11b (.cons arc32_12a arc32_12b (.cons arc32_13a arc32_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail32a⟩, ⟨_, _, tail32b⟩⟩

theorem arc33_0a : arcOk 33 skip33 0 false ⟨100443, 1420, 6, 8, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc33_0b : arcOk 33 skip33 0 true ⟨100443, 1420, 6, 8, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc33_1a : arcOk 33 skip33 1 false ⟨103283, 1420, 5, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc33_1b : arcOk 33 skip33 1 true ⟨103283, 1420, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc33_2a : arcOk 33 skip33 2 false ⟨103283, 1420, 5, 8, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc33_2b : arcOk 33 skip33 2 true ⟨103283, 1420, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc33_3a : arcOk 33 skip33 3 false ⟨103283, 1420, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc33_3b : arcOk 33 skip33 3 true ⟨103283, 1420, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc33_4a : arcOk 33 skip33 4 false ⟨103283, 1420, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc33_4b : arcOk 33 skip33 4 true ⟨103283, 1420, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc33_5a : arcOk 33 skip33 5 false ⟨103283, 1420, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc33_5b : arcOk 33 skip33 5 true ⟨103283, 104703, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc33_6a : arcOk 33 skip33 6 false ⟨103283, 104703, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc33_6b : arcOk 33 skip33 6 true ⟨103283, 104703, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc33_7a : arcOk 33 skip33 7 false ⟨207986, 104703, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc33_7b : arcOk 33 skip33 7 true ⟨104703, 207986, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc33_8a : arcOk 33 skip33 8 false ⟨207986, 104703, 4, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc33_8b : arcOk 33 skip33 8 true ⟨312689, 207986, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc33_9a : arcOk 33 skip33 9 false ⟨312689, 207986, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc33_9b : arcOk 33 skip33 9 true ⟨312689, 207986, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc33_10a : arcOk 33 skip33 10 false ⟨312689, 207986, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc33_10b : arcOk 33 skip33 10 true ⟨312689, 207986, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc33_11a : arcOk 33 skip33 11 false ⟨312689, 207986, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc33_11b : arcOk 33 skip33 11 true ⟨312689, 520675, 4, 1, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc33_12a : arcOk 33 skip33 12 false ⟨312689, 833364, 4, 1, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc33_12b : arcOk 33 skip33 12 true ⟨3960254, 312689, 1, 3, 7, 7, 16, 77⟩ = true := by decide +kernel
theorem arc33_13a : arcOk 33 skip33 13 false ⟨312689, 207986, 4, 0, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc33_13b : arcOk 33 skip33 13 true ⟨3960254, 312689, 1, 3, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail33a : tailOk 33 skip33 false 312689 207986 = true := by decide +kernel
theorem tail33b : tailOk 33 skip33 true 312689 207986 = true := by decide +kernel
theorem swept33 : Swept 33 skip33 := ⟨⟨_, (.cons arc33_0a arc33_0b (.cons arc33_1a arc33_1b (.cons arc33_2a arc33_2b (.cons arc33_3a arc33_3b (.cons
  arc33_4a arc33_4b (.cons arc33_5a arc33_5b (.cons arc33_6a arc33_6b (.cons arc33_7a arc33_7b (.cons arc33_8a arc33_8b (.cons arc33_9a arc33_9b
  (.cons arc33_10a arc33_10b (.cons arc33_11a arc33_11b (.cons arc33_12a arc33_12b (.cons arc33_13a arc33_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail33a⟩, ⟨_, _, tail33b⟩⟩

theorem arc34_0a : arcOk 34 skip34 0 false ⟨103993, 710, 4, 9, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc34_0b : arcOk 34 skip34 0 true ⟨103993, 710, 4, 9, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc34_1a : arcOk 34 skip34 1 false ⟨103993, 710, 4, 9, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc34_1b : arcOk 34 skip34 1 true ⟨103993, 710, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc34_2a : arcOk 34 skip34 2 false ⟨103993, 710, 5, 8, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc34_2b : arcOk 34 skip34 2 true ⟨103993, 710, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc34_3a : arcOk 34 skip34 3 false ⟨103993, 710, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc34_3b : arcOk 34 skip34 3 true ⟨103993, 710, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc34_4a : arcOk 34 skip34 4 false ⟨103993, 710, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc34_4b : arcOk 34 skip34 4 true ⟨103993, 710, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc34_5a : arcOk 34 skip34 5 false ⟨103993, 710, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc34_5b : arcOk 34 skip34 5 true ⟨103993, 710, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc34_6a : arcOk 34 skip34 6 false ⟨103993, 710, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc34_6b : arcOk 34 skip34 6 true ⟨104703, 103993, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc34_7a : arcOk 34 skip34 7 false ⟨208696, 103993, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc34_7b : arcOk 34 skip34 7 true ⟨103993, 208696, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc34_8a : arcOk 34 skip34 8 false ⟨312689, 103993, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc34_8b : arcOk 34 skip34 8 true ⟨312689, 103993, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc34_9a : arcOk 34 skip34 9 false ⟨312689, 103993, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc34_9b : arcOk 34 skip34 9 true ⟨312689, 103993, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc34_10a : arcOk 34 skip34 10 false ⟨312689, 103993, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc34_10b : arcOk 34 skip34 10 true ⟨312689, 416682, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc34_11a : arcOk 34 skip34 11 false ⟨312689, 416682, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc34_11b : arcOk 34 skip34 11 true ⟨1980127, 312689, 2, 3, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc34_12a : arcOk 34 skip34 12 false ⟨1354749, 312689, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc34_12b : arcOk 34 skip34 12 true ⟨1980127, 312689, 2, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc34_13a : arcOk 34 skip34 13 false ⟨1980127, 312689, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc34_13b : arcOk 34 skip34 13 true ⟨1980127, 312689, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail34a : tailOk 34 skip34 false 312689 103993 = true := by decide +kernel
theorem tail34b : tailOk 34 skip34 true 312689 103993 = true := by decide +kernel
theorem swept34 : Swept 34 skip34 := ⟨⟨_, (.cons arc34_0a arc34_0b (.cons arc34_1a arc34_1b (.cons arc34_2a arc34_2b (.cons arc34_3a arc34_3b (.cons
  arc34_4a arc34_4b (.cons arc34_5a arc34_5b (.cons arc34_6a arc34_6b (.cons arc34_7a arc34_7b (.cons arc34_8a arc34_8b (.cons arc34_9a arc34_9b
  (.cons arc34_10a arc34_10b (.cons arc34_11a arc34_11b (.cons arc34_12a arc34_12b (.cons arc34_13a arc34_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail34a⟩, ⟨_, _, tail34b⟩⟩

theorem arc35_0a : arcOk 35 skip35 0 false ⟨103993, 355, 6, 8, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc35_0b : arcOk 35 skip35 0 true ⟨103993, 355, 5, 8, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc35_1a : arcOk 35 skip35 1 false ⟨103993, 355, 5, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc35_1b : arcOk 35 skip35 1 true ⟨103993, 355, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc35_2a : arcOk 35 skip35 2 false ⟨103993, 355, 5, 8, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc35_2b : arcOk 35 skip35 2 true ⟨103993, 355, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc35_3a : arcOk 35 skip35 3 false ⟨103993, 355, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc35_3b : arcOk 35 skip35 3 true ⟨103993, 355, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc35_4a : arcOk 35 skip35 4 false ⟨103993, 355, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc35_4b : arcOk 35 skip35 4 true ⟨103993, 355, 6, 6, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc35_5a : arcOk 35 skip35 5 false ⟨103993, 355, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc35_5b : arcOk 35 skip35 5 true ⟨103993, 104348, 5, 5, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc35_6a : arcOk 35 skip35 6 false ⟨103993, 104348, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc35_6b : arcOk 35 skip35 6 true ⟨103993, 104348, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc35_7a : arcOk 35 skip35 7 false ⟨208341, 104348, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc35_7b : arcOk 35 skip35 7 true ⟨208341, 104348, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc35_8a : arcOk 35 skip35 8 false ⟨208341, 104348, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc35_8b : arcOk 35 skip35 8 true ⟨312689, 208341, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc35_9a : arcOk 35 skip35 9 false ⟨312689, 208341, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc35_9b : arcOk 35 skip35 9 true ⟨312689, 208341, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc35_10a : arcOk 35 skip35 10 false ⟨312689, 208341, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc35_10b : arcOk 35 skip35 10 true ⟨833719, 312689, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc35_11a : arcOk 35 skip35 11 false ⟨833719, 312689, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc35_11b : arcOk 35 skip35 11 true ⟨833719, 312689, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc35_12a : arcOk 35 skip35 12 false ⟨833719, 312689, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc35_12b : arcOk 35 skip35 12 true ⟨1146408, 833719, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc35_13a : arcOk 35 skip35 13 false ⟨1146408, 833719, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc35_13b : arcOk 35 skip35 13 true ⟨1146408, 833719, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail35a : tailOk 35 skip35 false 312689 208341 = true := by decide +kernel
theorem tail35b : tailOk 35 skip35 true 312689 208341 = true := by decide +kernel
theorem swept35 : Swept 35 skip35 := ⟨⟨_, (.cons arc35_0a arc35_0b (.cons arc35_1a arc35_1b (.cons arc35_2a arc35_2b (.cons arc35_3a arc35_3b (.cons
  arc35_4a arc35_4b (.cons arc35_5a arc35_5b (.cons arc35_6a arc35_6b (.cons arc35_7a arc35_7b (.cons arc35_8a arc35_8b (.cons arc35_9a arc35_9b
  (.cons arc35_10a arc35_10b (.cons arc35_11a arc35_11b (.cons arc35_12a arc35_12b (.cons arc35_13a arc35_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail35a⟩, ⟨_, _, tail35b⟩⟩

theorem sweeps9 : ∀ t, 32 ≤ t → t < 36 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 32 ∨ t = 33 ∨ t = 34 ∨ t = 35 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept32
  · exact swept33
  · exact swept34
  · exact swept35

end AsIf.Tanf
