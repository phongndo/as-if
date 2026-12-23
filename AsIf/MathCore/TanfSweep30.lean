import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 116 ≤ t < 120: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc116_0a : arcOk 116 skip116 0 false ⟨100438, 1201, 6, 8, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc116_0b : arcOk 116 skip116 0 true ⟨100438, 1201, 6, 8, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc116_1a : arcOk 116 skip116 1 false ⟨102840, 1201, 5, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc116_1b : arcOk 116 skip116 1 true ⟨102840, 1201, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc116_2a : arcOk 116 skip116 2 false ⟨102840, 1201, 5, 8, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc116_2b : arcOk 116 skip116 2 true ⟨102840, 1201, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc116_3a : arcOk 116 skip116 3 false ⟨102840, 1201, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc116_3b : arcOk 116 skip116 3 true ⟨102840, 1201, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc116_4a : arcOk 116 skip116 4 false ⟨102840, 1201, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc116_4b : arcOk 116 skip116 4 true ⟨102840, 1201, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc116_5a : arcOk 116 skip116 5 false ⟨102840, 1201, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc116_5b : arcOk 116 skip116 5 true ⟨102840, 1201, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc116_6a : arcOk 116 skip116 6 false ⟨102840, 1201, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc116_6b : arcOk 116 skip116 6 true ⟨102840, 1201, 6, 4, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc116_7a : arcOk 116 skip116 7 false ⟨102840, 1201, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc116_7b : arcOk 116 skip116 7 true ⟨102840, 1201, 6, 3, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc116_8a : arcOk 116 skip116 8 false ⟨102840, 1201, 6, 3, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc116_8b : arcOk 116 skip116 8 true ⟨102840, 412561, 6, 2, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc116_9a : arcOk 116 skip116 9 false ⟨618241, 102840, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc116_9b : arcOk 116 skip116 9 true ⟨1029601, 102840, 2, 5, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc116_10a : arcOk 116 skip116 10 false ⟨1029601, 102840, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc116_10b : arcOk 116 skip116 10 true ⟨1132441, 102840, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc116_11a : arcOk 116 skip116 11 false ⟨1235281, 102840, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc116_11b : arcOk 116 skip116 11 true ⟨1235281, 102840, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc116_12a : arcOk 116 skip116 12 false ⟨1235281, 102840, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc116_12b : arcOk 116 skip116 12 true ⟨1235281, 102840, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc116_13a : arcOk 116 skip116 13 false ⟨1235281, 102840, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc116_13b : arcOk 116 skip116 13 true ⟨1235281, 102840, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail116a : tailOk 116 skip116 false 102840 1201 = true := by decide +kernel
theorem tail116b : tailOk 116 skip116 true 102840 1201 = true := by decide +kernel
theorem swept116 : Swept 116 skip116 := ⟨⟨_, (.cons arc116_0a arc116_0b (.cons arc116_1a arc116_1b (.cons arc116_2a arc116_2b (.cons arc116_3a
  arc116_3b (.cons arc116_4a arc116_4b (.cons arc116_5a arc116_5b (.cons arc116_6a arc116_6b (.cons arc116_7a arc116_7b (.cons arc116_8a arc116_8b
  (.cons arc116_9a arc116_9b (.cons arc116_10a arc116_10b (.cons arc116_11a arc116_11b (.cons arc116_12a arc116_12b (.cons arc116_13a arc116_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail116a⟩, ⟨_, _, tail116b⟩⟩

theorem arc117_0a : arcOk 117 skip117 0 false ⟨51420, 1201, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc117_0b : arcOk 117 skip117 0 true ⟨51420, 1201, 7, 7, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc117_1a : arcOk 117 skip117 1 false ⟨51420, 1201, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc117_1b : arcOk 117 skip117 1 true ⟨51420, 1201, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc117_2a : arcOk 117 skip117 2 false ⟨51420, 1201, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc117_2b : arcOk 117 skip117 2 true ⟨51420, 1201, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc117_3a : arcOk 117 skip117 3 false ⟨51420, 1201, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc117_3b : arcOk 117 skip117 3 true ⟨51420, 1201, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc117_4a : arcOk 117 skip117 4 false ⟨51420, 1201, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc117_4b : arcOk 117 skip117 4 true ⟨51420, 1201, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc117_5a : arcOk 117 skip117 5 false ⟨51420, 1201, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc117_5b : arcOk 117 skip117 5 true ⟨51420, 1201, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc117_6a : arcOk 117 skip117 6 false ⟨51420, 1201, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc117_6b : arcOk 117 skip117 6 true ⟨51420, 1201, 7, 3, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc117_7a : arcOk 117 skip117 7 false ⟨51420, 1201, 7, 3, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc117_7b : arcOk 117 skip117 7 true ⟨51420, 412561, 7, 2, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc117_8a : arcOk 117 skip117 8 false ⟨618241, 51420, 3, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc117_8b : arcOk 117 skip117 8 true ⟨1132441, 51420, 2, 6, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc117_9a : arcOk 117 skip117 9 false ⟨1132441, 51420, 2, 6, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc117_9b : arcOk 117 skip117 9 true ⟨1132441, 51420, 2, 5, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc117_10a : arcOk 117 skip117 10 false ⟨1235281, 51420, 2, 5, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc117_10b : arcOk 117 skip117 10 true ⟨1235281, 51420, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc117_11a : arcOk 117 skip117 11 false ⟨1235281, 51420, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc117_11b : arcOk 117 skip117 11 true ⟨1235281, 51420, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc117_12a : arcOk 117 skip117 12 false ⟨1235281, 51420, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc117_12b : arcOk 117 skip117 12 true ⟨1235281, 51420, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc117_13a : arcOk 117 skip117 13 false ⟨1235281, 51420, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc117_13b : arcOk 117 skip117 13 true ⟨1235281, 1286701, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail117a : tailOk 117 skip117 false 51420 1201 = true := by decide +kernel
theorem tail117b : tailOk 117 skip117 true 51420 1201 = true := by decide +kernel
theorem swept117 : Swept 117 skip117 := ⟨⟨_, (.cons arc117_0a arc117_0b (.cons arc117_1a arc117_1b (.cons arc117_2a arc117_2b (.cons arc117_3a
  arc117_3b (.cons arc117_4a arc117_4b (.cons arc117_5a arc117_5b (.cons arc117_6a arc117_6b (.cons arc117_7a arc117_7b (.cons arc117_8a arc117_8b
  (.cons arc117_9a arc117_9b (.cons arc117_10a arc117_10b (.cons arc117_11a arc117_11b (.cons arc117_12a arc117_12b (.cons arc117_13a arc117_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail117a⟩, ⟨_, _, tail117b⟩⟩

theorem arc118_0a : arcOk 118 skip118 0 false ⟨25710, 1201, 8, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc118_0b : arcOk 118 skip118 0 true ⟨25710, 1201, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc118_1a : arcOk 118 skip118 1 false ⟨25710, 1201, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc118_1b : arcOk 118 skip118 1 true ⟨25710, 1201, 8, 5, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc118_2a : arcOk 118 skip118 2 false ⟨25710, 1201, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc118_2b : arcOk 118 skip118 2 true ⟨25710, 1201, 8, 5, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc118_3a : arcOk 118 skip118 3 false ⟨25710, 1201, 8, 4, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc118_3b : arcOk 118 skip118 3 true ⟨25710, 1201, 8, 4, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc118_4a : arcOk 118 skip118 4 false ⟨25710, 1201, 8, 4, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc118_4b : arcOk 118 skip118 4 true ⟨25710, 1201, 8, 3, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc118_5a : arcOk 118 skip118 5 false ⟨25710, 1201, 8, 4, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc118_5b : arcOk 118 skip118 5 true ⟨25710, 1201, 8, 3, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc118_6a : arcOk 118 skip118 6 false ⟨25710, 1201, 8, 3, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc118_6b : arcOk 118 skip118 6 true ⟨25710, 412561, 8, 2, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc118_7a : arcOk 118 skip118 7 false ⟨618241, 25710, 3, 7, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc118_7b : arcOk 118 skip118 7 true ⟨1183861, 25710, 2, 7, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc118_8a : arcOk 118 skip118 8 false ⟨1183861, 25710, 2, 7, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc118_8b : arcOk 118 skip118 8 true ⟨1183861, 25710, 2, 6, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc118_9a : arcOk 118 skip118 9 false ⟨1235281, 25710, 2, 6, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc118_9b : arcOk 118 skip118 9 true ⟨1235281, 25710, 2, 5, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc118_10a : arcOk 118 skip118 10 false ⟨1235281, 25710, 2, 5, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc118_10b : arcOk 118 skip118 10 true ⟨1235281, 25710, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc118_11a : arcOk 118 skip118 11 false ⟨1235281, 25710, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc118_11b : arcOk 118 skip118 11 true ⟨1235281, 25710, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc118_12a : arcOk 118 skip118 12 false ⟨1235281, 25710, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc118_12b : arcOk 118 skip118 12 true ⟨1235281, 25710, 1, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc118_13a : arcOk 118 skip118 13 false ⟨1235281, 25710, 1, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc118_13b : arcOk 118 skip118 13 true ⟨1260991, 1235281, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail118a : tailOk 118 skip118 false 25710 1201 = true := by decide +kernel
theorem tail118b : tailOk 118 skip118 true 25710 1201 = true := by decide +kernel
theorem swept118 : Swept 118 skip118 := ⟨⟨_, (.cons arc118_0a arc118_0b (.cons arc118_1a arc118_1b (.cons arc118_2a arc118_2b (.cons arc118_3a
  arc118_3b (.cons arc118_4a arc118_4b (.cons arc118_5a arc118_5b (.cons arc118_6a arc118_6b (.cons arc118_7a arc118_7b (.cons arc118_8a arc118_8b
  (.cons arc118_9a arc118_9b (.cons arc118_10a arc118_10b (.cons arc118_11a arc118_11b (.cons arc118_12a arc118_12b (.cons arc118_13a arc118_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail118a⟩, ⟨_, _, tail118b⟩⟩

theorem arc119_0a : arcOk 119 skip119 0 false ⟨12855, 1201, 9, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc119_0b : arcOk 119 skip119 0 true ⟨12855, 1201, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc119_1a : arcOk 119 skip119 1 false ⟨12855, 1201, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc119_1b : arcOk 119 skip119 1 true ⟨12855, 1201, 9, 4, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc119_2a : arcOk 119 skip119 2 false ⟨12855, 1201, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc119_2b : arcOk 119 skip119 2 true ⟨12855, 1201, 9, 4, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc119_3a : arcOk 119 skip119 3 false ⟨12855, 1201, 9, 3, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc119_3b : arcOk 119 skip119 3 true ⟨12855, 1201, 9, 3, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc119_4a : arcOk 119 skip119 4 false ⟨12855, 1201, 9, 3, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc119_4b : arcOk 119 skip119 4 true ⟨12855, 1201, 9, 3, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc119_5a : arcOk 119 skip119 5 false ⟨12855, 1201, 9, 3, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc119_5b : arcOk 119 skip119 5 true ⟨618241, 12855, 3, 8, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc119_6a : arcOk 119 skip119 6 false ⟨618241, 12855, 3, 8, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc119_6b : arcOk 119 skip119 6 true ⟨1222426, 12855, 2, 8, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc119_7a : arcOk 119 skip119 7 false ⟨1222426, 12855, 2, 8, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc119_7b : arcOk 119 skip119 7 true ⟨1222426, 12855, 2, 7, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc119_8a : arcOk 119 skip119 8 false ⟨1248136, 12855, 2, 7, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc119_8b : arcOk 119 skip119 8 true ⟨1248136, 12855, 2, 6, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc119_9a : arcOk 119 skip119 9 false ⟨1248136, 12855, 2, 6, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc119_9b : arcOk 119 skip119 9 true ⟨1248136, 12855, 2, 5, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc119_10a : arcOk 119 skip119 10 false ⟨1248136, 12855, 2, 5, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc119_10b : arcOk 119 skip119 10 true ⟨1248136, 12855, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc119_11a : arcOk 119 skip119 11 false ⟨1248136, 12855, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc119_11b : arcOk 119 skip119 11 true ⟨1248136, 12855, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc119_12a : arcOk 119 skip119 12 false ⟨1248136, 12855, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc119_12b : arcOk 119 skip119 12 true ⟨1248136, 12855, 1, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc119_13a : arcOk 119 skip119 13 false ⟨1248136, 12855, 1, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc119_13b : arcOk 119 skip119 13 true ⟨1260991, 1248136, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail119a : tailOk 119 skip119 false 12855 1201 = true := by decide +kernel
theorem tail119b : tailOk 119 skip119 true 12855 1201 = true := by decide +kernel
theorem swept119 : Swept 119 skip119 := ⟨⟨_, (.cons arc119_0a arc119_0b (.cons arc119_1a arc119_1b (.cons arc119_2a arc119_2b (.cons arc119_3a
  arc119_3b (.cons arc119_4a arc119_4b (.cons arc119_5a arc119_5b (.cons arc119_6a arc119_6b (.cons arc119_7a arc119_7b (.cons arc119_8a arc119_8b
  (.cons arc119_9a arc119_9b (.cons arc119_10a arc119_10b (.cons arc119_11a arc119_11b (.cons arc119_12a arc119_12b (.cons arc119_13a arc119_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail119a⟩, ⟨_, _, tail119b⟩⟩

theorem sweeps30 : ∀ t, 116 ≤ t → t < 120 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 116 ∨ t = 117 ∨ t = 118 ∨ t = 119 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept116
  · exact swept117
  · exact swept118
  · exact swept119

end AsIf.Tanf
