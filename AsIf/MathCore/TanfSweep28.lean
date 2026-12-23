import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 108 ≤ t < 112: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc108_0a : arcOk 108 skip108 0 false ⟨14686, 4737, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc108_0b : arcOk 108 skip108 0 true ⟨48795, 14686, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc108_1a : arcOk 108 skip108 1 false ⟨34109, 14686, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc108_1b : arcOk 108 skip108 1 true ⟨48795, 14686, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc108_2a : arcOk 108 skip108 2 false ⟨48795, 14686, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc108_2b : arcOk 108 skip108 2 true ⟨48795, 14686, 7, 5, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc108_3a : arcOk 108 skip108 3 false ⟨48795, 14686, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc108_3b : arcOk 108 skip108 3 true ⟨48795, 14686, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc108_4a : arcOk 108 skip108 4 false ⟨48795, 14686, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc108_4b : arcOk 108 skip108 4 true ⟨48795, 14686, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc108_5a : arcOk 108 skip108 5 false ⟨48795, 14686, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc108_5b : arcOk 108 skip108 5 true ⟨48795, 14686, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc108_6a : arcOk 108 skip108 6 false ⟨48795, 14686, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc108_6b : arcOk 108 skip108 6 true ⟨307456, 48795, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc108_7a : arcOk 108 skip108 7 false ⟨307456, 48795, 4, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc108_7b : arcOk 108 skip108 7 true ⟨453841, 48795, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc108_8a : arcOk 108 skip108 8 false ⟨453841, 48795, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc108_8b : arcOk 108 skip108 8 true ⟨551431, 48795, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc108_9a : arcOk 108 skip108 9 false ⟨551431, 48795, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc108_9b : arcOk 108 skip108 9 true ⟨551431, 48795, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc108_10a : arcOk 108 skip108 10 false ⟨551431, 48795, 2, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc108_10b : arcOk 108 skip108 10 true ⟨600226, 551431, 3, 2, 7, 7, 14, 77⟩ = true := by decide +kernel
theorem arc108_11a : arcOk 108 skip108 11 false ⟨551431, 48795, 3, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc108_11b : arcOk 108 skip108 11 true ⟨600226, 551431, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc108_12a : arcOk 108 skip108 12 false ⟨600226, 551431, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc108_12b : arcOk 108 skip108 12 true ⟨1151657, 600226, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc108_13a : arcOk 108 skip108 13 false ⟨1751883, 600226, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc108_13b : arcOk 108 skip108 13 true ⟨1751883, 600226, 2, 1, 10, 10, 16, 74⟩ = true := by decide +kernel
theorem tail108a : tailOk 108 skip108 false 48795 14686 = true := by decide +kernel
theorem tail108b : tailOk 108 skip108 true 48795 14686 = true := by decide +kernel
theorem swept108 : Swept 108 skip108 := ⟨⟨_, (.cons arc108_0a arc108_0b (.cons arc108_1a arc108_1b (.cons arc108_2a arc108_2b (.cons arc108_3a
  arc108_3b (.cons arc108_4a arc108_4b (.cons arc108_5a arc108_5b (.cons arc108_6a arc108_6b (.cons arc108_7a arc108_7b (.cons arc108_8a arc108_8b
  (.cons arc108_9a arc108_9b (.cons arc108_10a arc108_10b (.cons arc108_11a arc108_11b (.cons arc108_12a arc108_12b (.cons arc108_13a arc108_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail108a⟩, ⟨_, _, tail108b⟩⟩

theorem arc109_0a : arcOk 109 skip109 0 false ⟨48795, 7343, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc109_0b : arcOk 109 skip109 0 true ⟨48795, 7343, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc109_1a : arcOk 109 skip109 1 false ⟨41452, 7343, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc109_1b : arcOk 109 skip109 1 true ⟨48795, 7343, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc109_2a : arcOk 109 skip109 2 false ⟨41452, 7343, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc109_2b : arcOk 109 skip109 2 true ⟨48795, 7343, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc109_3a : arcOk 109 skip109 3 false ⟨48795, 7343, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc109_3b : arcOk 109 skip109 3 true ⟨48795, 7343, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc109_4a : arcOk 109 skip109 4 false ⟨48795, 7343, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc109_4b : arcOk 109 skip109 4 true ⟨48795, 7343, 7, 5, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc109_5a : arcOk 109 skip109 5 false ⟨48795, 7343, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc109_5b : arcOk 109 skip109 5 true ⟨153728, 48795, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc109_6a : arcOk 109 skip109 6 false ⟨153728, 48795, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc109_6b : arcOk 109 skip109 6 true ⟨251318, 48795, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc109_7a : arcOk 109 skip109 7 false ⟨251318, 48795, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc109_7b : arcOk 109 skip109 7 true ⟨251318, 48795, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc109_8a : arcOk 109 skip109 8 false ⟨251318, 48795, 4, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc109_8b : arcOk 109 skip109 8 true ⟨300113, 251318, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc109_9a : arcOk 109 skip109 9 false ⟨300113, 251318, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc109_9b : arcOk 109 skip109 9 true ⟨300113, 251318, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc109_10a : arcOk 109 skip109 10 false ⟨300113, 251318, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc109_10b : arcOk 109 skip109 10 true ⟨300113, 551431, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc109_11a : arcOk 109 skip109 11 false ⟨300113, 551431, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc109_11b : arcOk 109 skip109 11 true ⟨1151657, 300113, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc109_12a : arcOk 109 skip109 12 false ⟨1451770, 300113, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc109_12b : arcOk 109 skip109 12 true ⟨1751883, 300113, 2, 2, 10, 10, 15, 74⟩ = true := by decide +kernel
theorem arc109_13a : arcOk 109 skip109 13 false ⟨1751883, 300113, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc109_13b : arcOk 109 skip109 13 true ⟨1751883, 300113, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail109a : tailOk 109 skip109 false 300113 251318 = true := by decide +kernel
theorem tail109b : tailOk 109 skip109 true 300113 251318 = true := by decide +kernel
theorem swept109 : Swept 109 skip109 := ⟨⟨_, (.cons arc109_0a arc109_0b (.cons arc109_1a arc109_1b (.cons arc109_2a arc109_2b (.cons arc109_3a
  arc109_3b (.cons arc109_4a arc109_4b (.cons arc109_5a arc109_5b (.cons arc109_6a arc109_6b (.cons arc109_7a arc109_7b (.cons arc109_8a arc109_8b
  (.cons arc109_9a arc109_9b (.cons arc109_10a arc109_10b (.cons arc109_11a arc109_11b (.cons arc109_12a arc109_12b (.cons arc109_13a arc109_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail109a⟩, ⟨_, _, tail109b⟩⟩

theorem arc110_0a : arcOk 110 skip110 0 false ⟨20726, 7343, 7, 7, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc110_0b : arcOk 110 skip110 0 true ⟨20726, 7343, 7, 7, 10, 9, 4, 69⟩ = true := by decide +kernel
theorem arc110_1a : arcOk 110 skip110 1 false ⟨20726, 28069, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc110_1b : arcOk 110 skip110 1 true ⟨48795, 28069, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc110_2a : arcOk 110 skip110 2 false ⟨20726, 28069, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc110_2b : arcOk 110 skip110 2 true ⟨48795, 28069, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc110_3a : arcOk 110 skip110 3 false ⟨20726, 28069, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc110_3b : arcOk 110 skip110 3 true ⟨76864, 48795, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc110_4a : arcOk 110 skip110 4 false ⟨76864, 48795, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc110_4b : arcOk 110 skip110 4 true ⟨125659, 48795, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc110_5a : arcOk 110 skip110 5 false ⟨76864, 48795, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc110_5b : arcOk 110 skip110 5 true ⟨48795, 125659, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc110_6a : arcOk 110 skip110 6 false ⟨48795, 125659, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc110_6b : arcOk 110 skip110 6 true ⟨125659, 48795, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc110_7a : arcOk 110 skip110 7 false ⟨174454, 125659, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc110_7b : arcOk 110 skip110 7 true ⟨300113, 125659, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc110_8a : arcOk 110 skip110 8 false ⟨300113, 125659, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc110_8b : arcOk 110 skip110 8 true ⟨300113, 125659, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc110_9a : arcOk 110 skip110 9 false ⟨300113, 125659, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc110_9b : arcOk 110 skip110 9 true ⟨300113, 425772, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc110_10a : arcOk 110 skip110 10 false ⟨300113, 425772, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc110_10b : arcOk 110 skip110 10 true ⟨725885, 300113, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc110_11a : arcOk 110 skip110 11 false ⟨725885, 300113, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc110_11b : arcOk 110 skip110 11 true ⟨725885, 1025998, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc110_12a : arcOk 110 skip110 12 false ⟨725885, 1025998, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc110_12b : arcOk 110 skip110 12 true ⟨1025998, 725885, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc110_13a : arcOk 110 skip110 13 false ⟨1025998, 725885, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc110_13b : arcOk 110 skip110 13 true ⟨1025998, 1751883, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail110a : tailOk 110 skip110 false 300113 125659 = true := by decide +kernel
theorem tail110b : tailOk 110 skip110 true 300113 125659 = true := by decide +kernel
theorem swept110 : Swept 110 skip110 := ⟨⟨_, (.cons arc110_0a arc110_0b (.cons arc110_1a arc110_1b (.cons arc110_2a arc110_2b (.cons arc110_3a
  arc110_3b (.cons arc110_4a arc110_4b (.cons arc110_5a arc110_5b (.cons arc110_6a arc110_6b (.cons arc110_7a arc110_7b (.cons arc110_8a arc110_8b
  (.cons arc110_9a arc110_9b (.cons arc110_10a arc110_10b (.cons arc110_11a arc110_11b (.cons arc110_12a arc110_12b (.cons arc110_13a arc110_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail110a⟩, ⟨_, _, tail110b⟩⟩

theorem arc111_0a : arcOk 111 skip111 0 false ⟨38432, 10363, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc111_0b : arcOk 111 skip111 0 true ⟨38432, 10363, 7, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc111_1a : arcOk 111 skip111 1 false ⟨38432, 10363, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc111_1b : arcOk 111 skip111 1 true ⟨38432, 10363, 7, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc111_2a : arcOk 111 skip111 2 false ⟨38432, 10363, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc111_2b : arcOk 111 skip111 2 true ⟨38432, 10363, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc111_3a : arcOk 111 skip111 3 false ⟨10363, 38432, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc111_3b : arcOk 111 skip111 3 true ⟨87227, 38432, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc111_4a : arcOk 111 skip111 4 false ⟨87227, 38432, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc111_4b : arcOk 111 skip111 4 true ⟨87227, 38432, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc111_5a : arcOk 111 skip111 5 false ⟨87227, 38432, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc111_5b : arcOk 111 skip111 5 true ⟨87227, 38432, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc111_6a : arcOk 111 skip111 6 false ⟨87227, 38432, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc111_6b : arcOk 111 skip111 6 true ⟨212886, 87227, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc111_7a : arcOk 111 skip111 7 false ⟨212886, 87227, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc111_7b : arcOk 111 skip111 7 true ⟨212886, 87227, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc111_8a : arcOk 111 skip111 8 false ⟨212886, 87227, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc111_8b : arcOk 111 skip111 8 true ⟨512999, 212886, 4, 4, 8, 8, 12, 72⟩ = true := by decide +kernel
theorem arc111_9a : arcOk 111 skip111 9 false ⟨300113, 212886, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc111_9b : arcOk 111 skip111 9 true ⟨512999, 212886, 4, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc111_10a : arcOk 111 skip111 10 false ⟨512999, 212886, 4, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc111_10b : arcOk 111 skip111 10 true ⟨512999, 212886, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc111_11a : arcOk 111 skip111 11 false ⟨512999, 212886, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc111_11b : arcOk 111 skip111 11 true ⟨512999, 725885, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc111_12a : arcOk 111 skip111 12 false ⟨725885, 512999, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc111_12b : arcOk 111 skip111 12 true ⟨1751883, 512999, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc111_13a : arcOk 111 skip111 13 false ⟨1751883, 512999, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc111_13b : arcOk 111 skip111 13 true ⟨2264882, 512999, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail111a : tailOk 111 skip111 false 212886 87227 = true := by decide +kernel
theorem tail111b : tailOk 111 skip111 true 212886 87227 = true := by decide +kernel
theorem swept111 : Swept 111 skip111 := ⟨⟨_, (.cons arc111_0a arc111_0b (.cons arc111_1a arc111_1b (.cons arc111_2a arc111_2b (.cons arc111_3a
  arc111_3b (.cons arc111_4a arc111_4b (.cons arc111_5a arc111_5b (.cons arc111_6a arc111_6b (.cons arc111_7a arc111_7b (.cons arc111_8a arc111_8b
  (.cons arc111_9a arc111_9b (.cons arc111_10a arc111_10b (.cons arc111_11a arc111_11b (.cons arc111_12a arc111_12b (.cons arc111_13a arc111_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail111a⟩, ⟨_, _, tail111b⟩⟩

theorem sweeps28 : ∀ t, 108 ≤ t → t < 112 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 108 ∨ t = 109 ∨ t = 110 ∨ t = 111 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept108
  · exact swept109
  · exact swept110
  · exact swept111

end AsIf.Tanf
