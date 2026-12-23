import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 4 ≤ t < 8: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc4_0a : arcOk 4 skip4 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_0b : arcOk 4 skip4 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_1a : arcOk 4 skip4 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_1b : arcOk 4 skip4 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_2a : arcOk 4 skip4 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_2b : arcOk 4 skip4 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_3a : arcOk 4 skip4 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_3b : arcOk 4 skip4 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_4a : arcOk 4 skip4 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_4b : arcOk 4 skip4 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_5a : arcOk 4 skip4 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_5b : arcOk 4 skip4 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_6a : arcOk 4 skip4 6 false ⟨1, 0, 14, 0, 3, 2, 15, 66⟩ = true := by decide +kernel
theorem arc4_6b : arcOk 4 skip4 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_7a : arcOk 4 skip4 7 false ⟨1, 0, 14, 0, 3, 2, 15, 66⟩ = true := by decide +kernel
theorem arc4_7b : arcOk 4 skip4 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_8a : arcOk 4 skip4 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_8b : arcOk 4 skip4 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_9a : arcOk 4 skip4 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_9b : arcOk 4 skip4 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_10a : arcOk 4 skip4 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_10b : arcOk 4 skip4 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_11a : arcOk 4 skip4 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_11b : arcOk 4 skip4 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_12a : arcOk 4 skip4 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_12b : arcOk 4 skip4 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_13a : arcOk 4 skip4 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc4_13b : arcOk 4 skip4 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail4a : tailOk 4 skip4 false 1 0 = true := by decide +kernel
theorem tail4b : tailOk 4 skip4 true 1 0 = true := by decide +kernel
theorem swept4 : Swept 4 skip4 := ⟨⟨_, (.cons arc4_0a arc4_0b (.cons arc4_1a arc4_1b (.cons arc4_2a arc4_2b (.cons arc4_3a arc4_3b (.cons arc4_4a
  arc4_4b (.cons arc4_5a arc4_5b (.cons arc4_6a arc4_6b (.cons arc4_7a arc4_7b (.cons arc4_8a arc4_8b (.cons arc4_9a arc4_9b (.cons arc4_10a arc4_10b
  (.cons arc4_11a arc4_11b (.cons arc4_12a arc4_12b (.cons arc4_13a arc4_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail4a⟩, ⟨_, _, tail4b⟩⟩

theorem arc5_0a : arcOk 5 skip5 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_0b : arcOk 5 skip5 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_1a : arcOk 5 skip5 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_1b : arcOk 5 skip5 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_2a : arcOk 5 skip5 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_2b : arcOk 5 skip5 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_3a : arcOk 5 skip5 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_3b : arcOk 5 skip5 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_4a : arcOk 5 skip5 4 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_4b : arcOk 5 skip5 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_5a : arcOk 5 skip5 5 false ⟨1, 0, 14, 0, 3, 2, 14, 66⟩ = true := by decide +kernel
theorem arc5_5b : arcOk 5 skip5 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_6a : arcOk 5 skip5 6 false ⟨1, 0, 14, 0, 3, 2, 14, 66⟩ = true := by decide +kernel
theorem arc5_6b : arcOk 5 skip5 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_7a : arcOk 5 skip5 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_7b : arcOk 5 skip5 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_8a : arcOk 5 skip5 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_8b : arcOk 5 skip5 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_9a : arcOk 5 skip5 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_9b : arcOk 5 skip5 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_10a : arcOk 5 skip5 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_10b : arcOk 5 skip5 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_11a : arcOk 5 skip5 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_11b : arcOk 5 skip5 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_12a : arcOk 5 skip5 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_12b : arcOk 5 skip5 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_13a : arcOk 5 skip5 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc5_13b : arcOk 5 skip5 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail5a : tailOk 5 skip5 false 1 0 = true := by decide +kernel
theorem tail5b : tailOk 5 skip5 true 1 0 = true := by decide +kernel
theorem swept5 : Swept 5 skip5 := ⟨⟨_, (.cons arc5_0a arc5_0b (.cons arc5_1a arc5_1b (.cons arc5_2a arc5_2b (.cons arc5_3a arc5_3b (.cons arc5_4a
  arc5_4b (.cons arc5_5a arc5_5b (.cons arc5_6a arc5_6b (.cons arc5_7a arc5_7b (.cons arc5_8a arc5_8b (.cons arc5_9a arc5_9b (.cons arc5_10a arc5_10b
  (.cons arc5_11a arc5_11b (.cons arc5_12a arc5_12b (.cons arc5_13a arc5_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail5a⟩, ⟨_, _, tail5b⟩⟩

theorem arc6_0a : arcOk 6 skip6 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_0b : arcOk 6 skip6 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_1a : arcOk 6 skip6 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_1b : arcOk 6 skip6 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_2a : arcOk 6 skip6 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_2b : arcOk 6 skip6 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_3a : arcOk 6 skip6 3 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_3b : arcOk 6 skip6 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_4a : arcOk 6 skip6 4 false ⟨1, 0, 14, 0, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc6_4b : arcOk 6 skip6 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_5a : arcOk 6 skip6 5 false ⟨1, 0, 14, 0, 3, 2, 13, 66⟩ = true := by decide +kernel
theorem arc6_5b : arcOk 6 skip6 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_6a : arcOk 6 skip6 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_6b : arcOk 6 skip6 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_7a : arcOk 6 skip6 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_7b : arcOk 6 skip6 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_8a : arcOk 6 skip6 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_8b : arcOk 6 skip6 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_9a : arcOk 6 skip6 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_9b : arcOk 6 skip6 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_10a : arcOk 6 skip6 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_10b : arcOk 6 skip6 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_11a : arcOk 6 skip6 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_11b : arcOk 6 skip6 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_12a : arcOk 6 skip6 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_12b : arcOk 6 skip6 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_13a : arcOk 6 skip6 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc6_13b : arcOk 6 skip6 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail6a : tailOk 6 skip6 false 1 0 = true := by decide +kernel
theorem tail6b : tailOk 6 skip6 true 1 0 = true := by decide +kernel
theorem swept6 : Swept 6 skip6 := ⟨⟨_, (.cons arc6_0a arc6_0b (.cons arc6_1a arc6_1b (.cons arc6_2a arc6_2b (.cons arc6_3a arc6_3b (.cons arc6_4a
  arc6_4b (.cons arc6_5a arc6_5b (.cons arc6_6a arc6_6b (.cons arc6_7a arc6_7b (.cons arc6_8a arc6_8b (.cons arc6_9a arc6_9b (.cons arc6_10a arc6_10b
  (.cons arc6_11a arc6_11b (.cons arc6_12a arc6_12b (.cons arc6_13a arc6_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail6a⟩, ⟨_, _, tail6b⟩⟩

theorem arc7_0a : arcOk 7 skip7 0 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_0b : arcOk 7 skip7 0 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_1a : arcOk 7 skip7 1 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_1b : arcOk 7 skip7 1 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_2a : arcOk 7 skip7 2 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_2b : arcOk 7 skip7 2 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_3a : arcOk 7 skip7 3 false ⟨1, 0, 14, 0, 3, 2, 12, 68⟩ = true := by decide +kernel
theorem arc7_3b : arcOk 7 skip7 3 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_4a : arcOk 7 skip7 4 false ⟨1, 0, 14, 0, 4, 2, 12, 67⟩ = true := by decide +kernel
theorem arc7_4b : arcOk 7 skip7 4 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_5a : arcOk 7 skip7 5 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_5b : arcOk 7 skip7 5 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_6a : arcOk 7 skip7 6 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_6b : arcOk 7 skip7 6 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_7a : arcOk 7 skip7 7 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_7b : arcOk 7 skip7 7 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_8a : arcOk 7 skip7 8 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_8b : arcOk 7 skip7 8 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_9a : arcOk 7 skip7 9 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_9b : arcOk 7 skip7 9 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_10a : arcOk 7 skip7 10 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_10b : arcOk 7 skip7 10 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_11a : arcOk 7 skip7 11 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_11b : arcOk 7 skip7 11 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_12a : arcOk 7 skip7 12 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_12b : arcOk 7 skip7 12 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_13a : arcOk 7 skip7 13 false ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem arc7_13b : arcOk 7 skip7 13 true ⟨1, 0, 0, 0, 1, 1, 4, 66⟩ = true := by decide +kernel
theorem tail7a : tailOk 7 skip7 false 1 0 = true := by decide +kernel
theorem tail7b : tailOk 7 skip7 true 1 0 = true := by decide +kernel
theorem swept7 : Swept 7 skip7 := ⟨⟨_, (.cons arc7_0a arc7_0b (.cons arc7_1a arc7_1b (.cons arc7_2a arc7_2b (.cons arc7_3a arc7_3b (.cons arc7_4a
  arc7_4b (.cons arc7_5a arc7_5b (.cons arc7_6a arc7_6b (.cons arc7_7a arc7_7b (.cons arc7_8a arc7_8b (.cons arc7_9a arc7_9b (.cons arc7_10a arc7_10b
  (.cons arc7_11a arc7_11b (.cons arc7_12a arc7_12b (.cons arc7_13a arc7_13b .nil)))))))))))))), rfl⟩, ⟨_, _, tail7a⟩, ⟨_, _, tail7b⟩⟩

theorem sweeps2 : ∀ t, 4 ≤ t → t < 8 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept4
  · exact swept5
  · exact swept6
  · exact swept7

end AsIf.Tanf
