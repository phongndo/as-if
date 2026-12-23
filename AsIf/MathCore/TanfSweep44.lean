import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 122 ≤ t < 124: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc122_0a : arcOk 122 skip122 0 false ⟨12855, 1757, 8, 5, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc122_0b : arcOk 122 skip122 0 true ⟨12855, 1757, 8, 5, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc122_1a : arcOk 122 skip122 1 false ⟨12855, 1757, 8, 5, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc122_1b : arcOk 122 skip122 1 true ⟨12855, 1757, 8, 5, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc122_2a : arcOk 122 skip122 2 false ⟨12855, 1757, 8, 5, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc122_2b : arcOk 122 skip122 2 true ⟨130307, 12855, 5, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc122_3a : arcOk 122 skip122 3 false ⟨130307, 12855, 5, 7, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc122_3b : arcOk 122 skip122 3 true ⟨130307, 12855, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc122_4a : arcOk 122 skip122 4 false ⟨130307, 12855, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc122_4b : arcOk 122 skip122 4 true ⟨156017, 12855, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc122_5a : arcOk 122 skip122 5 false ⟨156017, 12855, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc122_5b : arcOk 122 skip122 5 true ⟨156017, 12855, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc122_6a : arcOk 122 skip122 6 false ⟨156017, 12855, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc122_6b : arcOk 122 skip122 6 true ⟨156017, 12855, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc122_7a : arcOk 122 skip122 7 false ⟨156017, 12855, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc122_7b : arcOk 122 skip122 7 true ⟨156017, 12855, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc122_8a : arcOk 122 skip122 8 false ⟨156017, 12855, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc122_8b : arcOk 122 skip122 8 true ⟨156017, 12855, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc122_9a : arcOk 122 skip122 9 false ⟨156017, 12855, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc122_9b : arcOk 122 skip122 9 true ⟨156017, 324889, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc122_10a : arcOk 122 skip122 10 false ⟨156017, 480906, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc122_10b : arcOk 122 skip122 10 true ⟨1885059, 156017, 2, 4, 8, 8, 14, 72⟩ = true := by decide +kernel
theorem arc122_11a : arcOk 122 skip122 11 false ⟨1260991, 156017, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc122_11b : arcOk 122 skip122 11 true ⟨1885059, 156017, 2, 4, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc122_12a : arcOk 122 skip122 12 false ⟨1885059, 156017, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc122_12b : arcOk 122 skip122 12 true ⟨1885059, 156017, 1, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc122_13a : arcOk 122 skip122 13 false ⟨1885059, 156017, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc122_13b : arcOk 122 skip122 13 true ⟨1885059, 156017, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail122a : tailOk 122 skip122 false 156017 12855 = true := by decide +kernel
theorem tail122b : tailOk 122 skip122 true 156017 12855 = true := by decide +kernel
theorem swept122 : Swept 122 skip122 := ⟨⟨_, (.cons arc122_0a arc122_0b (.cons arc122_1a arc122_1b (.cons arc122_2a arc122_2b (.cons arc122_3a
  arc122_3b (.cons arc122_4a arc122_4b (.cons arc122_5a arc122_5b (.cons arc122_6a arc122_6b (.cons arc122_7a arc122_7b (.cons arc122_8a arc122_8b
  (.cons arc122_9a arc122_9b (.cons arc122_10a arc122_10b (.cons arc122_11a arc122_11b (.cons arc122_12a arc122_12b (.cons arc122_13a arc122_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail122a⟩, ⟨_, _, tail122b⟩⟩

theorem arc123_0a : arcOk 123 skip123 0 false ⟨12855, 7306, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc123_0b : arcOk 123 skip123 0 true ⟨71581, 12855, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc123_1a : arcOk 123 skip123 1 false ⟨33016, 12855, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc123_1b : arcOk 123 skip123 1 true ⟨71581, 12855, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc123_2a : arcOk 123 skip123 2 false ⟨33016, 12855, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc123_2b : arcOk 123 skip123 2 true ⟨71581, 12855, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc123_3a : arcOk 123 skip123 3 false ⟨71581, 12855, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc123_3b : arcOk 123 skip123 3 true ⟨71581, 12855, 6, 7, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc123_4a : arcOk 123 skip123 4 false ⟨71581, 12855, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc123_4b : arcOk 123 skip123 4 true ⟨84436, 71581, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc123_5a : arcOk 123 skip123 5 false ⟨71581, 12855, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc123_5b : arcOk 123 skip123 5 true ⟨84436, 71581, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc123_6a : arcOk 123 skip123 6 false ⟨84436, 71581, 5, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc123_6b : arcOk 123 skip123 6 true ⟨156017, 84436, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc123_7a : arcOk 123 skip123 7 false ⟨156017, 84436, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc123_7b : arcOk 123 skip123 7 true ⟨156017, 84436, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc123_8a : arcOk 123 skip123 8 false ⟨156017, 84436, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc123_8b : arcOk 123 skip123 8 true ⟨156017, 240453, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc123_9a : arcOk 123 skip123 9 false ⟨156017, 240453, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc123_9b : arcOk 123 skip123 9 true ⟨552487, 156017, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc123_10a : arcOk 123 skip123 10 false ⟨708504, 156017, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc123_10b : arcOk 123 skip123 10 true ⟨864521, 156017, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc123_11a : arcOk 123 skip123 11 false ⟨864521, 156017, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc123_11b : arcOk 123 skip123 11 true ⟨1020538, 864521, 3, 2, 10, 10, 14, 74⟩ = true := by decide +kernel
theorem arc123_12a : arcOk 123 skip123 12 false ⟨864521, 1020538, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc123_12b : arcOk 123 skip123 12 true ⟨864521, 1020538, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc123_13a : arcOk 123 skip123 13 false ⟨864521, 1020538, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc123_13b : arcOk 123 skip123 13 true ⟨1020538, 864521, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail123a : tailOk 123 skip123 false 156017 84436 = true := by decide +kernel
theorem tail123b : tailOk 123 skip123 true 156017 84436 = true := by decide +kernel
theorem swept123 : Swept 123 skip123 := ⟨⟨_, (.cons arc123_0a arc123_0b (.cons arc123_1a arc123_1b (.cons arc123_2a arc123_2b (.cons arc123_3a
  arc123_3b (.cons arc123_4a arc123_4b (.cons arc123_5a arc123_5b (.cons arc123_6a arc123_6b (.cons arc123_7a arc123_7b (.cons arc123_8a arc123_8b
  (.cons arc123_9a arc123_9b (.cons arc123_10a arc123_10b (.cons arc123_11a arc123_11b (.cons arc123_12a arc123_12b (.cons arc123_13a arc123_13b
  .nil)))))))))))))), rfl⟩, ⟨_, _, tail123a⟩, ⟨_, _, tail123b⟩⟩

theorem sweeps44 : ∀ t, 122 ≤ t → t < 124 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 122 ∨ t = 123 := by omega
  rcases h with rfl | rfl
  · exact swept122
  · exact swept123

end AsIf.Tanf
