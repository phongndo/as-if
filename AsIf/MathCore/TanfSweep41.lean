import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 62 ≤ t < 64: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc62_0a : arcOk 62 skip62 0 false ⟨28954, 2427, 6, 8, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc62_0b : arcOk 62 skip62 0 true ⟨28954, 2427, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc62_1a : arcOk 62 skip62 1 false ⟨28954, 2427, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc62_1b : arcOk 62 skip62 1 true ⟨28954, 2427, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc62_2a : arcOk 62 skip62 2 false ⟨28954, 2427, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc62_2b : arcOk 62 skip62 2 true ⟨60335, 28954, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc62_3a : arcOk 62 skip62 3 false ⟨60335, 28954, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc62_3b : arcOk 62 skip62 3 true ⟨60335, 28954, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc62_4a : arcOk 62 skip62 4 false ⟨60335, 28954, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc62_4b : arcOk 62 skip62 4 true ⟨60335, 28954, 7, 4, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc62_5a : arcOk 62 skip62 5 false ⟨28954, 60335, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc62_5b : arcOk 62 skip62 5 true ⟨60335, 28954, 7, 4, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc62_6a : arcOk 62 skip62 6 false ⟨60335, 28954, 7, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc62_6b : arcOk 62 skip62 6 true ⟨511634, 60335, 4, 6, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc62_7a : arcOk 62 skip62 7 false ⟨511634, 60335, 4, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc62_7b : arcOk 62 skip62 7 true ⟨511634, 60335, 4, 5, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc62_8a : arcOk 62 skip62 8 false ⟨511634, 60335, 4, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc62_8b : arcOk 62 skip62 8 true ⟨511634, 60335, 4, 5, 11, 11, 11, 71⟩ = true := by decide +kernel
theorem arc62_9a : arcOk 62 skip62 9 false ⟨511634, 60335, 4, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc62_9b : arcOk 62 skip62 9 true ⟨511634, 60335, 4, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc62_10a : arcOk 62 skip62 10 false ⟨511634, 60335, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc62_10b : arcOk 62 skip62 10 true ⟨511634, 60335, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc62_11a : arcOk 62 skip62 11 false ⟨511634, 60335, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc62_11b : arcOk 62 skip62 11 true ⟨511634, 571969, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc62_12a : arcOk 62 skip62 12 false ⟨1083603, 511634, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc62_12b : arcOk 62 skip62 12 true ⟨1595237, 511634, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc62_13a : arcOk 62 skip62 13 false ⟨1595237, 511634, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc62_13b : arcOk 62 skip62 13 true ⟨2106871, 511634, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail62a : tailOk 62 skip62 false 60335 28954 = true := by decide +kernel
theorem tail62b : tailOk 62 skip62 true 60335 28954 = true := by decide +kernel
theorem swept62 : Swept 62 skip62 := ⟨⟨_, (.cons arc62_0a arc62_0b (.cons arc62_1a arc62_1b (.cons arc62_2a arc62_2b (.cons arc62_3a arc62_3b (.cons
  arc62_4a arc62_4b (.cons arc62_5a arc62_5b (.cons arc62_6a arc62_6b (.cons arc62_7a arc62_7b (.cons arc62_8a arc62_8b (.cons arc62_9a arc62_9b
  (.cons arc62_10a arc62_10b (.cons arc62_11a arc62_11b (.cons arc62_12a arc62_12b (.cons arc62_13a arc62_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail62a⟩, ⟨_, _, tail62b⟩⟩

theorem arc63_0a : arcOk 63 skip63 0 false ⟨14477, 2427, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc63_0b : arcOk 63 skip63 0 true ⟨60335, 14477, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc63_1a : arcOk 63 skip63 1 false ⟨31381, 14477, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc63_1b : arcOk 63 skip63 1 true ⟨60335, 14477, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc63_2a : arcOk 63 skip63 2 false ⟨60335, 14477, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc63_2b : arcOk 63 skip63 2 true ⟨60335, 14477, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc63_3a : arcOk 63 skip63 3 false ⟨60335, 14477, 7, 5, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc63_3b : arcOk 63 skip63 3 true ⟨60335, 14477, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc63_4a : arcOk 63 skip63 4 false ⟨60335, 14477, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc63_4b : arcOk 63 skip63 4 true ⟨60335, 14477, 7, 5, 11, 11, 7, 71⟩ = true := by decide +kernel
theorem arc63_5a : arcOk 63 skip63 5 false ⟨60335, 14477, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc63_5b : arcOk 63 skip63 5 true ⟨255817, 60335, 5, 6, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc63_6a : arcOk 63 skip63 6 false ⟨135147, 60335, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc63_6b : arcOk 63 skip63 6 true ⟨255817, 60335, 5, 5, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc63_7a : arcOk 63 skip63 7 false ⟨255817, 60335, 5, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc63_7b : arcOk 63 skip63 7 true ⟨255817, 60335, 5, 4, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc63_8a : arcOk 63 skip63 8 false ⟨255817, 60335, 5, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc63_8b : arcOk 63 skip63 8 true ⟨255817, 60335, 5, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc63_9a : arcOk 63 skip63 9 false ⟨255817, 60335, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc63_9b : arcOk 63 skip63 9 true ⟨255817, 60335, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc63_10a : arcOk 63 skip63 10 false ⟨255817, 60335, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc63_10b : arcOk 63 skip63 10 true ⟨255817, 571969, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc63_11a : arcOk 63 skip63 11 false ⟨827786, 255817, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc63_11b : arcOk 63 skip63 11 true ⟨1595237, 255817, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc63_12a : arcOk 63 skip63 12 false ⟨1595237, 255817, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc63_12b : arcOk 63 skip63 12 true ⟨2106871, 255817, 1, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc63_13a : arcOk 63 skip63 13 false ⟨2362688, 255817, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc63_13b : arcOk 63 skip63 13 true ⟨2362688, 255817, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail63a : tailOk 63 skip63 false 255817 60335 = true := by decide +kernel
theorem tail63b : tailOk 63 skip63 true 255817 60335 = true := by decide +kernel
theorem swept63 : Swept 63 skip63 := ⟨⟨_, (.cons arc63_0a arc63_0b (.cons arc63_1a arc63_1b (.cons arc63_2a arc63_2b (.cons arc63_3a arc63_3b (.cons
  arc63_4a arc63_4b (.cons arc63_5a arc63_5b (.cons arc63_6a arc63_6b (.cons arc63_7a arc63_7b (.cons arc63_8a arc63_8b (.cons arc63_9a arc63_9b
  (.cons arc63_10a arc63_10b (.cons arc63_11a arc63_11b (.cons arc63_12a arc63_12b (.cons arc63_13a arc63_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail63a⟩, ⟨_, _, tail63b⟩⟩

theorem sweeps41 : ∀ t, 62 ≤ t → t < 64 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 62 ∨ t = 63 := by omega
  rcases h with rfl | rfl
  · exact swept62
  · exact swept63

end AsIf.Tanf
