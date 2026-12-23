import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 52 ≤ t < 56: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc52_0a : arcOk 52 skip52 0 false ⟨11379, 485, 8, 6, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc52_0b : arcOk 52 skip52 0 true ⟨68759, 11379, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc52_1a : arcOk 52 skip52 1 false ⟨34622, 11379, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc52_1b : arcOk 52 skip52 1 true ⟨68759, 11379, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc52_2a : arcOk 52 skip52 2 false ⟨34622, 11379, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc52_2b : arcOk 52 skip52 2 true ⟨68759, 11379, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc52_3a : arcOk 52 skip52 3 false ⟨68759, 11379, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc52_3b : arcOk 52 skip52 3 true ⟨68759, 11379, 6, 7, 12, 11, 6, 71⟩ = true := by decide +kernel
theorem arc52_4a : arcOk 52 skip52 4 false ⟨68759, 11379, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc52_4b : arcOk 52 skip52 4 true ⟨80138, 68759, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc52_5a : arcOk 52 skip52 5 false ⟨68759, 11379, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc52_5b : arcOk 52 skip52 5 true ⟨80138, 68759, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc52_6a : arcOk 52 skip52 6 false ⟨80138, 68759, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc52_6b : arcOk 52 skip52 6 true ⟨148897, 80138, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc52_7a : arcOk 52 skip52 7 false ⟨148897, 80138, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc52_7b : arcOk 52 skip52 7 true ⟨229035, 148897, 5, 4, 10, 10, 10, 74⟩ = true := by decide +kernel
theorem arc52_8a : arcOk 52 skip52 8 false ⟨148897, 229035, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc52_8b : arcOk 52 skip52 8 true ⟨148897, 229035, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc52_9a : arcOk 52 skip52 9 false ⟨229035, 148897, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc52_9b : arcOk 52 skip52 9 true ⟨229035, 148897, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc52_10a : arcOk 52 skip52 10 false ⟨229035, 148897, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc52_10b : arcOk 52 skip52 10 true ⟨1752142, 229035, 2, 4, 8, 8, 14, 72⟩ = true := by decide +kernel
theorem arc52_11a : arcOk 52 skip52 11 false ⟨1065037, 229035, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc52_11b : arcOk 52 skip52 11 true ⟨1752142, 229035, 2, 4, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc52_12a : arcOk 52 skip52 12 false ⟨1523107, 229035, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc52_12b : arcOk 52 skip52 12 true ⟨1752142, 229035, 2, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc52_13a : arcOk 52 skip52 13 false ⟨1752142, 229035, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc52_13b : arcOk 52 skip52 13 true ⟨1752142, 229035, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail52a : tailOk 52 skip52 false 229035 148897 = true := by decide +kernel
theorem tail52b : tailOk 52 skip52 true 229035 148897 = true := by decide +kernel
theorem swept52 : Swept 52 skip52 := ⟨⟨_, (.cons arc52_0a arc52_0b (.cons arc52_1a arc52_1b (.cons arc52_2a arc52_2b (.cons arc52_3a arc52_3b (.cons
  arc52_4a arc52_4b (.cons arc52_5a arc52_5b (.cons arc52_6a arc52_6b (.cons arc52_7a arc52_7b (.cons arc52_8a arc52_8b (.cons arc52_9a arc52_9b
  (.cons arc52_10a arc52_10b (.cons arc52_11a arc52_11b (.cons arc52_12a arc52_12b (.cons arc52_13a arc52_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail52a⟩, ⟨_, _, tail52b⟩⟩

theorem arc53_0a : arcOk 53 skip53 0 false ⟨28690, 11379, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc53_0b : arcOk 53 skip53 0 true ⟨28690, 11379, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc53_1a : arcOk 53 skip53 1 false ⟨28690, 11379, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc53_1b : arcOk 53 skip53 1 true ⟨40069, 28690, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc53_2a : arcOk 53 skip53 2 false ⟨11379, 28690, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc53_2b : arcOk 53 skip53 2 true ⟨40069, 28690, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc53_3a : arcOk 53 skip53 3 false ⟨28690, 11379, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc53_3b : arcOk 53 skip53 3 true ⟨40069, 68759, 7, 5, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc53_4a : arcOk 53 skip53 4 false ⟨40069, 68759, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc53_4b : arcOk 53 skip53 4 true ⟨148897, 40069, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc53_5a : arcOk 53 skip53 5 false ⟨40069, 68759, 7, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc53_5b : arcOk 53 skip53 5 true ⟨148897, 40069, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc53_6a : arcOk 53 skip53 6 false ⟨148897, 40069, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc53_6b : arcOk 53 skip53 6 true ⟨188966, 40069, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc53_7a : arcOk 53 skip53 7 false ⟨188966, 40069, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc53_7b : arcOk 53 skip53 7 true ⟨229035, 188966, 5, 4, 10, 10, 10, 74⟩ = true := by decide +kernel
theorem arc53_8a : arcOk 53 skip53 8 false ⟨188966, 229035, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc53_8b : arcOk 53 skip53 8 true ⟨188966, 229035, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc53_9a : arcOk 53 skip53 9 false ⟨229035, 188966, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc53_9b : arcOk 53 skip53 9 true ⟨876071, 229035, 3, 4, 8, 8, 13, 72⟩ = true := by decide +kernel
theorem arc53_10a : arcOk 53 skip53 10 false ⟨647036, 229035, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc53_10b : arcOk 53 skip53 10 true ⟨876071, 229035, 3, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc53_11a : arcOk 53 skip53 11 false ⟨876071, 229035, 3, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc53_11b : arcOk 53 skip53 11 true ⟨876071, 229035, 3, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc53_12a : arcOk 53 skip53 12 false ⟨876071, 229035, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc53_12b : arcOk 53 skip53 12 true ⟨876071, 229035, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc53_13a : arcOk 53 skip53 13 false ⟨876071, 229035, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc53_13b : arcOk 53 skip53 13 true ⟨876071, 229035, 3, 0, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail53a : tailOk 53 skip53 false 229035 188966 = true := by decide +kernel
theorem tail53b : tailOk 53 skip53 true 229035 188966 = true := by decide +kernel
theorem swept53 : Swept 53 skip53 := ⟨⟨_, (.cons arc53_0a arc53_0b (.cons arc53_1a arc53_1b (.cons arc53_2a arc53_2b (.cons arc53_3a arc53_3b (.cons
  arc53_4a arc53_4b (.cons arc53_5a arc53_5b (.cons arc53_6a arc53_6b (.cons arc53_7a arc53_7b (.cons arc53_8a arc53_8b (.cons arc53_9a arc53_9b
  (.cons arc53_10a arc53_10b (.cons arc53_11a arc53_11b (.cons arc53_12a arc53_12b (.cons arc53_13a arc53_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail53a⟩, ⟨_, _, tail53b⟩⟩

theorem arc54_0a : arcOk 54 skip54 0 false ⟨40069, 14345, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc54_0b : arcOk 54 skip54 0 true ⟨14345, 25724, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc54_1a : arcOk 54 skip54 1 false ⟨14345, 25724, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc54_1b : arcOk 54 skip54 1 true ⟨14345, 25724, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc54_2a : arcOk 54 skip54 2 false ⟨14345, 25724, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc54_2b : arcOk 54 skip54 2 true ⟨40069, 14345, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc54_3a : arcOk 54 skip54 3 false ⟨14345, 40069, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc54_3b : arcOk 54 skip54 3 true ⟨94483, 40069, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc54_4a : arcOk 54 skip54 4 false ⟨94483, 40069, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc54_4b : arcOk 54 skip54 4 true ⟨94483, 40069, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc54_5a : arcOk 54 skip54 5 false ⟨94483, 40069, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc54_5b : arcOk 54 skip54 5 true ⟨94483, 40069, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc54_6a : arcOk 54 skip54 6 false ⟨94483, 40069, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc54_6b : arcOk 54 skip54 6 true ⟨134552, 94483, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc54_7a : arcOk 54 skip54 7 false ⟨229035, 94483, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc54_7b : arcOk 54 skip54 7 true ⟨229035, 94483, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc54_8a : arcOk 54 skip54 8 false ⟨229035, 94483, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc54_8b : arcOk 54 skip54 8 true ⟨323518, 229035, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc54_9a : arcOk 54 skip54 9 false ⟨323518, 229035, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc54_9b : arcOk 54 skip54 9 true ⟨323518, 229035, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc54_10a : arcOk 54 skip54 10 false ⟨323518, 229035, 3, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc54_10b : arcOk 54 skip54 10 true ⟨552553, 323518, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc54_11a : arcOk 54 skip54 11 false ⟨552553, 323518, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc54_11b : arcOk 54 skip54 11 true ⟨876071, 552553, 3, 2, 10, 10, 14, 74⟩ = true := by decide +kernel
theorem arc54_12a : arcOk 54 skip54 12 false ⟨552553, 876071, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc54_12b : arcOk 54 skip54 12 true ⟨876071, 552553, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc54_13a : arcOk 54 skip54 13 false ⟨876071, 552553, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc54_13b : arcOk 54 skip54 13 true ⟨876071, 552553, 3, 0, 10, 10, 16, 74⟩ = true := by decide +kernel
theorem tail54a : tailOk 54 skip54 false 323518 229035 = true := by decide +kernel
theorem tail54b : tailOk 54 skip54 true 323518 229035 = true := by decide +kernel
theorem swept54 : Swept 54 skip54 := ⟨⟨_, (.cons arc54_0a arc54_0b (.cons arc54_1a arc54_1b (.cons arc54_2a arc54_2b (.cons arc54_3a arc54_3b (.cons
  arc54_4a arc54_4b (.cons arc54_5a arc54_5b (.cons arc54_6a arc54_6b (.cons arc54_7a arc54_7b (.cons arc54_8a arc54_8b (.cons arc54_9a arc54_9b
  (.cons arc54_10a arc54_10b (.cons arc54_11a arc54_11b (.cons arc54_12a arc54_12b (.cons arc54_13a arc54_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail54a⟩, ⟨_, _, tail54b⟩⟩

theorem arc55_0a : arcOk 55 skip55 0 false ⟨12862, 27207, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc55_0b : arcOk 55 skip55 0 true ⟨12862, 27207, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc55_1a : arcOk 55 skip55 1 false ⟨12862, 27207, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc55_1b : arcOk 55 skip55 1 true ⟨12862, 27207, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc55_2a : arcOk 55 skip55 2 false ⟨12862, 27207, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc55_2b : arcOk 55 skip55 2 true ⟨67276, 27207, 6, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc55_3a : arcOk 55 skip55 3 false ⟨67276, 27207, 6, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc55_3b : arcOk 55 skip55 3 true ⟨67276, 27207, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc55_4a : arcOk 55 skip55 4 false ⟨67276, 27207, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc55_4b : arcOk 55 skip55 4 true ⟨67276, 27207, 6, 6, 11, 11, 7, 72⟩ = true := by decide +kernel
theorem arc55_5a : arcOk 55 skip55 5 false ⟨27207, 67276, 6, 5, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc55_5b : arcOk 55 skip55 5 true ⟨67276, 94483, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc55_6a : arcOk 55 skip55 6 false ⟨67276, 27207, 6, 4, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc55_6b : arcOk 55 skip55 6 true ⟨161759, 67276, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc55_7a : arcOk 55 skip55 7 false ⟨161759, 67276, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc55_7b : arcOk 55 skip55 7 true ⟨161759, 67276, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc55_8a : arcOk 55 skip55 8 false ⟨161759, 67276, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc55_8b : arcOk 55 skip55 8 true ⟨161759, 229035, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc55_9a : arcOk 55 skip55 9 false ⟨390794, 161759, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc55_9b : arcOk 55 skip55 9 true ⟨552553, 161759, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc55_10a : arcOk 55 skip55 10 false ⟨552553, 161759, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc55_10b : arcOk 55 skip55 10 true ⟨714312, 161759, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc55_11a : arcOk 55 skip55 11 false ⟨714312, 161759, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc55_11b : arcOk 55 skip55 11 true ⟨714312, 876071, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc55_12a : arcOk 55 skip55 12 false ⟨714312, 876071, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc55_12b : arcOk 55 skip55 12 true ⟨714312, 876071, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc55_13a : arcOk 55 skip55 13 false ⟨876071, 714312, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc55_13b : arcOk 55 skip55 13 true ⟨876071, 1590383, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail55a : tailOk 55 skip55 false 161759 67276 = true := by decide +kernel
theorem tail55b : tailOk 55 skip55 true 161759 67276 = true := by decide +kernel
theorem swept55 : Swept 55 skip55 := ⟨⟨_, (.cons arc55_0a arc55_0b (.cons arc55_1a arc55_1b (.cons arc55_2a arc55_2b (.cons arc55_3a arc55_3b (.cons
  arc55_4a arc55_4b (.cons arc55_5a arc55_5b (.cons arc55_6a arc55_6b (.cons arc55_7a arc55_7b (.cons arc55_8a arc55_8b (.cons arc55_9a arc55_9b
  (.cons arc55_10a arc55_10b (.cons arc55_11a arc55_11b (.cons arc55_12a arc55_12b (.cons arc55_13a arc55_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail55a⟩, ⟨_, _, tail55b⟩⟩

theorem sweeps14 : ∀ t, 52 ≤ t → t < 56 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 52 ∨ t = 53 ∨ t = 54 ∨ t = 55 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept52
  · exact swept53
  · exact swept54
  · exact swept55

end AsIf.Tanf
