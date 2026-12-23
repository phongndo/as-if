import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 24 ≤ t < 26: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc24_0a : arcOk 24 skip24 0 false ⟨6434, 6433, 9, 4, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc24_0b : arcOk 24 skip24 0 true ⟨6434, 6433, 9, 4, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc24_1a : arcOk 24 skip24 1 false ⟨6434, 6433, 9, 4, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc24_1b : arcOk 24 skip24 1 true ⟨6434, 6433, 9, 4, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc24_2a : arcOk 24 skip24 2 false ⟨6434, 6433, 9, 4, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc24_2b : arcOk 24 skip24 2 true ⟨315265, 6434, 4, 8, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc24_3a : arcOk 24 skip24 3 false ⟨6434, 6433, 9, 4, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc24_3b : arcOk 24 skip24 3 true ⟨315265, 6434, 4, 8, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc24_4a : arcOk 24 skip24 4 false ⟨315265, 6434, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc24_4b : arcOk 24 skip24 4 true ⟨334567, 6434, 4, 7, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc24_5a : arcOk 24 skip24 5 false ⟨347435, 6434, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc24_5b : arcOk 24 skip24 5 true ⟨347435, 6434, 4, 7, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc24_6a : arcOk 24 skip24 6 false ⟨347435, 6434, 4, 7, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc24_6b : arcOk 24 skip24 6 true ⟨347435, 6434, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc24_7a : arcOk 24 skip24 7 false ⟨347435, 6434, 4, 6, 5, 3, 9, 67⟩ = true := by decide +kernel
theorem arc24_7b : arcOk 24 skip24 7 true ⟨347435, 6434, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc24_8a : arcOk 24 skip24 8 false ⟨347435, 6434, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc24_8b : arcOk 24 skip24 8 true ⟨347435, 6434, 3, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc24_9a : arcOk 24 skip24 9 false ⟨347435, 6434, 3, 4, 3, 2, 11, 68⟩ = true := by decide +kernel
theorem arc24_9b : arcOk 24 skip24 9 true ⟨353869, 347435, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc24_10a : arcOk 24 skip24 10 false ⟨353869, 347435, 4, 3, 3, 2, 12, 69⟩ = true := by decide +kernel
theorem arc24_10b : arcOk 24 skip24 10 true ⟨353869, 347435, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc24_11a : arcOk 24 skip24 11 false ⟨353869, 347435, 4, 2, 3, 2, 13, 70⟩ = true := by decide +kernel
theorem arc24_11b : arcOk 24 skip24 11 true ⟨1762911, 353869, 2, 3, 7, 7, 15, 77⟩ = true := by decide +kernel
theorem arc24_12a : arcOk 24 skip24 12 false ⟨1409042, 353869, 2, 3, 3, 2, 14, 71⟩ = true := by decide +kernel
theorem arc24_12b : arcOk 24 skip24 12 true ⟨1762911, 353869, 2, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc24_13a : arcOk 24 skip24 13 false ⟨1762911, 353869, 2, 2, 3, 2, 15, 72⟩ = true := by decide +kernel
theorem arc24_13b : arcOk 24 skip24 13 true ⟨1762911, 353869, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail24a : tailOk 24 skip24 false 6434 6433 = true := by decide +kernel
theorem tail24b : tailOk 24 skip24 true 6434 6433 = true := by decide +kernel
theorem swept24 : Swept 24 skip24 := ⟨⟨_, (.cons arc24_0a arc24_0b (.cons arc24_1a arc24_1b (.cons arc24_2a arc24_2b (.cons arc24_3a arc24_3b (.cons
  arc24_4a arc24_4b (.cons arc24_5a arc24_5b (.cons arc24_6a arc24_6b (.cons arc24_7a arc24_7b (.cons arc24_8a arc24_8b (.cons arc24_9a arc24_9b
  (.cons arc24_10a arc24_10b (.cons arc24_11a arc24_11b (.cons arc24_12a arc24_12b (.cons arc24_13a arc24_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail24a⟩, ⟨_, _, tail24b⟩⟩

theorem arc25_0a : arcOk 25 skip25 0 false ⟨3217, 3216, 10, 4, 9, 7, 4, 70⟩ = true := by decide +kernel
theorem arc25_0b : arcOk 25 skip25 0 true ⟨3217, 80424, 10, 3, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc25_1a : arcOk 25 skip25 1 false ⟨3217, 80424, 10, 3, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc25_1b : arcOk 25 skip25 1 true ⟨312048, 3217, 4, 9, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc25_2a : arcOk 25 skip25 2 false ⟨3217, 80424, 10, 3, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc25_2b : arcOk 25 skip25 2 true ⟨344218, 3217, 4, 8, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc25_3a : arcOk 25 skip25 3 false ⟨344218, 3217, 4, 8, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc25_3b : arcOk 25 skip25 3 true ⟨344218, 3217, 4, 8, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc25_4a : arcOk 25 skip25 4 false ⟨350652, 3217, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc25_4b : arcOk 25 skip25 4 true ⟨350652, 3217, 4, 7, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc25_5a : arcOk 25 skip25 5 false ⟨350652, 3217, 4, 8, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc25_5b : arcOk 25 skip25 5 true ⟨350652, 3217, 4, 7, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc25_6a : arcOk 25 skip25 6 false ⟨350652, 3217, 4, 7, 5, 3, 8, 67⟩ = true := by decide +kernel
theorem arc25_6b : arcOk 25 skip25 6 true ⟨350652, 3217, 4, 6, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc25_7a : arcOk 25 skip25 7 false ⟨350652, 3217, 4, 6, 5, 3, 9, 67⟩ = true := by decide +kernel
theorem arc25_7b : arcOk 25 skip25 7 true ⟨350652, 3217, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc25_8a : arcOk 25 skip25 8 false ⟨350652, 3217, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc25_8b : arcOk 25 skip25 8 true ⟨350652, 3217, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc25_9a : arcOk 25 skip25 9 false ⟨350652, 3217, 3, 4, 3, 2, 11, 69⟩ = true := by decide +kernel
theorem arc25_9b : arcOk 25 skip25 9 true ⟨350652, 353869, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc25_10a : arcOk 25 skip25 10 false ⟨353869, 350652, 4, 3, 3, 2, 12, 70⟩ = true := by decide +kernel
theorem arc25_10b : arcOk 25 skip25 10 true ⟨704521, 353869, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc25_11a : arcOk 25 skip25 11 false ⟨704521, 353869, 3, 3, 3, 2, 13, 71⟩ = true := by decide +kernel
theorem arc25_11b : arcOk 25 skip25 11 true ⟨704521, 353869, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc25_12a : arcOk 25 skip25 12 false ⟨704521, 353869, 2, 2, 3, 2, 14, 72⟩ = true := by decide +kernel
theorem arc25_12b : arcOk 25 skip25 12 true ⟨1058390, 704521, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc25_13a : arcOk 25 skip25 13 false ⟨1058390, 704521, 2, 2, 3, 2, 15, 73⟩ = true := by decide +kernel
theorem arc25_13b : arcOk 25 skip25 13 true ⟨1058390, 1762911, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail25a : tailOk 25 skip25 false 3217 3216 = true := by decide +kernel
theorem tail25b : tailOk 25 skip25 true 3217 3216 = true := by decide +kernel
theorem swept25 : Swept 25 skip25 := ⟨⟨_, (.cons arc25_0a arc25_0b (.cons arc25_1a arc25_1b (.cons arc25_2a arc25_2b (.cons arc25_3a arc25_3b (.cons
  arc25_4a arc25_4b (.cons arc25_5a arc25_5b (.cons arc25_6a arc25_6b (.cons arc25_7a arc25_7b (.cons arc25_8a arc25_8b (.cons arc25_9a arc25_9b
  (.cons arc25_10a arc25_10b (.cons arc25_11a arc25_11b (.cons arc25_12a arc25_12b (.cons arc25_13a arc25_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail25a⟩, ⟨_, _, tail25b⟩⟩

theorem sweeps7 : ∀ t, 24 ≤ t → t < 26 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 24 ∨ t = 25 := by omega
  rcases h with rfl | rfl
  · exact swept24
  · exact swept25

end AsIf.Tanf
