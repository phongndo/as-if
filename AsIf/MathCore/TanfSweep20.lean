import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 76 ≤ t < 80: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc76_0a : arcOk 76 skip76 0 false ⟨36917, 19015, 7, 6, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc76_0b : arcOk 76 skip76 0 true ⟨36917, 19015, 7, 6, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc76_1a : arcOk 76 skip76 1 false ⟨19015, 17902, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc76_1b : arcOk 76 skip76 1 true ⟨36917, 19015, 7, 6, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc76_2a : arcOk 76 skip76 2 false ⟨19015, 17902, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc76_2b : arcOk 76 skip76 2 true ⟨36917, 19015, 7, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc76_3a : arcOk 76 skip76 3 false ⟨36917, 19015, 7, 6, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc76_3b : arcOk 76 skip76 3 true ⟨129766, 36917, 6, 6, 7, 7, 8, 69⟩ = true := by decide +kernel
theorem arc76_4a : arcOk 76 skip76 4 false ⟨92849, 36917, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc76_4b : arcOk 76 skip76 4 true ⟨129766, 36917, 6, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc76_5a : arcOk 76 skip76 5 false ⟨92849, 36917, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc76_5b : arcOk 76 skip76 5 true ⟨129766, 36917, 6, 6, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc76_6a : arcOk 76 skip76 6 false ⟨129766, 36917, 6, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc76_6b : arcOk 76 skip76 6 true ⟨129766, 36917, 5, 5, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc76_7a : arcOk 76 skip76 7 false ⟨129766, 36917, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc76_7b : arcOk 76 skip76 7 true ⟨129766, 166683, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc76_8a : arcOk 76 skip76 8 false ⟨129766, 166683, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc76_8b : arcOk 76 skip76 8 true ⟨426215, 129766, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc76_9a : arcOk 76 skip76 9 false ⟨426215, 129766, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc76_9b : arcOk 76 skip76 9 true ⟨555981, 426215, 3, 3, 8, 8, 13, 72⟩ = true := by decide +kernel
theorem arc76_10a : arcOk 76 skip76 10 false ⟨426215, 129766, 3, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc76_10b : arcOk 76 skip76 10 true ⟨555981, 426215, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc76_11a : arcOk 76 skip76 11 false ⟨555981, 426215, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc76_11b : arcOk 76 skip76 11 true ⟨555981, 426215, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc76_12a : arcOk 76 skip76 12 false ⟨555981, 426215, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc76_12b : arcOk 76 skip76 12 true ⟨555981, 426215, 3, 0, 4, 4, 19, 75⟩ = true := by decide +kernel
theorem arc76_13a : arcOk 76 skip76 13 false ⟨555981, 426215, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc76_13b : arcOk 76 skip76 13 true ⟨555981, 426215, 3, 0, 5, 5, 19, 74⟩ = true := by decide +kernel
theorem tail76a : tailOk 76 skip76 false 129766 36917 = true := by decide +kernel
theorem tail76b : tailOk 76 skip76 true 129766 36917 = true := by decide +kernel
theorem swept76 : Swept 76 skip76 := ⟨⟨_, (.cons arc76_0a arc76_0b (.cons arc76_1a arc76_1b (.cons arc76_2a arc76_2b (.cons arc76_3a arc76_3b (.cons
  arc76_4a arc76_4b (.cons arc76_5a arc76_5b (.cons arc76_6a arc76_6b (.cons arc76_7a arc76_7b (.cons arc76_8a arc76_8b (.cons arc76_9a arc76_9b
  (.cons arc76_10a arc76_10b (.cons arc76_11a arc76_11b (.cons arc76_12a arc76_12b (.cons arc76_13a arc76_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail76a⟩, ⟨_, _, tail76b⟩⟩

theorem arc77_0a : arcOk 77 skip77 0 false ⟨27966, 8951, 6, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc77_0b : arcOk 77 skip77 0 true ⟨27966, 8951, 6, 7, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc77_1a : arcOk 77 skip77 1 false ⟨27966, 8951, 6, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc77_1b : arcOk 77 skip77 1 true ⟨64883, 36917, 7, 6, 6, 6, 7, 68⟩ = true := by decide +kernel
theorem arc77_2a : arcOk 77 skip77 2 false ⟨8951, 27966, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc77_2b : arcOk 77 skip77 2 true ⟨64883, 36917, 7, 6, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc77_3a : arcOk 77 skip77 3 false ⟨64883, 36917, 7, 6, 5, 3, 7, 71⟩ = true := by decide +kernel
theorem arc77_3b : arcOk 77 skip77 3 true ⟨64883, 36917, 7, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc77_4a : arcOk 77 skip77 4 false ⟨64883, 36917, 7, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc77_4b : arcOk 77 skip77 4 true ⟨64883, 36917, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc77_5a : arcOk 77 skip77 5 false ⟨36917, 64883, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc77_5b : arcOk 77 skip77 5 true ⟨64883, 36917, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc77_6a : arcOk 77 skip77 6 false ⟨64883, 36917, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc77_6b : arcOk 77 skip77 6 true ⟨491098, 64883, 4, 6, 8, 8, 10, 72⟩ = true := by decide +kernel
theorem arc77_7a : arcOk 77 skip77 7 false ⟨491098, 64883, 4, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc77_7b : arcOk 77 skip77 7 true ⟨491098, 64883, 4, 6, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc77_8a : arcOk 77 skip77 8 false ⟨491098, 64883, 4, 6, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc77_8b : arcOk 77 skip77 8 true ⟨491098, 64883, 3, 5, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc77_9a : arcOk 77 skip77 9 false ⟨491098, 64883, 3, 5, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc77_9b : arcOk 77 skip77 9 true ⟨491098, 64883, 2, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc77_10a : arcOk 77 skip77 10 false ⟨491098, 64883, 3, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc77_10b : arcOk 77 skip77 10 true ⟨555981, 491098, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc77_11a : arcOk 77 skip77 11 false ⟨555981, 491098, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc77_11b : arcOk 77 skip77 11 true ⟨555981, 491098, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc77_12a : arcOk 77 skip77 12 false ⟨555981, 491098, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc77_12b : arcOk 77 skip77 12 true ⟨555981, 491098, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc77_13a : arcOk 77 skip77 13 false ⟨555981, 491098, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc77_13b : arcOk 77 skip77 13 true ⟨555981, 491098, 3, 0, 6, 6, 18, 74⟩ = true := by decide +kernel
theorem tail77a : tailOk 77 skip77 false 64883 36917 = true := by decide +kernel
theorem tail77b : tailOk 77 skip77 true 64883 36917 = true := by decide +kernel
theorem swept77 : Swept 77 skip77 := ⟨⟨_, (.cons arc77_0a arc77_0b (.cons arc77_1a arc77_1b (.cons arc77_2a arc77_2b (.cons arc77_3a arc77_3b (.cons
  arc77_4a arc77_4b (.cons arc77_5a arc77_5b (.cons arc77_6a arc77_6b (.cons arc77_7a arc77_7b (.cons arc77_8a arc77_8b (.cons arc77_9a arc77_9b
  (.cons arc77_10a arc77_10b (.cons arc77_11a arc77_11b (.cons arc77_12a arc77_12b (.cons arc77_13a arc77_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail77a⟩, ⟨_, _, tail77b⟩⟩

theorem arc78_0a : arcOk 78 skip78 0 false ⟨13983, 22934, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc78_0b : arcOk 78 skip78 0 true ⟨13983, 22934, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc78_1a : arcOk 78 skip78 1 false ⟨13983, 22934, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc78_1b : arcOk 78 skip78 1 true ⟨13983, 22934, 7, 6, 9, 9, 5, 69⟩ = true := by decide +kernel
theorem arc78_2a : arcOk 78 skip78 2 false ⟨13983, 22934, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc78_2b : arcOk 78 skip78 2 true ⟨50900, 13983, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc78_3a : arcOk 78 skip78 3 false ⟨36917, 13983, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc78_3b : arcOk 78 skip78 3 true ⟨64883, 50900, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc78_4a : arcOk 78 skip78 4 false ⟨50900, 64883, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc78_4b : arcOk 78 skip78 4 true ⟨245549, 64883, 5, 6, 7, 7, 9, 69⟩ = true := by decide +kernel
theorem arc78_5a : arcOk 78 skip78 5 false ⟨50900, 64883, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc78_5b : arcOk 78 skip78 5 true ⟨245549, 64883, 5, 6, 8, 8, 9, 72⟩ = true := by decide +kernel
theorem arc78_6a : arcOk 78 skip78 6 false ⟨115783, 64883, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc78_6b : arcOk 78 skip78 6 true ⟨245549, 64883, 5, 6, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc78_7a : arcOk 78 skip78 7 false ⟨245549, 64883, 5, 6, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc78_7b : arcOk 78 skip78 7 true ⟨245549, 64883, 4, 5, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc78_8a : arcOk 78 skip78 8 false ⟨245549, 64883, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc78_8b : arcOk 78 skip78 8 true ⟨310432, 245549, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc78_9a : arcOk 78 skip78 9 false ⟨310432, 245549, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc78_9b : arcOk 78 skip78 9 true ⟨555981, 245549, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc78_10a : arcOk 78 skip78 10 false ⟨555981, 245549, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc78_10b : arcOk 78 skip78 10 true ⟨555981, 245549, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc78_11a : arcOk 78 skip78 11 false ⟨555981, 245549, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc78_11b : arcOk 78 skip78 11 true ⟨555981, 245549, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc78_12a : arcOk 78 skip78 12 false ⟨555981, 245549, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc78_12b : arcOk 78 skip78 12 true ⟨555981, 245549, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc78_13a : arcOk 78 skip78 13 false ⟨555981, 801530, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc78_13b : arcOk 78 skip78 13 true ⟨555981, 245549, 3, 0, 7, 7, 17, 77⟩ = true := by decide +kernel
theorem tail78a : tailOk 78 skip78 false 245549 64883 = true := by decide +kernel
theorem tail78b : tailOk 78 skip78 true 245549 64883 = true := by decide +kernel
theorem swept78 : Swept 78 skip78 := ⟨⟨_, (.cons arc78_0a arc78_0b (.cons arc78_1a arc78_1b (.cons arc78_2a arc78_2b (.cons arc78_3a arc78_3b (.cons
  arc78_4a arc78_4b (.cons arc78_5a arc78_5b (.cons arc78_6a arc78_6b (.cons arc78_7a arc78_7b (.cons arc78_8a arc78_8b (.cons arc78_9a arc78_9b
  (.cons arc78_10a arc78_10b (.cons arc78_11a arc78_11b (.cons arc78_12a arc78_12b (.cons arc78_13a arc78_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail78a⟩, ⟨_, _, tail78b⟩⟩

theorem arc79_0a : arcOk 79 skip79 0 false ⟨13983, 25450, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc79_0b : arcOk 79 skip79 0 true ⟨13983, 25450, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc79_1a : arcOk 79 skip79 1 false ⟨13983, 25450, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc79_1b : arcOk 79 skip79 1 true ⟨25450, 13983, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc79_2a : arcOk 79 skip79 2 false ⟨13983, 25450, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc79_2b : arcOk 79 skip79 2 true ⟨64883, 25450, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc79_3a : arcOk 79 skip79 3 false ⟨25450, 13983, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc79_3b : arcOk 79 skip79 3 true ⟨39433, 25450, 6, 6, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc79_4a : arcOk 79 skip79 4 false ⟨90333, 64883, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc79_4b : arcOk 79 skip79 4 true ⟨90333, 64883, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc79_5a : arcOk 79 skip79 5 false ⟨90333, 64883, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc79_5b : arcOk 79 skip79 5 true ⟨90333, 64883, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc79_6a : arcOk 79 skip79 6 false ⟨90333, 64883, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc79_6b : arcOk 79 skip79 6 true ⟨155216, 90333, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc79_7a : arcOk 79 skip79 7 false ⟨155216, 90333, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc79_7b : arcOk 79 skip79 7 true ⟨155216, 90333, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc79_8a : arcOk 79 skip79 8 false ⟨155216, 245549, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc79_8b : arcOk 79 skip79 8 true ⟨400765, 155216, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc79_9a : arcOk 79 skip79 9 false ⟨400765, 155216, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc79_9b : arcOk 79 skip79 9 true ⟨555981, 400765, 3, 3, 8, 8, 13, 72⟩ = true := by decide +kernel
theorem arc79_10a : arcOk 79 skip79 10 false ⟨400765, 155216, 3, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc79_10b : arcOk 79 skip79 10 true ⟨555981, 400765, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc79_11a : arcOk 79 skip79 11 false ⟨555981, 400765, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc79_11b : arcOk 79 skip79 11 true ⟨555981, 400765, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc79_12a : arcOk 79 skip79 12 false ⟨555981, 400765, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc79_12b : arcOk 79 skip79 12 true ⟨555981, 956746, 3, 1, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc79_13a : arcOk 79 skip79 13 false ⟨555981, 1512727, 3, 1, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc79_13b : arcOk 79 skip79 13 true ⟨555981, 400765, 3, 0, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail79a : tailOk 79 skip79 false 155216 90333 = true := by decide +kernel
theorem tail79b : tailOk 79 skip79 true 155216 90333 = true := by decide +kernel
theorem swept79 : Swept 79 skip79 := ⟨⟨_, (.cons arc79_0a arc79_0b (.cons arc79_1a arc79_1b (.cons arc79_2a arc79_2b (.cons arc79_3a arc79_3b (.cons
  arc79_4a arc79_4b (.cons arc79_5a arc79_5b (.cons arc79_6a arc79_6b (.cons arc79_7a arc79_7b (.cons arc79_8a arc79_8b (.cons arc79_9a arc79_9b
  (.cons arc79_10a arc79_10b (.cons arc79_11a arc79_11b (.cons arc79_12a arc79_12b (.cons arc79_13a arc79_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail79a⟩, ⟨_, _, tail79b⟩⟩

theorem sweeps20 : ∀ t, 76 ≤ t → t < 80 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 76 ∨ t = 77 ∨ t = 78 ∨ t = 79 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept76
  · exact swept77
  · exact swept78
  · exact swept79

end AsIf.Tanf
