import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfSkips

/-!
The sweep of `tanf` for 88 ≤ t < 92: 14 arcs from each side and the two tails. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem arc88_0a : arcOk 88 skip88 0 false ⟨68285, 14646, 6, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc88_0b : arcOk 88 skip88 0 true ⟨14646, 24347, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc88_1a : arcOk 88 skip88 1 false ⟨14646, 24347, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc88_1b : arcOk 88 skip88 1 true ⟨68285, 14646, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc88_2a : arcOk 88 skip88 2 false ⟨24347, 14646, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc88_2b : arcOk 88 skip88 2 true ⟨68285, 14646, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc88_3a : arcOk 88 skip88 3 false ⟨68285, 14646, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc88_3b : arcOk 88 skip88 3 true ⟨68285, 14646, 6, 7, 12, 11, 6, 71⟩ = true := by decide +kernel
theorem arc88_4a : arcOk 88 skip88 4 false ⟨68285, 14646, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc88_4b : arcOk 88 skip88 4 true ⟨82931, 68285, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc88_5a : arcOk 88 skip88 5 false ⟨68285, 14646, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc88_5b : arcOk 88 skip88 5 true ⟨82931, 68285, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc88_6a : arcOk 88 skip88 6 false ⟨82931, 68285, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc88_6b : arcOk 88 skip88 6 true ⟨82931, 151216, 6, 4, 11, 11, 9, 72⟩ = true := by decide +kernel
theorem arc88_7a : arcOk 88 skip88 7 false ⟨82931, 151216, 6, 4, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc88_7b : arcOk 88 skip88 7 true ⟨317078, 82931, 4, 5, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc88_8a : arcOk 88 skip88 8 false ⟨317078, 82931, 4, 5, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc88_8b : arcOk 88 skip88 8 true ⟨317078, 82931, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc88_9a : arcOk 88 skip88 9 false ⟨317078, 82931, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc88_9b : arcOk 88 skip88 9 true ⟨317078, 400009, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc88_10a : arcOk 88 skip88 10 false ⟨317078, 400009, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc88_10b : arcOk 88 skip88 10 true ⟨717087, 400009, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc88_11a : arcOk 88 skip88 11 false ⟨717087, 400009, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc88_11b : arcOk 88 skip88 11 true ⟨717087, 400009, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc88_12a : arcOk 88 skip88 12 false ⟨717087, 400009, 2, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc88_12b : arcOk 88 skip88 12 true ⟨1117096, 717087, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc88_13a : arcOk 88 skip88 13 false ⟨1117096, 717087, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc88_13b : arcOk 88 skip88 13 true ⟨1117096, 1834183, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail88a : tailOk 88 skip88 false 82931 68285 = true := by decide +kernel
theorem tail88b : tailOk 88 skip88 true 82931 68285 = true := by decide +kernel
theorem swept88 : Swept 88 skip88 := ⟨⟨_, (.cons arc88_0a arc88_0b (.cons arc88_1a arc88_1b (.cons arc88_2a arc88_2b (.cons arc88_3a arc88_3b (.cons
  arc88_4a arc88_4b (.cons arc88_5a arc88_5b (.cons arc88_6a arc88_6b (.cons arc88_7a arc88_7b (.cons arc88_8a arc88_8b (.cons arc88_9a arc88_9b
  (.cons arc88_10a arc88_10b (.cons arc88_11a arc88_11b (.cons arc88_12a arc88_12b (.cons arc88_13a arc88_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail88a⟩, ⟨_, _, tail88b⟩⟩

theorem arc89_0a : arcOk 89 skip89 0 false ⟨75608, 7323, 6, 7, 7, 5, 6, 67⟩ = true := by decide +kernel
theorem arc89_0b : arcOk 89 skip89 0 true ⟨75608, 7323, 6, 7, 7, 6, 6, 67⟩ = true := by decide +kernel
theorem arc89_1a : arcOk 89 skip89 1 false ⟨68285, 7323, 6, 8, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc89_1b : arcOk 89 skip89 1 true ⟨75608, 7323, 6, 7, 7, 7, 6, 69⟩ = true := by decide +kernel
theorem arc89_2a : arcOk 89 skip89 2 false ⟨75608, 7323, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc89_2b : arcOk 89 skip89 2 true ⟨75608, 7323, 6, 7, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc89_3a : arcOk 89 skip89 3 false ⟨75608, 7323, 6, 7, 7, 5, 6, 66⟩ = true := by decide +kernel
theorem arc89_3b : arcOk 89 skip89 3 true ⟨75608, 7323, 6, 7, 11, 11, 6, 71⟩ = true := by decide +kernel
theorem arc89_4a : arcOk 89 skip89 4 false ⟨75608, 7323, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc89_4b : arcOk 89 skip89 4 true ⟨82931, 75608, 6, 5, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc89_5a : arcOk 89 skip89 5 false ⟨75608, 7323, 5, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc89_5b : arcOk 89 skip89 5 true ⟨82931, 75608, 6, 5, 11, 11, 8, 72⟩ = true := by decide +kernel
theorem arc89_6a : arcOk 89 skip89 6 false ⟨82931, 75608, 6, 5, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc89_6b : arcOk 89 skip89 6 true ⟨158539, 82931, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc89_7a : arcOk 89 skip89 7 false ⟨158539, 82931, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc89_7b : arcOk 89 skip89 7 true ⟨158539, 82931, 5, 4, 11, 11, 10, 72⟩ = true := by decide +kernel
theorem arc89_8a : arcOk 89 skip89 8 false ⟨158539, 82931, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc89_8b : arcOk 89 skip89 8 true ⟨400009, 158539, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc89_9a : arcOk 89 skip89 9 false ⟨400009, 158539, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc89_9b : arcOk 89 skip89 9 true ⟨558548, 158539, 3, 4, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc89_10a : arcOk 89 skip89 10 false ⟨558548, 158539, 3, 4, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc89_10b : arcOk 89 skip89 10 true ⟨558548, 158539, 3, 3, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc89_11a : arcOk 89 skip89 11 false ⟨558548, 158539, 3, 3, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc89_11b : arcOk 89 skip89 11 true ⟨558548, 717087, 3, 2, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc89_12a : arcOk 89 skip89 12 false ⟨558548, 717087, 3, 2, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc89_12b : arcOk 89 skip89 12 true ⟨1834183, 558548, 2, 2, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc89_13a : arcOk 89 skip89 13 false ⟨1834183, 558548, 2, 2, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc89_13b : arcOk 89 skip89 13 true ⟨1834183, 558548, 2, 1, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail89a : tailOk 89 skip89 false 158539 82931 = true := by decide +kernel
theorem tail89b : tailOk 89 skip89 true 158539 82931 = true := by decide +kernel
theorem swept89 : Swept 89 skip89 := ⟨⟨_, (.cons arc89_0a arc89_0b (.cons arc89_1a arc89_1b (.cons arc89_2a arc89_2b (.cons arc89_3a arc89_3b (.cons
  arc89_4a arc89_4b (.cons arc89_5a arc89_5b (.cons arc89_6a arc89_6b (.cons arc89_7a arc89_7b (.cons arc89_8a arc89_8b (.cons arc89_9a arc89_9b
  (.cons arc89_10a arc89_10b (.cons arc89_11a arc89_11b (.cons arc89_12a arc89_12b (.cons arc89_13a arc89_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail89a⟩, ⟨_, _, tail89b⟩⟩

theorem arc90_0a : arcOk 90 skip90 0 false ⟨37804, 7323, 7, 7, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc90_0b : arcOk 90 skip90 0 true ⟨37804, 7323, 7, 7, 8, 7, 5, 69⟩ = true := by decide +kernel
theorem arc90_1a : arcOk 90 skip90 1 false ⟨37804, 7323, 7, 7, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc90_1b : arcOk 90 skip90 1 true ⟨37804, 7323, 7, 7, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc90_2a : arcOk 90 skip90 2 false ⟨37804, 7323, 6, 7, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc90_2b : arcOk 90 skip90 2 true ⟨37804, 7323, 6, 6, 9, 9, 6, 68⟩ = true := by decide +kernel
theorem arc90_3a : arcOk 90 skip90 3 false ⟨7323, 37804, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc90_3b : arcOk 90 skip90 3 true ⟨82931, 37804, 6, 6, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc90_4a : arcOk 90 skip90 4 false ⟨82931, 37804, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc90_4b : arcOk 90 skip90 4 true ⟨120735, 37804, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc90_5a : arcOk 90 skip90 5 false ⟨82931, 37804, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc90_5b : arcOk 90 skip90 5 true ⟨120735, 37804, 6, 5, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc90_6a : arcOk 90 skip90 6 false ⟨120735, 37804, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc90_6b : arcOk 90 skip90 6 true ⟨158539, 120735, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc90_7a : arcOk 90 skip90 7 false ⟨158539, 120735, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc90_7b : arcOk 90 skip90 7 true ⟨279274, 158539, 4, 4, 8, 8, 11, 72⟩ = true := by decide +kernel
theorem arc90_8a : arcOk 90 skip90 8 false ⟨158539, 120735, 4, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc90_8b : arcOk 90 skip90 8 true ⟨279274, 158539, 4, 4, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc90_9a : arcOk 90 skip90 9 false ⟨279274, 158539, 4, 4, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc90_9b : arcOk 90 skip90 9 true ⟨279274, 158539, 4, 3, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc90_10a : arcOk 90 skip90 10 false ⟨279274, 158539, 4, 3, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc90_10b : arcOk 90 skip90 10 true ⟨279274, 437813, 4, 2, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc90_11a : arcOk 90 skip90 11 false ⟨279274, 717087, 4, 2, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc90_11b : arcOk 90 skip90 11 true ⟨1554909, 279274, 2, 3, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc90_12a : arcOk 90 skip90 12 false ⟨1554909, 279274, 2, 3, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc90_12b : arcOk 90 skip90 12 true ⟨2113457, 279274, 1, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc90_13a : arcOk 90 skip90 13 false ⟨2113457, 279274, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc90_13b : arcOk 90 skip90 13 true ⟨2113457, 279274, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail90a : tailOk 90 skip90 false 279274 158539 = true := by decide +kernel
theorem tail90b : tailOk 90 skip90 true 279274 158539 = true := by decide +kernel
theorem swept90 : Swept 90 skip90 := ⟨⟨_, (.cons arc90_0a arc90_0b (.cons arc90_1a arc90_1b (.cons arc90_2a arc90_2b (.cons arc90_3a arc90_3b (.cons
  arc90_4a arc90_4b (.cons arc90_5a arc90_5b (.cons arc90_6a arc90_6b (.cons arc90_7a arc90_7b (.cons arc90_8a arc90_8b (.cons arc90_9a arc90_9b
  (.cons arc90_10a arc90_10b (.cons arc90_11a arc90_11b (.cons arc90_12a arc90_12b (.cons arc90_13a arc90_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail90a⟩, ⟨_, _, tail90b⟩⟩

theorem arc91_0a : arcOk 91 skip91 0 false ⟨18902, 7323, 7, 6, 8, 6, 5, 68⟩ = true := by decide +kernel
theorem arc91_0b : arcOk 91 skip91 0 true ⟨18902, 7323, 7, 6, 9, 7, 5, 68⟩ = true := by decide +kernel
theorem arc91_1a : arcOk 91 skip91 1 false ⟨18902, 7323, 7, 6, 7, 5, 5, 69⟩ = true := by decide +kernel
theorem arc91_1b : arcOk 91 skip91 1 true ⟨18902, 7323, 7, 6, 9, 9, 5, 68⟩ = true := by decide +kernel
theorem arc91_2a : arcOk 91 skip91 2 false ⟨18902, 7323, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc91_2b : arcOk 91 skip91 2 true ⟨120735, 18902, 5, 7, 7, 7, 7, 69⟩ = true := by decide +kernel
theorem arc91_3a : arcOk 91 skip91 3 false ⟨18902, 7323, 7, 6, 7, 5, 5, 70⟩ = true := by decide +kernel
theorem arc91_3b : arcOk 91 skip91 3 true ⟨120735, 18902, 5, 7, 9, 9, 7, 68⟩ = true := by decide +kernel
theorem arc91_4a : arcOk 91 skip91 4 false ⟨120735, 18902, 5, 7, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc91_4b : arcOk 91 skip91 4 true ⟨139637, 18902, 5, 6, 8, 8, 8, 72⟩ = true := by decide +kernel
theorem arc91_5a : arcOk 91 skip91 5 false ⟨120735, 18902, 6, 6, 5, 3, 7, 69⟩ = true := by decide +kernel
theorem arc91_5b : arcOk 91 skip91 5 true ⟨139637, 18902, 5, 6, 11, 11, 8, 71⟩ = true := by decide +kernel
theorem arc91_6a : arcOk 91 skip91 6 false ⟨139637, 18902, 5, 6, 5, 3, 8, 66⟩ = true := by decide +kernel
theorem arc91_6b : arcOk 91 skip91 6 true ⟨139637, 18902, 5, 5, 11, 11, 9, 71⟩ = true := by decide +kernel
theorem arc91_7a : arcOk 91 skip91 7 false ⟨139637, 18902, 5, 5, 5, 3, 9, 66⟩ = true := by decide +kernel
theorem arc91_7b : arcOk 91 skip91 7 true ⟨139637, 18902, 5, 4, 11, 11, 10, 71⟩ = true := by decide +kernel
theorem arc91_8a : arcOk 91 skip91 8 false ⟨139637, 18902, 5, 4, 3, 2, 10, 71⟩ = true := by decide +kernel
theorem arc91_8b : arcOk 91 skip91 8 true ⟨139637, 18902, 5, 3, 10, 10, 11, 75⟩ = true := by decide +kernel
theorem arc91_9a : arcOk 91 skip91 9 false ⟨139637, 18902, 5, 3, 3, 2, 11, 67⟩ = true := by decide +kernel
theorem arc91_9b : arcOk 91 skip91 9 true ⟨139637, 437813, 5, 2, 10, 10, 12, 75⟩ = true := by decide +kernel
theorem arc91_10a : arcOk 91 skip91 10 false ⟨139637, 577450, 5, 2, 3, 2, 12, 66⟩ = true := by decide +kernel
theorem arc91_10b : arcOk 91 skip91 10 true ⟨1694546, 139637, 2, 4, 10, 10, 13, 75⟩ = true := by decide +kernel
theorem arc91_11a : arcOk 91 skip91 11 false ⟨1694546, 139637, 2, 4, 3, 2, 13, 67⟩ = true := by decide +kernel
theorem arc91_11b : arcOk 91 skip91 11 true ⟨1973820, 139637, 1, 4, 10, 10, 14, 75⟩ = true := by decide +kernel
theorem arc91_12a : arcOk 91 skip91 12 false ⟨2253094, 139637, 1, 4, 3, 2, 14, 67⟩ = true := by decide +kernel
theorem arc91_12b : arcOk 91 skip91 12 true ⟨2253094, 139637, 1, 3, 10, 10, 15, 75⟩ = true := by decide +kernel
theorem arc91_13a : arcOk 91 skip91 13 false ⟨2253094, 139637, 1, 3, 3, 2, 15, 68⟩ = true := by decide +kernel
theorem arc91_13b : arcOk 91 skip91 13 true ⟨2253094, 139637, 1, 2, 10, 10, 16, 75⟩ = true := by decide +kernel
theorem tail91a : tailOk 91 skip91 false 139637 18902 = true := by decide +kernel
theorem tail91b : tailOk 91 skip91 true 139637 18902 = true := by decide +kernel
theorem swept91 : Swept 91 skip91 := ⟨⟨_, (.cons arc91_0a arc91_0b (.cons arc91_1a arc91_1b (.cons arc91_2a arc91_2b (.cons arc91_3a arc91_3b (.cons
  arc91_4a arc91_4b (.cons arc91_5a arc91_5b (.cons arc91_6a arc91_6b (.cons arc91_7a arc91_7b (.cons arc91_8a arc91_8b (.cons arc91_9a arc91_9b
  (.cons arc91_10a arc91_10b (.cons arc91_11a arc91_11b (.cons arc91_12a arc91_12b (.cons arc91_13a arc91_13b .nil)))))))))))))), rfl⟩, ⟨_, _,
  tail91a⟩, ⟨_, _, tail91b⟩⟩

theorem sweeps23 : ∀ t, 88 ≤ t → t < 92 → Swept t (skipAt t) := by
  intro t a b
  have h : t = 88 ∨ t = 89 ∨ t = 90 ∨ t = 91 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact swept88
  · exact swept89
  · exact swept90
  · exact swept91

end AsIf.Tanf
