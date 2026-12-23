import AsIf.MathCore.TanfRun
import AsIf.MathCore.TanfSkips

/-!
The C code of `tanf` on the inputs next to a midpoint for 20 ≤ t < 40. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem runs20_0 : skipOk keys 20 (skip20.take 25) = true := by decide +kernel
theorem runs20_1 : skipOk keys 20 ((skip20.drop 25).take 25) = true := by decide +kernel
theorem runs20_2 : skipOk keys 20 (((skip20.drop 25).drop 25)) = true := by decide +kernel
theorem runs20 : skipOk keys 20 skip20 = true := skipOk_split 25 runs20_0 (skipOk_split 25 runs20_1 runs20_2)

theorem runs21_0 : skipOk keys 21 (skip21.take 25) = true := by decide +kernel
theorem runs21_1 : skipOk keys 21 ((skip21.drop 25).take 25) = true := by decide +kernel
theorem runs21_2 : skipOk keys 21 (((skip21.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs21_3 : skipOk keys 21 ((((skip21.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs21 : skipOk keys 21 skip21 = true := skipOk_split 25 runs21_0 (skipOk_split 25 runs21_1 (skipOk_split 25 runs21_2 runs21_3))

theorem runs22_0 : skipOk keys 22 (skip22.take 25) = true := by decide +kernel
theorem runs22_1 : skipOk keys 22 ((skip22.drop 25).take 25) = true := by decide +kernel
theorem runs22_2 : skipOk keys 22 (((skip22.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs22_3 : skipOk keys 22 ((((skip22.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs22 : skipOk keys 22 skip22 = true := skipOk_split 25 runs22_0 (skipOk_split 25 runs22_1 (skipOk_split 25 runs22_2 runs22_3))

theorem runs23_0 : skipOk keys 23 (skip23.take 25) = true := by decide +kernel
theorem runs23_1 : skipOk keys 23 ((skip23.drop 25).take 25) = true := by decide +kernel
theorem runs23_2 : skipOk keys 23 (((skip23.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs23_3 : skipOk keys 23 ((((skip23.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs23 : skipOk keys 23 skip23 = true := skipOk_split 25 runs23_0 (skipOk_split 25 runs23_1 (skipOk_split 25 runs23_2 runs23_3))

theorem runs24_0 : skipOk keys 24 (skip24.take 25) = true := by decide +kernel
theorem runs24_1 : skipOk keys 24 ((skip24.drop 25).take 25) = true := by decide +kernel
theorem runs24_2 : skipOk keys 24 (((skip24.drop 25).drop 25)) = true := by decide +kernel
theorem runs24 : skipOk keys 24 skip24 = true := skipOk_split 25 runs24_0 (skipOk_split 25 runs24_1 runs24_2)

theorem runs25_0 : skipOk keys 25 (skip25.take 25) = true := by decide +kernel
theorem runs25_1 : skipOk keys 25 ((skip25.drop 25).take 25) = true := by decide +kernel
theorem runs25_2 : skipOk keys 25 (((skip25.drop 25).drop 25)) = true := by decide +kernel
theorem runs25 : skipOk keys 25 skip25 = true := skipOk_split 25 runs25_0 (skipOk_split 25 runs25_1 runs25_2)

theorem runs26_0 : skipOk keys 26 (skip26.take 25) = true := by decide +kernel
theorem runs26_1 : skipOk keys 26 ((skip26.drop 25).take 25) = true := by decide +kernel
theorem runs26_2 : skipOk keys 26 (((skip26.drop 25).drop 25)) = true := by decide +kernel
theorem runs26 : skipOk keys 26 skip26 = true := skipOk_split 25 runs26_0 (skipOk_split 25 runs26_1 runs26_2)

theorem runs27_0 : skipOk keys 27 (skip27.take 25) = true := by decide +kernel
theorem runs27_1 : skipOk keys 27 ((skip27.drop 25).take 25) = true := by decide +kernel
theorem runs27_2 : skipOk keys 27 (((skip27.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs27_3 : skipOk keys 27 ((((skip27.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs27 : skipOk keys 27 skip27 = true := skipOk_split 25 runs27_0 (skipOk_split 25 runs27_1 (skipOk_split 25 runs27_2 runs27_3))

theorem runs28_0 : skipOk keys 28 (skip28.take 25) = true := by decide +kernel
theorem runs28_1 : skipOk keys 28 ((skip28.drop 25).take 25) = true := by decide +kernel
theorem runs28_2 : skipOk keys 28 (((skip28.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs28_3 : skipOk keys 28 ((((skip28.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs28 : skipOk keys 28 skip28 = true := skipOk_split 25 runs28_0 (skipOk_split 25 runs28_1 (skipOk_split 25 runs28_2 runs28_3))

theorem runs29_0 : skipOk keys 29 (skip29.take 25) = true := by decide +kernel
theorem runs29_1 : skipOk keys 29 ((skip29.drop 25).take 25) = true := by decide +kernel
theorem runs29_2 : skipOk keys 29 (((skip29.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs29_3 : skipOk keys 29 ((((skip29.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs29 : skipOk keys 29 skip29 = true := skipOk_split 25 runs29_0 (skipOk_split 25 runs29_1 (skipOk_split 25 runs29_2 runs29_3))

theorem runs30_0 : skipOk keys 30 (skip30.take 25) = true := by decide +kernel
theorem runs30_1 : skipOk keys 30 ((skip30.drop 25).take 25) = true := by decide +kernel
theorem runs30_2 : skipOk keys 30 (((skip30.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs30_3 : skipOk keys 30 ((((skip30.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs30_4 : skipOk keys 30 (((((skip30.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs30 : skipOk keys 30 skip30 = true := skipOk_split 25 runs30_0 (skipOk_split 25 runs30_1 (skipOk_split 25 runs30_2 (skipOk_split 25 runs30_3 runs30_4)))

theorem runs31_0 : skipOk keys 31 (skip31.take 25) = true := by decide +kernel
theorem runs31_1 : skipOk keys 31 ((skip31.drop 25).take 25) = true := by decide +kernel
theorem runs31_2 : skipOk keys 31 (((skip31.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs31_3 : skipOk keys 31 ((((skip31.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs31 : skipOk keys 31 skip31 = true := skipOk_split 25 runs31_0 (skipOk_split 25 runs31_1 (skipOk_split 25 runs31_2 runs31_3))

theorem runs32_0 : skipOk keys 32 (skip32.take 25) = true := by decide +kernel
theorem runs32_1 : skipOk keys 32 ((skip32.drop 25).take 25) = true := by decide +kernel
theorem runs32_2 : skipOk keys 32 (((skip32.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs32_3 : skipOk keys 32 ((((skip32.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs32 : skipOk keys 32 skip32 = true := skipOk_split 25 runs32_0 (skipOk_split 25 runs32_1 (skipOk_split 25 runs32_2 runs32_3))

theorem runs33_0 : skipOk keys 33 (skip33.take 25) = true := by decide +kernel
theorem runs33_1 : skipOk keys 33 ((skip33.drop 25).take 25) = true := by decide +kernel
theorem runs33_2 : skipOk keys 33 (((skip33.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs33_3 : skipOk keys 33 ((((skip33.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs33 : skipOk keys 33 skip33 = true := skipOk_split 25 runs33_0 (skipOk_split 25 runs33_1 (skipOk_split 25 runs33_2 runs33_3))

theorem runs34_0 : skipOk keys 34 (skip34.take 25) = true := by decide +kernel
theorem runs34_1 : skipOk keys 34 ((skip34.drop 25).take 25) = true := by decide +kernel
theorem runs34_2 : skipOk keys 34 (((skip34.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs34_3 : skipOk keys 34 ((((skip34.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs34_4 : skipOk keys 34 (((((skip34.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs34 : skipOk keys 34 skip34 = true := skipOk_split 25 runs34_0 (skipOk_split 25 runs34_1 (skipOk_split 25 runs34_2 (skipOk_split 25 runs34_3 runs34_4)))

theorem runs35_0 : skipOk keys 35 (skip35.take 25) = true := by decide +kernel
theorem runs35_1 : skipOk keys 35 ((skip35.drop 25).take 25) = true := by decide +kernel
theorem runs35_2 : skipOk keys 35 (((skip35.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs35_3 : skipOk keys 35 ((((skip35.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs35 : skipOk keys 35 skip35 = true := skipOk_split 25 runs35_0 (skipOk_split 25 runs35_1 (skipOk_split 25 runs35_2 runs35_3))

theorem runs36_0 : skipOk keys 36 (skip36.take 25) = true := by decide +kernel
theorem runs36_1 : skipOk keys 36 ((skip36.drop 25).take 25) = true := by decide +kernel
theorem runs36_2 : skipOk keys 36 (((skip36.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs36_3 : skipOk keys 36 ((((skip36.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs36 : skipOk keys 36 skip36 = true := skipOk_split 25 runs36_0 (skipOk_split 25 runs36_1 (skipOk_split 25 runs36_2 runs36_3))

theorem runs37_0 : skipOk keys 37 (skip37.take 25) = true := by decide +kernel
theorem runs37_1 : skipOk keys 37 ((skip37.drop 25).take 25) = true := by decide +kernel
theorem runs37_2 : skipOk keys 37 (((skip37.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs37_3 : skipOk keys 37 ((((skip37.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs37 : skipOk keys 37 skip37 = true := skipOk_split 25 runs37_0 (skipOk_split 25 runs37_1 (skipOk_split 25 runs37_2 runs37_3))

theorem runs38_0 : skipOk keys 38 (skip38.take 25) = true := by decide +kernel
theorem runs38_1 : skipOk keys 38 ((skip38.drop 25).take 25) = true := by decide +kernel
theorem runs38_2 : skipOk keys 38 (((skip38.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs38_3 : skipOk keys 38 ((((skip38.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs38 : skipOk keys 38 skip38 = true := skipOk_split 25 runs38_0 (skipOk_split 25 runs38_1 (skipOk_split 25 runs38_2 runs38_3))

theorem runs39_0 : skipOk keys 39 (skip39.take 25) = true := by decide +kernel
theorem runs39_1 : skipOk keys 39 ((skip39.drop 25).take 25) = true := by decide +kernel
theorem runs39_2 : skipOk keys 39 (((skip39.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs39_3 : skipOk keys 39 ((((skip39.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs39 : skipOk keys 39 skip39 = true := skipOk_split 25 runs39_0 (skipOk_split 25 runs39_1 (skipOk_split 25 runs39_2 runs39_3))

theorem allRuns2 : ∀ t, 20 ≤ t → t < 40 → skipOk keys t (skipAt t) = true := by
  intro t a b
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 ∨ t = 31 ∨ t = 32 ∨ t = 33 ∨ t = 34 ∨ t =
    35 ∨ t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 39 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact runs20
  · exact runs21
  · exact runs22
  · exact runs23
  · exact runs24
  · exact runs25
  · exact runs26
  · exact runs27
  · exact runs28
  · exact runs29
  · exact runs30
  · exact runs31
  · exact runs32
  · exact runs33
  · exact runs34
  · exact runs35
  · exact runs36
  · exact runs37
  · exact runs38
  · exact runs39

end AsIf.Tanf
