import AsIf.MathCore.TanfRun
import AsIf.MathCore.TanfSkips

/-!
The C code of `tanf` on the inputs next to a midpoint for 40 ≤ t < 60. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem runs40_0 : skipOk keys 40 (skip40.take 25) = true := by decide +kernel
theorem runs40_1 : skipOk keys 40 ((skip40.drop 25).take 25) = true := by decide +kernel
theorem runs40_2 : skipOk keys 40 (((skip40.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs40_3 : skipOk keys 40 ((((skip40.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs40 : skipOk keys 40 skip40 = true := skipOk_split 25 runs40_0 (skipOk_split 25 runs40_1 (skipOk_split 25 runs40_2 runs40_3))

theorem runs41_0 : skipOk keys 41 (skip41.take 25) = true := by decide +kernel
theorem runs41_1 : skipOk keys 41 ((skip41.drop 25).take 25) = true := by decide +kernel
theorem runs41_2 : skipOk keys 41 (((skip41.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs41_3 : skipOk keys 41 ((((skip41.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs41 : skipOk keys 41 skip41 = true := skipOk_split 25 runs41_0 (skipOk_split 25 runs41_1 (skipOk_split 25 runs41_2 runs41_3))

theorem runs42_0 : skipOk keys 42 (skip42.take 25) = true := by decide +kernel
theorem runs42_1 : skipOk keys 42 ((skip42.drop 25).take 25) = true := by decide +kernel
theorem runs42_2 : skipOk keys 42 (((skip42.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs42_3 : skipOk keys 42 ((((skip42.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs42 : skipOk keys 42 skip42 = true := skipOk_split 25 runs42_0 (skipOk_split 25 runs42_1 (skipOk_split 25 runs42_2 runs42_3))

theorem runs43_0 : skipOk keys 43 (skip43.take 25) = true := by decide +kernel
theorem runs43_1 : skipOk keys 43 ((skip43.drop 25).take 25) = true := by decide +kernel
theorem runs43_2 : skipOk keys 43 (((skip43.drop 25).drop 25)) = true := by decide +kernel
theorem runs43 : skipOk keys 43 skip43 = true := skipOk_split 25 runs43_0 (skipOk_split 25 runs43_1 runs43_2)

theorem runs44_0 : skipOk keys 44 (skip44.take 25) = true := by decide +kernel
theorem runs44_1 : skipOk keys 44 ((skip44.drop 25).take 25) = true := by decide +kernel
theorem runs44_2 : skipOk keys 44 (((skip44.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs44_3 : skipOk keys 44 ((((skip44.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs44 : skipOk keys 44 skip44 = true := skipOk_split 25 runs44_0 (skipOk_split 25 runs44_1 (skipOk_split 25 runs44_2 runs44_3))

theorem runs45_0 : skipOk keys 45 (skip45.take 25) = true := by decide +kernel
theorem runs45_1 : skipOk keys 45 ((skip45.drop 25).take 25) = true := by decide +kernel
theorem runs45_2 : skipOk keys 45 (((skip45.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs45_3 : skipOk keys 45 ((((skip45.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs45 : skipOk keys 45 skip45 = true := skipOk_split 25 runs45_0 (skipOk_split 25 runs45_1 (skipOk_split 25 runs45_2 runs45_3))

theorem runs46_0 : skipOk keys 46 (skip46.take 25) = true := by decide +kernel
theorem runs46_1 : skipOk keys 46 ((skip46.drop 25).take 25) = true := by decide +kernel
theorem runs46_2 : skipOk keys 46 (((skip46.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs46_3 : skipOk keys 46 ((((skip46.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs46 : skipOk keys 46 skip46 = true := skipOk_split 25 runs46_0 (skipOk_split 25 runs46_1 (skipOk_split 25 runs46_2 runs46_3))

theorem runs47_0 : skipOk keys 47 (skip47.take 25) = true := by decide +kernel
theorem runs47_1 : skipOk keys 47 ((skip47.drop 25).take 25) = true := by decide +kernel
theorem runs47_2 : skipOk keys 47 (((skip47.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs47_3 : skipOk keys 47 ((((skip47.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs47 : skipOk keys 47 skip47 = true := skipOk_split 25 runs47_0 (skipOk_split 25 runs47_1 (skipOk_split 25 runs47_2 runs47_3))

theorem runs48_0 : skipOk keys 48 (skip48.take 25) = true := by decide +kernel
theorem runs48_1 : skipOk keys 48 ((skip48.drop 25).take 25) = true := by decide +kernel
theorem runs48_2 : skipOk keys 48 (((skip48.drop 25).drop 25)) = true := by decide +kernel
theorem runs48 : skipOk keys 48 skip48 = true := skipOk_split 25 runs48_0 (skipOk_split 25 runs48_1 runs48_2)

theorem runs49_0 : skipOk keys 49 (skip49.take 25) = true := by decide +kernel
theorem runs49_1 : skipOk keys 49 ((skip49.drop 25).take 25) = true := by decide +kernel
theorem runs49_2 : skipOk keys 49 (((skip49.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs49_3 : skipOk keys 49 ((((skip49.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs49_4 : skipOk keys 49 (((((skip49.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs49 : skipOk keys 49 skip49 = true := skipOk_split 25 runs49_0 (skipOk_split 25 runs49_1 (skipOk_split 25 runs49_2 (skipOk_split 25 runs49_3 runs49_4)))

theorem runs50_0 : skipOk keys 50 (skip50.take 25) = true := by decide +kernel
theorem runs50_1 : skipOk keys 50 ((skip50.drop 25).take 25) = true := by decide +kernel
theorem runs50_2 : skipOk keys 50 (((skip50.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs50_3 : skipOk keys 50 ((((skip50.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs50 : skipOk keys 50 skip50 = true := skipOk_split 25 runs50_0 (skipOk_split 25 runs50_1 (skipOk_split 25 runs50_2 runs50_3))

theorem runs51_0 : skipOk keys 51 (skip51.take 25) = true := by decide +kernel
theorem runs51_1 : skipOk keys 51 ((skip51.drop 25).take 25) = true := by decide +kernel
theorem runs51_2 : skipOk keys 51 (((skip51.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs51_3 : skipOk keys 51 ((((skip51.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs51 : skipOk keys 51 skip51 = true := skipOk_split 25 runs51_0 (skipOk_split 25 runs51_1 (skipOk_split 25 runs51_2 runs51_3))

theorem runs52_0 : skipOk keys 52 (skip52.take 25) = true := by decide +kernel
theorem runs52_1 : skipOk keys 52 ((skip52.drop 25).take 25) = true := by decide +kernel
theorem runs52_2 : skipOk keys 52 (((skip52.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs52_3 : skipOk keys 52 ((((skip52.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs52 : skipOk keys 52 skip52 = true := skipOk_split 25 runs52_0 (skipOk_split 25 runs52_1 (skipOk_split 25 runs52_2 runs52_3))

theorem runs53_0 : skipOk keys 53 (skip53.take 25) = true := by decide +kernel
theorem runs53_1 : skipOk keys 53 ((skip53.drop 25).take 25) = true := by decide +kernel
theorem runs53_2 : skipOk keys 53 (((skip53.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs53_3 : skipOk keys 53 ((((skip53.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs53_4 : skipOk keys 53 (((((skip53.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs53 : skipOk keys 53 skip53 = true := skipOk_split 25 runs53_0 (skipOk_split 25 runs53_1 (skipOk_split 25 runs53_2 (skipOk_split 25 runs53_3 runs53_4)))

theorem runs54_0 : skipOk keys 54 (skip54.take 25) = true := by decide +kernel
theorem runs54_1 : skipOk keys 54 ((skip54.drop 25).take 25) = true := by decide +kernel
theorem runs54_2 : skipOk keys 54 (((skip54.drop 25).drop 25)) = true := by decide +kernel
theorem runs54 : skipOk keys 54 skip54 = true := skipOk_split 25 runs54_0 (skipOk_split 25 runs54_1 runs54_2)

theorem runs55_0 : skipOk keys 55 (skip55.take 25) = true := by decide +kernel
theorem runs55_1 : skipOk keys 55 ((skip55.drop 25).take 25) = true := by decide +kernel
theorem runs55_2 : skipOk keys 55 (((skip55.drop 25).drop 25)) = true := by decide +kernel
theorem runs55 : skipOk keys 55 skip55 = true := skipOk_split 25 runs55_0 (skipOk_split 25 runs55_1 runs55_2)

theorem runs56_0 : skipOk keys 56 (skip56.take 25) = true := by decide +kernel
theorem runs56_1 : skipOk keys 56 ((skip56.drop 25).take 25) = true := by decide +kernel
theorem runs56_2 : skipOk keys 56 (((skip56.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs56_3 : skipOk keys 56 ((((skip56.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs56 : skipOk keys 56 skip56 = true := skipOk_split 25 runs56_0 (skipOk_split 25 runs56_1 (skipOk_split 25 runs56_2 runs56_3))

theorem runs57_0 : skipOk keys 57 (skip57.take 25) = true := by decide +kernel
theorem runs57_1 : skipOk keys 57 ((skip57.drop 25).take 25) = true := by decide +kernel
theorem runs57_2 : skipOk keys 57 (((skip57.drop 25).drop 25)) = true := by decide +kernel
theorem runs57 : skipOk keys 57 skip57 = true := skipOk_split 25 runs57_0 (skipOk_split 25 runs57_1 runs57_2)

theorem runs58_0 : skipOk keys 58 (skip58.take 25) = true := by decide +kernel
theorem runs58_1 : skipOk keys 58 ((skip58.drop 25).take 25) = true := by decide +kernel
theorem runs58_2 : skipOk keys 58 (((skip58.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs58_3 : skipOk keys 58 ((((skip58.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs58_4 : skipOk keys 58 (((((skip58.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs58 : skipOk keys 58 skip58 = true := skipOk_split 25 runs58_0 (skipOk_split 25 runs58_1 (skipOk_split 25 runs58_2 (skipOk_split 25 runs58_3 runs58_4)))

theorem runs59_0 : skipOk keys 59 (skip59.take 25) = true := by decide +kernel
theorem runs59_1 : skipOk keys 59 ((skip59.drop 25).take 25) = true := by decide +kernel
theorem runs59_2 : skipOk keys 59 (((skip59.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs59_3 : skipOk keys 59 ((((skip59.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs59 : skipOk keys 59 skip59 = true := skipOk_split 25 runs59_0 (skipOk_split 25 runs59_1 (skipOk_split 25 runs59_2 runs59_3))

theorem allRuns3 : ∀ t, 40 ≤ t → t < 60 → skipOk keys t (skipAt t) = true := by
  intro t a b
  have h : t = 40 ∨ t = 41 ∨ t = 42 ∨ t = 43 ∨ t = 44 ∨ t = 45 ∨ t = 46 ∨ t = 47 ∨ t = 48 ∨ t = 49 ∨ t = 50 ∨ t = 51 ∨ t = 52 ∨ t = 53 ∨ t = 54 ∨ t =
    55 ∨ t = 56 ∨ t = 57 ∨ t = 58 ∨ t = 59 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact runs40
  · exact runs41
  · exact runs42
  · exact runs43
  · exact runs44
  · exact runs45
  · exact runs46
  · exact runs47
  · exact runs48
  · exact runs49
  · exact runs50
  · exact runs51
  · exact runs52
  · exact runs53
  · exact runs54
  · exact runs55
  · exact runs56
  · exact runs57
  · exact runs58
  · exact runs59

end AsIf.Tanf
