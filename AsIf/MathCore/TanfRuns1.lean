import AsIf.MathCore.TanfRun
import AsIf.MathCore.TanfSkips

/-!
The C code of `tanf` on the inputs next to a midpoint for 0 ≤ t < 20. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem runs0_0 : skipOk keys 0 (skip0.take 25) = true := by decide +kernel
theorem runs0_1 : skipOk keys 0 ((skip0.drop 25).take 25) = true := by decide +kernel
theorem runs0_2 : skipOk keys 0 (((skip0.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs0_3 : skipOk keys 0 ((((skip0.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs0 : skipOk keys 0 skip0 = true := skipOk_split 25 runs0_0 (skipOk_split 25 runs0_1 (skipOk_split 25 runs0_2 runs0_3))

theorem runs1_0 : skipOk keys 1 (skip1.take 25) = true := by decide +kernel
theorem runs1_1 : skipOk keys 1 ((skip1.drop 25).take 25) = true := by decide +kernel
theorem runs1_2 : skipOk keys 1 (((skip1.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs1_3 : skipOk keys 1 ((((skip1.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs1 : skipOk keys 1 skip1 = true := skipOk_split 25 runs1_0 (skipOk_split 25 runs1_1 (skipOk_split 25 runs1_2 runs1_3))

theorem runs2_0 : skipOk keys 2 (skip2.take 25) = true := by decide +kernel
theorem runs2_1 : skipOk keys 2 ((skip2.drop 25).take 25) = true := by decide +kernel
theorem runs2_2 : skipOk keys 2 (((skip2.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs2_3 : skipOk keys 2 ((((skip2.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs2 : skipOk keys 2 skip2 = true := skipOk_split 25 runs2_0 (skipOk_split 25 runs2_1 (skipOk_split 25 runs2_2 runs2_3))

theorem runs3_0 : skipOk keys 3 (skip3.take 25) = true := by decide +kernel
theorem runs3_1 : skipOk keys 3 ((skip3.drop 25).take 25) = true := by decide +kernel
theorem runs3_2 : skipOk keys 3 (((skip3.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs3_3 : skipOk keys 3 ((((skip3.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs3 : skipOk keys 3 skip3 = true := skipOk_split 25 runs3_0 (skipOk_split 25 runs3_1 (skipOk_split 25 runs3_2 runs3_3))

theorem runs4_0 : skipOk keys 4 (skip4.take 25) = true := by decide +kernel
theorem runs4_1 : skipOk keys 4 ((skip4.drop 25).take 25) = true := by decide +kernel
theorem runs4_2 : skipOk keys 4 (((skip4.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs4_3 : skipOk keys 4 ((((skip4.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs4 : skipOk keys 4 skip4 = true := skipOk_split 25 runs4_0 (skipOk_split 25 runs4_1 (skipOk_split 25 runs4_2 runs4_3))

theorem runs5_0 : skipOk keys 5 (skip5.take 25) = true := by decide +kernel
theorem runs5_1 : skipOk keys 5 ((skip5.drop 25).take 25) = true := by decide +kernel
theorem runs5_2 : skipOk keys 5 (((skip5.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs5_3 : skipOk keys 5 ((((skip5.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs5_4 : skipOk keys 5 (((((skip5.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs5 : skipOk keys 5 skip5 = true := skipOk_split 25 runs5_0 (skipOk_split 25 runs5_1 (skipOk_split 25 runs5_2 (skipOk_split 25 runs5_3 runs5_4)))

theorem runs6_0 : skipOk keys 6 (skip6.take 25) = true := by decide +kernel
theorem runs6_1 : skipOk keys 6 ((skip6.drop 25).take 25) = true := by decide +kernel
theorem runs6_2 : skipOk keys 6 (((skip6.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs6_3 : skipOk keys 6 ((((skip6.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs6_4 : skipOk keys 6 (((((skip6.drop 25).drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs6_5 : skipOk keys 6 ((((((skip6.drop 25).drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs6 : skipOk keys 6 skip6 = true := skipOk_split 25 runs6_0 (skipOk_split 25 runs6_1 (skipOk_split 25 runs6_2 (skipOk_split 25 runs6_3 (skipOk_split 25 runs6_4 runs6_5))))

theorem runs7_0 : skipOk keys 7 (skip7.take 25) = true := by decide +kernel
theorem runs7_1 : skipOk keys 7 ((skip7.drop 25).take 25) = true := by decide +kernel
theorem runs7_2 : skipOk keys 7 (((skip7.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs7_3 : skipOk keys 7 ((((skip7.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs7_4 : skipOk keys 7 (((((skip7.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs7 : skipOk keys 7 skip7 = true := skipOk_split 25 runs7_0 (skipOk_split 25 runs7_1 (skipOk_split 25 runs7_2 (skipOk_split 25 runs7_3 runs7_4)))

theorem runs8_0 : skipOk keys 8 (skip8.take 25) = true := by decide +kernel
theorem runs8_1 : skipOk keys 8 ((skip8.drop 25).take 25) = true := by decide +kernel
theorem runs8_2 : skipOk keys 8 (((skip8.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs8_3 : skipOk keys 8 ((((skip8.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs8_4 : skipOk keys 8 (((((skip8.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs8 : skipOk keys 8 skip8 = true := skipOk_split 25 runs8_0 (skipOk_split 25 runs8_1 (skipOk_split 25 runs8_2 (skipOk_split 25 runs8_3 runs8_4)))

theorem runs9_0 : skipOk keys 9 (skip9.take 25) = true := by decide +kernel
theorem runs9_1 : skipOk keys 9 ((skip9.drop 25).take 25) = true := by decide +kernel
theorem runs9_2 : skipOk keys 9 (((skip9.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs9_3 : skipOk keys 9 ((((skip9.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs9 : skipOk keys 9 skip9 = true := skipOk_split 25 runs9_0 (skipOk_split 25 runs9_1 (skipOk_split 25 runs9_2 runs9_3))

theorem runs10_0 : skipOk keys 10 (skip10.take 25) = true := by decide +kernel
theorem runs10_1 : skipOk keys 10 ((skip10.drop 25).take 25) = true := by decide +kernel
theorem runs10_2 : skipOk keys 10 (((skip10.drop 25).drop 25)) = true := by decide +kernel
theorem runs10 : skipOk keys 10 skip10 = true := skipOk_split 25 runs10_0 (skipOk_split 25 runs10_1 runs10_2)

theorem runs11_0 : skipOk keys 11 (skip11.take 25) = true := by decide +kernel
theorem runs11_1 : skipOk keys 11 ((skip11.drop 25).take 25) = true := by decide +kernel
theorem runs11_2 : skipOk keys 11 (((skip11.drop 25).drop 25)) = true := by decide +kernel
theorem runs11 : skipOk keys 11 skip11 = true := skipOk_split 25 runs11_0 (skipOk_split 25 runs11_1 runs11_2)

theorem runs12_0 : skipOk keys 12 (skip12.take 25) = true := by decide +kernel
theorem runs12_1 : skipOk keys 12 ((skip12.drop 25).take 25) = true := by decide +kernel
theorem runs12_2 : skipOk keys 12 (((skip12.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs12_3 : skipOk keys 12 ((((skip12.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs12 : skipOk keys 12 skip12 = true := skipOk_split 25 runs12_0 (skipOk_split 25 runs12_1 (skipOk_split 25 runs12_2 runs12_3))

theorem runs13_0 : skipOk keys 13 (skip13.take 25) = true := by decide +kernel
theorem runs13_1 : skipOk keys 13 ((skip13.drop 25).take 25) = true := by decide +kernel
theorem runs13_2 : skipOk keys 13 (((skip13.drop 25).drop 25)) = true := by decide +kernel
theorem runs13 : skipOk keys 13 skip13 = true := skipOk_split 25 runs13_0 (skipOk_split 25 runs13_1 runs13_2)

theorem runs14_0 : skipOk keys 14 (skip14.take 25) = true := by decide +kernel
theorem runs14_1 : skipOk keys 14 ((skip14.drop 25).take 25) = true := by decide +kernel
theorem runs14_2 : skipOk keys 14 (((skip14.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs14_3 : skipOk keys 14 ((((skip14.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs14 : skipOk keys 14 skip14 = true := skipOk_split 25 runs14_0 (skipOk_split 25 runs14_1 (skipOk_split 25 runs14_2 runs14_3))

theorem runs15_0 : skipOk keys 15 (skip15.take 25) = true := by decide +kernel
theorem runs15_1 : skipOk keys 15 ((skip15.drop 25).take 25) = true := by decide +kernel
theorem runs15_2 : skipOk keys 15 (((skip15.drop 25).drop 25)) = true := by decide +kernel
theorem runs15 : skipOk keys 15 skip15 = true := skipOk_split 25 runs15_0 (skipOk_split 25 runs15_1 runs15_2)

theorem runs16_0 : skipOk keys 16 (skip16.take 25) = true := by decide +kernel
theorem runs16_1 : skipOk keys 16 ((skip16.drop 25).take 25) = true := by decide +kernel
theorem runs16_2 : skipOk keys 16 (((skip16.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs16_3 : skipOk keys 16 ((((skip16.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs16 : skipOk keys 16 skip16 = true := skipOk_split 25 runs16_0 (skipOk_split 25 runs16_1 (skipOk_split 25 runs16_2 runs16_3))

theorem runs17_0 : skipOk keys 17 (skip17.take 25) = true := by decide +kernel
theorem runs17_1 : skipOk keys 17 ((skip17.drop 25).take 25) = true := by decide +kernel
theorem runs17_2 : skipOk keys 17 (((skip17.drop 25).drop 25)) = true := by decide +kernel
theorem runs17 : skipOk keys 17 skip17 = true := skipOk_split 25 runs17_0 (skipOk_split 25 runs17_1 runs17_2)

theorem runs18_0 : skipOk keys 18 (skip18.take 25) = true := by decide +kernel
theorem runs18_1 : skipOk keys 18 ((skip18.drop 25).take 25) = true := by decide +kernel
theorem runs18_2 : skipOk keys 18 (((skip18.drop 25).drop 25)) = true := by decide +kernel
theorem runs18 : skipOk keys 18 skip18 = true := skipOk_split 25 runs18_0 (skipOk_split 25 runs18_1 runs18_2)

theorem runs19_0 : skipOk keys 19 (skip19.take 25) = true := by decide +kernel
theorem runs19_1 : skipOk keys 19 ((skip19.drop 25).take 25) = true := by decide +kernel
theorem runs19_2 : skipOk keys 19 (((skip19.drop 25).drop 25)) = true := by decide +kernel
theorem runs19 : skipOk keys 19 skip19 = true := skipOk_split 25 runs19_0 (skipOk_split 25 runs19_1 runs19_2)

theorem allRuns1 : ∀ t, 0 ≤ t → t < 20 → skipOk keys t (skipAt t) = true := by
  intro t a b
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t =
    16 ∨ t = 17 ∨ t = 18 ∨ t = 19 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact runs0
  · exact runs1
  · exact runs2
  · exact runs3
  · exact runs4
  · exact runs5
  · exact runs6
  · exact runs7
  · exact runs8
  · exact runs9
  · exact runs10
  · exact runs11
  · exact runs12
  · exact runs13
  · exact runs14
  · exact runs15
  · exact runs16
  · exact runs17
  · exact runs18
  · exact runs19

end AsIf.Tanf
