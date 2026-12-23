import AsIf.MathCore.TanfRun
import AsIf.MathCore.TanfSkips

/-!
The C code of `tanf` on the inputs next to a midpoint for 100 ≤ t < 120. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem runs100_0 : skipOk keys 100 (skip100.take 25) = true := by decide +kernel
theorem runs100_1 : skipOk keys 100 ((skip100.drop 25).take 25) = true := by decide +kernel
theorem runs100_2 : skipOk keys 100 (((skip100.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs100_3 : skipOk keys 100 ((((skip100.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs100 : skipOk keys 100 skip100 = true := skipOk_split 25 runs100_0 (skipOk_split 25 runs100_1 (skipOk_split 25 runs100_2 runs100_3))

theorem runs101_0 : skipOk keys 101 (skip101.take 25) = true := by decide +kernel
theorem runs101_1 : skipOk keys 101 ((skip101.drop 25).take 25) = true := by decide +kernel
theorem runs101_2 : skipOk keys 101 (((skip101.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs101_3 : skipOk keys 101 ((((skip101.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs101 : skipOk keys 101 skip101 = true := skipOk_split 25 runs101_0 (skipOk_split 25 runs101_1 (skipOk_split 25 runs101_2 runs101_3))

theorem runs102_0 : skipOk keys 102 (skip102.take 25) = true := by decide +kernel
theorem runs102_1 : skipOk keys 102 ((skip102.drop 25).take 25) = true := by decide +kernel
theorem runs102_2 : skipOk keys 102 (((skip102.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs102_3 : skipOk keys 102 ((((skip102.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs102 : skipOk keys 102 skip102 = true := skipOk_split 25 runs102_0 (skipOk_split 25 runs102_1 (skipOk_split 25 runs102_2 runs102_3))

theorem runs103_0 : skipOk keys 103 (skip103.take 25) = true := by decide +kernel
theorem runs103_1 : skipOk keys 103 ((skip103.drop 25).take 25) = true := by decide +kernel
theorem runs103_2 : skipOk keys 103 (((skip103.drop 25).drop 25)) = true := by decide +kernel
theorem runs103 : skipOk keys 103 skip103 = true := skipOk_split 25 runs103_0 (skipOk_split 25 runs103_1 runs103_2)

theorem runs104_0 : skipOk keys 104 (skip104.take 25) = true := by decide +kernel
theorem runs104_1 : skipOk keys 104 ((skip104.drop 25).take 25) = true := by decide +kernel
theorem runs104_2 : skipOk keys 104 (((skip104.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs104_3 : skipOk keys 104 ((((skip104.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs104 : skipOk keys 104 skip104 = true := skipOk_split 25 runs104_0 (skipOk_split 25 runs104_1 (skipOk_split 25 runs104_2 runs104_3))

theorem runs105_0 : skipOk keys 105 (skip105.take 25) = true := by decide +kernel
theorem runs105_1 : skipOk keys 105 ((skip105.drop 25).take 25) = true := by decide +kernel
theorem runs105_2 : skipOk keys 105 (((skip105.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs105_3 : skipOk keys 105 ((((skip105.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs105 : skipOk keys 105 skip105 = true := skipOk_split 25 runs105_0 (skipOk_split 25 runs105_1 (skipOk_split 25 runs105_2 runs105_3))

theorem runs106_0 : skipOk keys 106 (skip106.take 25) = true := by decide +kernel
theorem runs106_1 : skipOk keys 106 ((skip106.drop 25).take 25) = true := by decide +kernel
theorem runs106_2 : skipOk keys 106 (((skip106.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs106_3 : skipOk keys 106 ((((skip106.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs106 : skipOk keys 106 skip106 = true := skipOk_split 25 runs106_0 (skipOk_split 25 runs106_1 (skipOk_split 25 runs106_2 runs106_3))

theorem runs107_0 : skipOk keys 107 (skip107.take 25) = true := by decide +kernel
theorem runs107_1 : skipOk keys 107 ((skip107.drop 25).take 25) = true := by decide +kernel
theorem runs107_2 : skipOk keys 107 (((skip107.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs107_3 : skipOk keys 107 ((((skip107.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs107 : skipOk keys 107 skip107 = true := skipOk_split 25 runs107_0 (skipOk_split 25 runs107_1 (skipOk_split 25 runs107_2 runs107_3))

theorem runs108_0 : skipOk keys 108 (skip108.take 25) = true := by decide +kernel
theorem runs108_1 : skipOk keys 108 ((skip108.drop 25).take 25) = true := by decide +kernel
theorem runs108_2 : skipOk keys 108 (((skip108.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs108_3 : skipOk keys 108 ((((skip108.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs108 : skipOk keys 108 skip108 = true := skipOk_split 25 runs108_0 (skipOk_split 25 runs108_1 (skipOk_split 25 runs108_2 runs108_3))

theorem runs109_0 : skipOk keys 109 (skip109.take 25) = true := by decide +kernel
theorem runs109_1 : skipOk keys 109 ((skip109.drop 25).take 25) = true := by decide +kernel
theorem runs109_2 : skipOk keys 109 (((skip109.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs109_3 : skipOk keys 109 ((((skip109.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs109 : skipOk keys 109 skip109 = true := skipOk_split 25 runs109_0 (skipOk_split 25 runs109_1 (skipOk_split 25 runs109_2 runs109_3))

theorem runs110_0 : skipOk keys 110 (skip110.take 25) = true := by decide +kernel
theorem runs110_1 : skipOk keys 110 ((skip110.drop 25).take 25) = true := by decide +kernel
theorem runs110_2 : skipOk keys 110 (((skip110.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs110_3 : skipOk keys 110 ((((skip110.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs110 : skipOk keys 110 skip110 = true := skipOk_split 25 runs110_0 (skipOk_split 25 runs110_1 (skipOk_split 25 runs110_2 runs110_3))

theorem runs111_0 : skipOk keys 111 (skip111.take 25) = true := by decide +kernel
theorem runs111_1 : skipOk keys 111 ((skip111.drop 25).take 25) = true := by decide +kernel
theorem runs111_2 : skipOk keys 111 (((skip111.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs111_3 : skipOk keys 111 ((((skip111.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs111 : skipOk keys 111 skip111 = true := skipOk_split 25 runs111_0 (skipOk_split 25 runs111_1 (skipOk_split 25 runs111_2 runs111_3))

theorem runs112_0 : skipOk keys 112 (skip112.take 25) = true := by decide +kernel
theorem runs112_1 : skipOk keys 112 ((skip112.drop 25).take 25) = true := by decide +kernel
theorem runs112_2 : skipOk keys 112 (((skip112.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs112_3 : skipOk keys 112 ((((skip112.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs112 : skipOk keys 112 skip112 = true := skipOk_split 25 runs112_0 (skipOk_split 25 runs112_1 (skipOk_split 25 runs112_2 runs112_3))

theorem runs113_0 : skipOk keys 113 (skip113.take 25) = true := by decide +kernel
theorem runs113_1 : skipOk keys 113 ((skip113.drop 25).take 25) = true := by decide +kernel
theorem runs113_2 : skipOk keys 113 (((skip113.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs113_3 : skipOk keys 113 ((((skip113.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs113 : skipOk keys 113 skip113 = true := skipOk_split 25 runs113_0 (skipOk_split 25 runs113_1 (skipOk_split 25 runs113_2 runs113_3))

theorem runs114_0 : skipOk keys 114 (skip114.take 25) = true := by decide +kernel
theorem runs114_1 : skipOk keys 114 ((skip114.drop 25).take 25) = true := by decide +kernel
theorem runs114_2 : skipOk keys 114 (((skip114.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs114_3 : skipOk keys 114 ((((skip114.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs114 : skipOk keys 114 skip114 = true := skipOk_split 25 runs114_0 (skipOk_split 25 runs114_1 (skipOk_split 25 runs114_2 runs114_3))

theorem runs115_0 : skipOk keys 115 (skip115.take 25) = true := by decide +kernel
theorem runs115_1 : skipOk keys 115 ((skip115.drop 25).take 25) = true := by decide +kernel
theorem runs115_2 : skipOk keys 115 (((skip115.drop 25).drop 25)) = true := by decide +kernel
theorem runs115 : skipOk keys 115 skip115 = true := skipOk_split 25 runs115_0 (skipOk_split 25 runs115_1 runs115_2)

theorem runs116_0 : skipOk keys 116 (skip116.take 25) = true := by decide +kernel
theorem runs116_1 : skipOk keys 116 ((skip116.drop 25).take 25) = true := by decide +kernel
theorem runs116_2 : skipOk keys 116 (((skip116.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs116_3 : skipOk keys 116 ((((skip116.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs116 : skipOk keys 116 skip116 = true := skipOk_split 25 runs116_0 (skipOk_split 25 runs116_1 (skipOk_split 25 runs116_2 runs116_3))

theorem runs117_0 : skipOk keys 117 (skip117.take 25) = true := by decide +kernel
theorem runs117_1 : skipOk keys 117 ((skip117.drop 25).take 25) = true := by decide +kernel
theorem runs117_2 : skipOk keys 117 (((skip117.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs117_3 : skipOk keys 117 ((((skip117.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs117_4 : skipOk keys 117 (((((skip117.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs117 : skipOk keys 117 skip117 = true := skipOk_split 25 runs117_0 (skipOk_split 25 runs117_1 (skipOk_split 25 runs117_2 (skipOk_split 25 runs117_3 runs117_4)))

theorem runs118_0 : skipOk keys 118 (skip118.take 25) = true := by decide +kernel
theorem runs118_1 : skipOk keys 118 ((skip118.drop 25).take 25) = true := by decide +kernel
theorem runs118_2 : skipOk keys 118 (((skip118.drop 25).drop 25)) = true := by decide +kernel
theorem runs118 : skipOk keys 118 skip118 = true := skipOk_split 25 runs118_0 (skipOk_split 25 runs118_1 runs118_2)

theorem runs119_0 : skipOk keys 119 (skip119.take 25) = true := by decide +kernel
theorem runs119_1 : skipOk keys 119 ((skip119.drop 25).take 25) = true := by decide +kernel
theorem runs119_2 : skipOk keys 119 (((skip119.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs119_3 : skipOk keys 119 ((((skip119.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs119 : skipOk keys 119 skip119 = true := skipOk_split 25 runs119_0 (skipOk_split 25 runs119_1 (skipOk_split 25 runs119_2 runs119_3))

theorem allRuns6 : ∀ t, 100 ≤ t → t < 120 → skipOk keys t (skipAt t) = true := by
  intro t a b
  have h : t = 100 ∨ t = 101 ∨ t = 102 ∨ t = 103 ∨ t = 104 ∨ t = 105 ∨ t = 106 ∨ t = 107 ∨ t = 108 ∨ t = 109 ∨ t = 110 ∨ t = 111 ∨ t = 112 ∨ t = 113 ∨
    t = 114 ∨ t = 115 ∨ t = 116 ∨ t = 117 ∨ t = 118 ∨ t = 119 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact runs100
  · exact runs101
  · exact runs102
  · exact runs103
  · exact runs104
  · exact runs105
  · exact runs106
  · exact runs107
  · exact runs108
  · exact runs109
  · exact runs110
  · exact runs111
  · exact runs112
  · exact runs113
  · exact runs114
  · exact runs115
  · exact runs116
  · exact runs117
  · exact runs118
  · exact runs119

end AsIf.Tanf
