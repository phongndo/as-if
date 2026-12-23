import AsIf.MathCore.TanfRun
import AsIf.MathCore.TanfSkips

/-!
The C code of `tanf` on the inputs next to a midpoint for 120 ≤ t < 140. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem runs120_0 : skipOk keys 120 (skip120.take 25) = true := by decide +kernel
theorem runs120_1 : skipOk keys 120 ((skip120.drop 25).take 25) = true := by decide +kernel
theorem runs120_2 : skipOk keys 120 (((skip120.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs120_3 : skipOk keys 120 ((((skip120.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs120 : skipOk keys 120 skip120 = true := skipOk_split 25 runs120_0 (skipOk_split 25 runs120_1 (skipOk_split 25 runs120_2 runs120_3))

theorem runs121_0 : skipOk keys 121 (skip121.take 25) = true := by decide +kernel
theorem runs121_1 : skipOk keys 121 ((skip121.drop 25).take 25) = true := by decide +kernel
theorem runs121_2 : skipOk keys 121 (((skip121.drop 25).drop 25)) = true := by decide +kernel
theorem runs121 : skipOk keys 121 skip121 = true := skipOk_split 25 runs121_0 (skipOk_split 25 runs121_1 runs121_2)

theorem runs122_0 : skipOk keys 122 (skip122.take 25) = true := by decide +kernel
theorem runs122_1 : skipOk keys 122 ((skip122.drop 25).take 25) = true := by decide +kernel
theorem runs122_2 : skipOk keys 122 (((skip122.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs122_3 : skipOk keys 122 ((((skip122.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs122 : skipOk keys 122 skip122 = true := skipOk_split 25 runs122_0 (skipOk_split 25 runs122_1 (skipOk_split 25 runs122_2 runs122_3))

theorem runs123_0 : skipOk keys 123 (skip123.take 25) = true := by decide +kernel
theorem runs123_1 : skipOk keys 123 ((skip123.drop 25).take 25) = true := by decide +kernel
theorem runs123_2 : skipOk keys 123 (((skip123.drop 25).drop 25)) = true := by decide +kernel
theorem runs123 : skipOk keys 123 skip123 = true := skipOk_split 25 runs123_0 (skipOk_split 25 runs123_1 runs123_2)

theorem runs124_0 : skipOk keys 124 (skip124.take 25) = true := by decide +kernel
theorem runs124_1 : skipOk keys 124 ((skip124.drop 25).take 25) = true := by decide +kernel
theorem runs124_2 : skipOk keys 124 (((skip124.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs124_3 : skipOk keys 124 ((((skip124.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs124 : skipOk keys 124 skip124 = true := skipOk_split 25 runs124_0 (skipOk_split 25 runs124_1 (skipOk_split 25 runs124_2 runs124_3))

theorem runs125_0 : skipOk keys 125 (skip125.take 25) = true := by decide +kernel
theorem runs125_1 : skipOk keys 125 ((skip125.drop 25).take 25) = true := by decide +kernel
theorem runs125_2 : skipOk keys 125 (((skip125.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs125_3 : skipOk keys 125 ((((skip125.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs125 : skipOk keys 125 skip125 = true := skipOk_split 25 runs125_0 (skipOk_split 25 runs125_1 (skipOk_split 25 runs125_2 runs125_3))

theorem runs126_0 : skipOk keys 126 (skip126.take 25) = true := by decide +kernel
theorem runs126_1 : skipOk keys 126 ((skip126.drop 25).take 25) = true := by decide +kernel
theorem runs126_2 : skipOk keys 126 (((skip126.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs126_3 : skipOk keys 126 ((((skip126.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs126 : skipOk keys 126 skip126 = true := skipOk_split 25 runs126_0 (skipOk_split 25 runs126_1 (skipOk_split 25 runs126_2 runs126_3))

theorem runs127_0 : skipOk keys 127 (skip127.take 25) = true := by decide +kernel
theorem runs127_1 : skipOk keys 127 ((skip127.drop 25).take 25) = true := by decide +kernel
theorem runs127_2 : skipOk keys 127 (((skip127.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs127_3 : skipOk keys 127 ((((skip127.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs127 : skipOk keys 127 skip127 = true := skipOk_split 25 runs127_0 (skipOk_split 25 runs127_1 (skipOk_split 25 runs127_2 runs127_3))

theorem runs128_0 : skipOk keys 128 (skip128.take 25) = true := by decide +kernel
theorem runs128_1 : skipOk keys 128 ((skip128.drop 25).take 25) = true := by decide +kernel
theorem runs128_2 : skipOk keys 128 (((skip128.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs128_3 : skipOk keys 128 ((((skip128.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs128 : skipOk keys 128 skip128 = true := skipOk_split 25 runs128_0 (skipOk_split 25 runs128_1 (skipOk_split 25 runs128_2 runs128_3))

theorem runs129_0 : skipOk keys 129 (skip129.take 25) = true := by decide +kernel
theorem runs129_1 : skipOk keys 129 ((skip129.drop 25).take 25) = true := by decide +kernel
theorem runs129_2 : skipOk keys 129 (((skip129.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs129_3 : skipOk keys 129 ((((skip129.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs129 : skipOk keys 129 skip129 = true := skipOk_split 25 runs129_0 (skipOk_split 25 runs129_1 (skipOk_split 25 runs129_2 runs129_3))

theorem runs130_0 : skipOk keys 130 (skip130.take 25) = true := by decide +kernel
theorem runs130_1 : skipOk keys 130 ((skip130.drop 25).take 25) = true := by decide +kernel
theorem runs130_2 : skipOk keys 130 (((skip130.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs130_3 : skipOk keys 130 ((((skip130.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs130 : skipOk keys 130 skip130 = true := skipOk_split 25 runs130_0 (skipOk_split 25 runs130_1 (skipOk_split 25 runs130_2 runs130_3))

theorem runs131_0 : skipOk keys 131 (skip131.take 25) = true := by decide +kernel
theorem runs131_1 : skipOk keys 131 ((skip131.drop 25).take 25) = true := by decide +kernel
theorem runs131_2 : skipOk keys 131 (((skip131.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs131_3 : skipOk keys 131 ((((skip131.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs131 : skipOk keys 131 skip131 = true := skipOk_split 25 runs131_0 (skipOk_split 25 runs131_1 (skipOk_split 25 runs131_2 runs131_3))

theorem runs132_0 : skipOk keys 132 (skip132.take 25) = true := by decide +kernel
theorem runs132_1 : skipOk keys 132 ((skip132.drop 25).take 25) = true := by decide +kernel
theorem runs132_2 : skipOk keys 132 (((skip132.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs132_3 : skipOk keys 132 ((((skip132.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs132 : skipOk keys 132 skip132 = true := skipOk_split 25 runs132_0 (skipOk_split 25 runs132_1 (skipOk_split 25 runs132_2 runs132_3))

theorem runs133_0 : skipOk keys 133 (skip133.take 25) = true := by decide +kernel
theorem runs133_1 : skipOk keys 133 ((skip133.drop 25).take 25) = true := by decide +kernel
theorem runs133_2 : skipOk keys 133 (((skip133.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs133_3 : skipOk keys 133 ((((skip133.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs133 : skipOk keys 133 skip133 = true := skipOk_split 25 runs133_0 (skipOk_split 25 runs133_1 (skipOk_split 25 runs133_2 runs133_3))

theorem runs134_0 : skipOk keys 134 (skip134.take 25) = true := by decide +kernel
theorem runs134_1 : skipOk keys 134 ((skip134.drop 25).take 25) = true := by decide +kernel
theorem runs134_2 : skipOk keys 134 (((skip134.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs134_3 : skipOk keys 134 ((((skip134.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs134 : skipOk keys 134 skip134 = true := skipOk_split 25 runs134_0 (skipOk_split 25 runs134_1 (skipOk_split 25 runs134_2 runs134_3))

theorem runs135_0 : skipOk keys 135 (skip135.take 25) = true := by decide +kernel
theorem runs135_1 : skipOk keys 135 ((skip135.drop 25).take 25) = true := by decide +kernel
theorem runs135_2 : skipOk keys 135 (((skip135.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs135_3 : skipOk keys 135 ((((skip135.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs135 : skipOk keys 135 skip135 = true := skipOk_split 25 runs135_0 (skipOk_split 25 runs135_1 (skipOk_split 25 runs135_2 runs135_3))

theorem runs136_0 : skipOk keys 136 (skip136.take 25) = true := by decide +kernel
theorem runs136_1 : skipOk keys 136 ((skip136.drop 25).take 25) = true := by decide +kernel
theorem runs136_2 : skipOk keys 136 (((skip136.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs136_3 : skipOk keys 136 ((((skip136.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs136 : skipOk keys 136 skip136 = true := skipOk_split 25 runs136_0 (skipOk_split 25 runs136_1 (skipOk_split 25 runs136_2 runs136_3))

theorem runs137_0 : skipOk keys 137 (skip137.take 25) = true := by decide +kernel
theorem runs137_1 : skipOk keys 137 ((skip137.drop 25).take 25) = true := by decide +kernel
theorem runs137_2 : skipOk keys 137 (((skip137.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs137_3 : skipOk keys 137 ((((skip137.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs137 : skipOk keys 137 skip137 = true := skipOk_split 25 runs137_0 (skipOk_split 25 runs137_1 (skipOk_split 25 runs137_2 runs137_3))

theorem runs138_0 : skipOk keys 138 (skip138.take 25) = true := by decide +kernel
theorem runs138_1 : skipOk keys 138 ((skip138.drop 25).take 25) = true := by decide +kernel
theorem runs138_2 : skipOk keys 138 (((skip138.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs138_3 : skipOk keys 138 ((((skip138.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs138 : skipOk keys 138 skip138 = true := skipOk_split 25 runs138_0 (skipOk_split 25 runs138_1 (skipOk_split 25 runs138_2 runs138_3))

theorem runs139_0 : skipOk keys 139 (skip139.take 25) = true := by decide +kernel
theorem runs139_1 : skipOk keys 139 ((skip139.drop 25).take 25) = true := by decide +kernel
theorem runs139_2 : skipOk keys 139 (((skip139.drop 25).drop 25)) = true := by decide +kernel
theorem runs139 : skipOk keys 139 skip139 = true := skipOk_split 25 runs139_0 (skipOk_split 25 runs139_1 runs139_2)

theorem allRuns7 : ∀ t, 120 ≤ t → t < 140 → skipOk keys t (skipAt t) = true := by
  intro t a b
  have h : t = 120 ∨ t = 121 ∨ t = 122 ∨ t = 123 ∨ t = 124 ∨ t = 125 ∨ t = 126 ∨ t = 127 ∨ t = 128 ∨ t = 129 ∨ t = 130 ∨ t = 131 ∨ t = 132 ∨ t = 133 ∨
    t = 134 ∨ t = 135 ∨ t = 136 ∨ t = 137 ∨ t = 138 ∨ t = 139 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact runs120
  · exact runs121
  · exact runs122
  · exact runs123
  · exact runs124
  · exact runs125
  · exact runs126
  · exact runs127
  · exact runs128
  · exact runs129
  · exact runs130
  · exact runs131
  · exact runs132
  · exact runs133
  · exact runs134
  · exact runs135
  · exact runs136
  · exact runs137
  · exact runs138
  · exact runs139

end AsIf.Tanf
