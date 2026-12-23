import AsIf.MathCore.TanfRun
import AsIf.MathCore.TanfSkips

/-!
The C code of `tanf` on the inputs next to a midpoint for 60 ≤ t < 80. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem runs60_0 : skipOk keys 60 (skip60.take 25) = true := by decide +kernel
theorem runs60_1 : skipOk keys 60 ((skip60.drop 25).take 25) = true := by decide +kernel
theorem runs60_2 : skipOk keys 60 (((skip60.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs60_3 : skipOk keys 60 ((((skip60.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs60 : skipOk keys 60 skip60 = true := skipOk_split 25 runs60_0 (skipOk_split 25 runs60_1 (skipOk_split 25 runs60_2 runs60_3))

theorem runs61_0 : skipOk keys 61 (skip61.take 25) = true := by decide +kernel
theorem runs61_1 : skipOk keys 61 ((skip61.drop 25).take 25) = true := by decide +kernel
theorem runs61_2 : skipOk keys 61 (((skip61.drop 25).drop 25)) = true := by decide +kernel
theorem runs61 : skipOk keys 61 skip61 = true := skipOk_split 25 runs61_0 (skipOk_split 25 runs61_1 runs61_2)

theorem runs62_0 : skipOk keys 62 (skip62.take 25) = true := by decide +kernel
theorem runs62_1 : skipOk keys 62 ((skip62.drop 25).take 25) = true := by decide +kernel
theorem runs62_2 : skipOk keys 62 (((skip62.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs62_3 : skipOk keys 62 ((((skip62.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs62 : skipOk keys 62 skip62 = true := skipOk_split 25 runs62_0 (skipOk_split 25 runs62_1 (skipOk_split 25 runs62_2 runs62_3))

theorem runs63_0 : skipOk keys 63 (skip63.take 25) = true := by decide +kernel
theorem runs63_1 : skipOk keys 63 ((skip63.drop 25).take 25) = true := by decide +kernel
theorem runs63_2 : skipOk keys 63 (((skip63.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs63_3 : skipOk keys 63 ((((skip63.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs63 : skipOk keys 63 skip63 = true := skipOk_split 25 runs63_0 (skipOk_split 25 runs63_1 (skipOk_split 25 runs63_2 runs63_3))

theorem runs64_0 : skipOk keys 64 (skip64.take 25) = true := by decide +kernel
theorem runs64_1 : skipOk keys 64 ((skip64.drop 25).take 25) = true := by decide +kernel
theorem runs64_2 : skipOk keys 64 (((skip64.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs64_3 : skipOk keys 64 ((((skip64.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs64 : skipOk keys 64 skip64 = true := skipOk_split 25 runs64_0 (skipOk_split 25 runs64_1 (skipOk_split 25 runs64_2 runs64_3))

theorem runs65_0 : skipOk keys 65 (skip65.take 25) = true := by decide +kernel
theorem runs65_1 : skipOk keys 65 ((skip65.drop 25).take 25) = true := by decide +kernel
theorem runs65_2 : skipOk keys 65 (((skip65.drop 25).drop 25)) = true := by decide +kernel
theorem runs65 : skipOk keys 65 skip65 = true := skipOk_split 25 runs65_0 (skipOk_split 25 runs65_1 runs65_2)

theorem runs66_0 : skipOk keys 66 (skip66.take 25) = true := by decide +kernel
theorem runs66_1 : skipOk keys 66 ((skip66.drop 25).take 25) = true := by decide +kernel
theorem runs66_2 : skipOk keys 66 (((skip66.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs66_3 : skipOk keys 66 ((((skip66.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs66 : skipOk keys 66 skip66 = true := skipOk_split 25 runs66_0 (skipOk_split 25 runs66_1 (skipOk_split 25 runs66_2 runs66_3))

theorem runs67_0 : skipOk keys 67 (skip67.take 25) = true := by decide +kernel
theorem runs67_1 : skipOk keys 67 ((skip67.drop 25).take 25) = true := by decide +kernel
theorem runs67_2 : skipOk keys 67 (((skip67.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs67_3 : skipOk keys 67 ((((skip67.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs67 : skipOk keys 67 skip67 = true := skipOk_split 25 runs67_0 (skipOk_split 25 runs67_1 (skipOk_split 25 runs67_2 runs67_3))

theorem runs68_0 : skipOk keys 68 (skip68.take 25) = true := by decide +kernel
theorem runs68_1 : skipOk keys 68 ((skip68.drop 25).take 25) = true := by decide +kernel
theorem runs68_2 : skipOk keys 68 (((skip68.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs68_3 : skipOk keys 68 ((((skip68.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs68 : skipOk keys 68 skip68 = true := skipOk_split 25 runs68_0 (skipOk_split 25 runs68_1 (skipOk_split 25 runs68_2 runs68_3))

theorem runs69_0 : skipOk keys 69 (skip69.take 25) = true := by decide +kernel
theorem runs69_1 : skipOk keys 69 ((skip69.drop 25).take 25) = true := by decide +kernel
theorem runs69_2 : skipOk keys 69 (((skip69.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs69_3 : skipOk keys 69 ((((skip69.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs69 : skipOk keys 69 skip69 = true := skipOk_split 25 runs69_0 (skipOk_split 25 runs69_1 (skipOk_split 25 runs69_2 runs69_3))

theorem runs70_0 : skipOk keys 70 (skip70.take 25) = true := by decide +kernel
theorem runs70_1 : skipOk keys 70 ((skip70.drop 25).take 25) = true := by decide +kernel
theorem runs70_2 : skipOk keys 70 (((skip70.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs70_3 : skipOk keys 70 ((((skip70.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs70 : skipOk keys 70 skip70 = true := skipOk_split 25 runs70_0 (skipOk_split 25 runs70_1 (skipOk_split 25 runs70_2 runs70_3))

theorem runs71_0 : skipOk keys 71 (skip71.take 25) = true := by decide +kernel
theorem runs71_1 : skipOk keys 71 ((skip71.drop 25).take 25) = true := by decide +kernel
theorem runs71_2 : skipOk keys 71 (((skip71.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs71_3 : skipOk keys 71 ((((skip71.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs71 : skipOk keys 71 skip71 = true := skipOk_split 25 runs71_0 (skipOk_split 25 runs71_1 (skipOk_split 25 runs71_2 runs71_3))

theorem runs72_0 : skipOk keys 72 (skip72.take 25) = true := by decide +kernel
theorem runs72_1 : skipOk keys 72 ((skip72.drop 25).take 25) = true := by decide +kernel
theorem runs72_2 : skipOk keys 72 (((skip72.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs72_3 : skipOk keys 72 ((((skip72.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs72_4 : skipOk keys 72 (((((skip72.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs72 : skipOk keys 72 skip72 = true := skipOk_split 25 runs72_0 (skipOk_split 25 runs72_1 (skipOk_split 25 runs72_2 (skipOk_split 25 runs72_3 runs72_4)))

theorem runs73_0 : skipOk keys 73 (skip73.take 25) = true := by decide +kernel
theorem runs73_1 : skipOk keys 73 ((skip73.drop 25).take 25) = true := by decide +kernel
theorem runs73_2 : skipOk keys 73 (((skip73.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs73_3 : skipOk keys 73 ((((skip73.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs73 : skipOk keys 73 skip73 = true := skipOk_split 25 runs73_0 (skipOk_split 25 runs73_1 (skipOk_split 25 runs73_2 runs73_3))

theorem runs74_0 : skipOk keys 74 (skip74.take 25) = true := by decide +kernel
theorem runs74_1 : skipOk keys 74 ((skip74.drop 25).take 25) = true := by decide +kernel
theorem runs74_2 : skipOk keys 74 (((skip74.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs74_3 : skipOk keys 74 ((((skip74.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs74 : skipOk keys 74 skip74 = true := skipOk_split 25 runs74_0 (skipOk_split 25 runs74_1 (skipOk_split 25 runs74_2 runs74_3))

theorem runs75_0 : skipOk keys 75 (skip75.take 25) = true := by decide +kernel
theorem runs75_1 : skipOk keys 75 ((skip75.drop 25).take 25) = true := by decide +kernel
theorem runs75_2 : skipOk keys 75 (((skip75.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs75_3 : skipOk keys 75 ((((skip75.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs75 : skipOk keys 75 skip75 = true := skipOk_split 25 runs75_0 (skipOk_split 25 runs75_1 (skipOk_split 25 runs75_2 runs75_3))

theorem runs76_0 : skipOk keys 76 (skip76.take 25) = true := by decide +kernel
theorem runs76_1 : skipOk keys 76 ((skip76.drop 25).take 25) = true := by decide +kernel
theorem runs76_2 : skipOk keys 76 (((skip76.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs76_3 : skipOk keys 76 ((((skip76.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs76 : skipOk keys 76 skip76 = true := skipOk_split 25 runs76_0 (skipOk_split 25 runs76_1 (skipOk_split 25 runs76_2 runs76_3))

theorem runs77_0 : skipOk keys 77 (skip77.take 25) = true := by decide +kernel
theorem runs77_1 : skipOk keys 77 ((skip77.drop 25).take 25) = true := by decide +kernel
theorem runs77_2 : skipOk keys 77 (((skip77.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs77_3 : skipOk keys 77 ((((skip77.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs77 : skipOk keys 77 skip77 = true := skipOk_split 25 runs77_0 (skipOk_split 25 runs77_1 (skipOk_split 25 runs77_2 runs77_3))

theorem runs78_0 : skipOk keys 78 (skip78.take 25) = true := by decide +kernel
theorem runs78_1 : skipOk keys 78 ((skip78.drop 25).take 25) = true := by decide +kernel
theorem runs78_2 : skipOk keys 78 (((skip78.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs78_3 : skipOk keys 78 ((((skip78.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs78 : skipOk keys 78 skip78 = true := skipOk_split 25 runs78_0 (skipOk_split 25 runs78_1 (skipOk_split 25 runs78_2 runs78_3))

theorem runs79_0 : skipOk keys 79 (skip79.take 25) = true := by decide +kernel
theorem runs79_1 : skipOk keys 79 ((skip79.drop 25).take 25) = true := by decide +kernel
theorem runs79_2 : skipOk keys 79 (((skip79.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs79_3 : skipOk keys 79 ((((skip79.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs79_4 : skipOk keys 79 (((((skip79.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs79 : skipOk keys 79 skip79 = true := skipOk_split 25 runs79_0 (skipOk_split 25 runs79_1 (skipOk_split 25 runs79_2 (skipOk_split 25 runs79_3 runs79_4)))

theorem allRuns4 : ∀ t, 60 ≤ t → t < 80 → skipOk keys t (skipAt t) = true := by
  intro t a b
  have h : t = 60 ∨ t = 61 ∨ t = 62 ∨ t = 63 ∨ t = 64 ∨ t = 65 ∨ t = 66 ∨ t = 67 ∨ t = 68 ∨ t = 69 ∨ t = 70 ∨ t = 71 ∨ t = 72 ∨ t = 73 ∨ t = 74 ∨ t =
    75 ∨ t = 76 ∨ t = 77 ∨ t = 78 ∨ t = 79 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact runs60
  · exact runs61
  · exact runs62
  · exact runs63
  · exact runs64
  · exact runs65
  · exact runs66
  · exact runs67
  · exact runs68
  · exact runs69
  · exact runs70
  · exact runs71
  · exact runs72
  · exact runs73
  · exact runs74
  · exact runs75
  · exact runs76
  · exact runs77
  · exact runs78
  · exact runs79

end AsIf.Tanf
