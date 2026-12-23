import AsIf.MathCore.SeluRuns

/-! The inputs that the sweeps of `seluf` skip, part 1: each is computed on its own. -/

namespace AsIf.Selu

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_points : points patch0.g patch0.lo patch0.hi patch0.skip 0 patch0.skip.length = true := by decide +kernel
theorem patch1_points_0 : points patch1.g patch1.lo patch1.hi patch1.skip 0 24 = true := by decide +kernel
theorem patch1_points_1 : points patch1.g patch1.lo patch1.hi patch1.skip 24 24 = true := by decide +kernel
theorem patch1_points : points patch1.g patch1.lo patch1.hi patch1.skip 0 patch1.skip.length = true :=
  Power.pointRange_join patch1_points_0 patch1_points_1 rfl rfl
theorem patch2_points : points patch2.g patch2.lo patch2.hi patch2.skip 0 patch2.skip.length = true := by decide +kernel
theorem patch3_points : points patch3.g patch3.lo patch3.hi patch3.skip 0 patch3.skip.length = true := by decide +kernel
theorem patch4_points : points patch4.g patch4.lo patch4.hi patch4.skip 0 patch4.skip.length = true := by decide +kernel
theorem patch5_points : points patch5.g patch5.lo patch5.hi patch5.skip 0 patch5.skip.length = true := by decide +kernel
theorem patch6_points : points patch6.g patch6.lo patch6.hi patch6.skip 0 patch6.skip.length = true := by decide +kernel
theorem patch7_points : points patch7.g patch7.lo patch7.hi patch7.skip 0 patch7.skip.length = true := by decide +kernel
theorem patch8_points : points patch8.g patch8.lo patch8.hi patch8.skip 0 patch8.skip.length = true := by decide +kernel
theorem patch9_points : points patch9.g patch9.lo patch9.hi patch9.skip 0 patch9.skip.length = true := by decide +kernel
theorem patch10_points : points patch10.g patch10.lo patch10.hi patch10.skip 0 patch10.skip.length = true := by decide +kernel
theorem patch11_points : points patch11.g patch11.lo patch11.hi patch11.skip 0 patch11.skip.length = true := by decide +kernel
theorem patch12_points : points patch12.g patch12.lo patch12.hi patch12.skip 0 patch12.skip.length = true := by decide +kernel
theorem patch13_points : points patch13.g patch13.lo patch13.hi patch13.skip 0 patch13.skip.length = true := by decide +kernel
theorem patch14_points : points patch14.g patch14.lo patch14.hi patch14.skip 0 patch14.skip.length = true := by decide +kernel
theorem patch15_points : points patch15.g patch15.lo patch15.hi patch15.skip 0 patch15.skip.length = true := by decide +kernel
theorem patch16_points : points patch16.g patch16.lo patch16.hi patch16.skip 0 patch16.skip.length = true := by decide +kernel
theorem patch17_points : points patch17.g patch17.lo patch17.hi patch17.skip 0 patch17.skip.length = true := by decide +kernel
theorem patch18_points : points patch18.g patch18.lo patch18.hi patch18.skip 0 patch18.skip.length = true := by decide +kernel
theorem patch19_points : points patch19.g patch19.lo patch19.hi patch19.skip 0 patch19.skip.length = true := by decide +kernel
theorem patch20_points : points patch20.g patch20.lo patch20.hi patch20.skip 0 patch20.skip.length = true := by decide +kernel
theorem patch21_points : points patch21.g patch21.lo patch21.hi patch21.skip 0 patch21.skip.length = true := by decide +kernel
theorem patch22_points : points patch22.g patch22.lo patch22.hi patch22.skip 0 patch22.skip.length = true := by decide +kernel
theorem patch23_points : points patch23.g patch23.lo patch23.hi patch23.skip 0 patch23.skip.length = true := by decide +kernel
theorem patch24_points : points patch24.g patch24.lo patch24.hi patch24.skip 0 patch24.skip.length = true := by decide +kernel
theorem patch25_points : points patch25.g patch25.lo patch25.hi patch25.skip 0 patch25.skip.length = true := by decide +kernel
theorem patch26_points : points patch26.g patch26.lo patch26.hi patch26.skip 0 patch26.skip.length = true := by decide +kernel
theorem patch27_points : points patch27.g patch27.lo patch27.hi patch27.skip 0 patch27.skip.length = true := by decide +kernel
theorem patch28_points : points patch28.g patch28.lo patch28.hi patch28.skip 0 patch28.skip.length = true := by decide +kernel
theorem patch29_points : points patch29.g patch29.lo patch29.hi patch29.skip 0 patch29.skip.length = true := by decide +kernel
theorem patch30_points : points patch30.g patch30.lo patch30.hi patch30.skip 0 patch30.skip.length = true := by decide +kernel
theorem patch31_points : points patch31.g patch31.lo patch31.hi patch31.skip 0 patch31.skip.length = true := by decide +kernel
theorem patch32_points : points patch32.g patch32.lo patch32.hi patch32.skip 0 patch32.skip.length = true := by decide +kernel
theorem patch33_points : points patch33.g patch33.lo patch33.hi patch33.skip 0 patch33.skip.length = true := by decide +kernel
theorem patch34_points : points patch34.g patch34.lo patch34.hi patch34.skip 0 patch34.skip.length = true := by decide +kernel
theorem patch35_points : points patch35.g patch35.lo patch35.hi patch35.skip 0 patch35.skip.length = true := by decide +kernel
theorem patch36_points : points patch36.g patch36.lo patch36.hi patch36.skip 0 patch36.skip.length = true := by decide +kernel
theorem patch37_points : points patch37.g patch37.lo patch37.hi patch37.skip 0 patch37.skip.length = true := by decide +kernel
theorem patch38_points : points patch38.g patch38.lo patch38.hi patch38.skip 0 patch38.skip.length = true := by decide +kernel
theorem patch39_points : points patch39.g patch39.lo patch39.hi patch39.skip 0 patch39.skip.length = true := by decide +kernel
theorem patch40_points : points patch40.g patch40.lo patch40.hi patch40.skip 0 patch40.skip.length = true := by decide +kernel
theorem patch41_points : points patch41.g patch41.lo patch41.hi patch41.skip 0 patch41.skip.length = true := by decide +kernel
theorem patch42_points : points patch42.g patch42.lo patch42.hi patch42.skip 0 patch42.skip.length = true := by decide +kernel
theorem patch43_points : points patch43.g patch43.lo patch43.hi patch43.skip 0 patch43.skip.length = true := by decide +kernel
theorem patch44_points : points patch44.g patch44.lo patch44.hi patch44.skip 0 patch44.skip.length = true := by decide +kernel
theorem patch45_points : points patch45.g patch45.lo patch45.hi patch45.skip 0 patch45.skip.length = true := by decide +kernel
theorem patch46_points : points patch46.g patch46.lo patch46.hi patch46.skip 0 patch46.skip.length = true := by decide +kernel
theorem patch47_points : points patch47.g patch47.lo patch47.hi patch47.skip 0 patch47.skip.length = true := by decide +kernel
theorem patch48_points : points patch48.g patch48.lo patch48.hi patch48.skip 0 patch48.skip.length = true := by decide +kernel
theorem patch49_points : points patch49.g patch49.lo patch49.hi patch49.skip 0 patch49.skip.length = true := by decide +kernel
theorem patch50_points : points patch50.g patch50.lo patch50.hi patch50.skip 0 patch50.skip.length = true := by decide +kernel
theorem patch51_points : points patch51.g patch51.lo patch51.hi patch51.skip 0 patch51.skip.length = true := by decide +kernel
theorem patch52_points : points patch52.g patch52.lo patch52.hi patch52.skip 0 patch52.skip.length = true := by decide +kernel
theorem patch53_points : points patch53.g patch53.lo patch53.hi patch53.skip 0 patch53.skip.length = true := by decide +kernel
theorem patch54_points : points patch54.g patch54.lo patch54.hi patch54.skip 0 patch54.skip.length = true := by decide +kernel
theorem patch55_points : points patch55.g patch55.lo patch55.hi patch55.skip 0 patch55.skip.length = true := by decide +kernel
theorem patch56_points : points patch56.g patch56.lo patch56.hi patch56.skip 0 patch56.skip.length = true := by decide +kernel
theorem patch57_points : points patch57.g patch57.lo patch57.hi patch57.skip 0 patch57.skip.length = true := by decide +kernel
theorem patch58_points : points patch58.g patch58.lo patch58.hi patch58.skip 0 patch58.skip.length = true := by decide +kernel
theorem patch59_points : points patch59.g patch59.lo patch59.hi patch59.skip 0 patch59.skip.length = true := by decide +kernel
theorem patch60_points : points patch60.g patch60.lo patch60.hi patch60.skip 0 patch60.skip.length = true := by decide +kernel
theorem patch61_points : points patch61.g patch61.lo patch61.hi patch61.skip 0 patch61.skip.length = true := by decide +kernel
theorem patch62_points : points patch62.g patch62.lo patch62.hi patch62.skip 0 patch62.skip.length = true := by decide +kernel
theorem patch63_points : points patch63.g patch63.lo patch63.hi patch63.skip 0 patch63.skip.length = true := by decide +kernel
theorem patch64_points : points patch64.g patch64.lo patch64.hi patch64.skip 0 patch64.skip.length = true := by decide +kernel
theorem patch65_points : points patch65.g patch65.lo patch65.hi patch65.skip 0 patch65.skip.length = true := by decide +kernel
theorem patch66_points : points patch66.g patch66.lo patch66.hi patch66.skip 0 patch66.skip.length = true := by decide +kernel
theorem patch67_points : points patch67.g patch67.lo patch67.hi patch67.skip 0 patch67.skip.length = true := by decide +kernel
theorem patch68_points : points patch68.g patch68.lo patch68.hi patch68.skip 0 patch68.skip.length = true := by decide +kernel
theorem patch69_points : points patch69.g patch69.lo patch69.hi patch69.skip 0 patch69.skip.length = true := by decide +kernel
theorem patch70_points : points patch70.g patch70.lo patch70.hi patch70.skip 0 patch70.skip.length = true := by decide +kernel

end AsIf.Selu
