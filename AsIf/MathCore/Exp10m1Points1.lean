import AsIf.MathCore.Exp10m1Runs
import AsIf.MathCore.Exp10m1Link

/-! The inputs that the sweeps of `exp10m1f` skip, part 1: each is computed on its own. -/

namespace AsIf.Exp10m1
open Power

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_points : pointRange checkNear hardWords fast patch0.g patch0.lo patch0.hi patch0.skip 0 patch0.skip.length = true := by decide +kernel
theorem patch1_points : pointRange checkNear hardWords fast patch1.g patch1.lo patch1.hi patch1.skip 0 patch1.skip.length = true := by decide +kernel
theorem patch2_points : pointRange checkNear hardWords fast patch2.g patch2.lo patch2.hi patch2.skip 0 patch2.skip.length = true := by decide +kernel
theorem patch3_points : pointRange checkNear hardWords fast patch3.g patch3.lo patch3.hi patch3.skip 0 patch3.skip.length = true := by decide +kernel
theorem patch4_points : pointRange checkNear hardWords fast patch4.g patch4.lo patch4.hi patch4.skip 0 patch4.skip.length = true := by decide +kernel
theorem patch5_points : pointRange checkNear hardWords fast patch5.g patch5.lo patch5.hi patch5.skip 0 patch5.skip.length = true := by decide +kernel
theorem patch6_points : pointRange checkNear hardWords fast patch6.g patch6.lo patch6.hi patch6.skip 0 patch6.skip.length = true := by decide +kernel
theorem patch7_points : pointRange checkNear hardWords fast patch7.g patch7.lo patch7.hi patch7.skip 0 patch7.skip.length = true := by decide +kernel
theorem patch8_points : pointRange checkNear hardWords fast patch8.g patch8.lo patch8.hi patch8.skip 0 patch8.skip.length = true := by decide +kernel
theorem patch9_points : pointRange checkNear hardWords fast patch9.g patch9.lo patch9.hi patch9.skip 0 patch9.skip.length = true := by decide +kernel
theorem patch10_points : pointRange checkNear hardWords fast patch10.g patch10.lo patch10.hi patch10.skip 0 patch10.skip.length = true := by decide +kernel
theorem patch11_points : pointRange checkNear hardWords fast patch11.g patch11.lo patch11.hi patch11.skip 0 patch11.skip.length = true := by decide +kernel
theorem patch12_points : pointRange checkNear hardWords fast patch12.g patch12.lo patch12.hi patch12.skip 0 patch12.skip.length = true := by decide +kernel
theorem patch13_points : pointRange checkNear hardWords fast patch13.g patch13.lo patch13.hi patch13.skip 0 patch13.skip.length = true := by decide +kernel
theorem patch14_points : pointRange checkNear hardWords fast patch14.g patch14.lo patch14.hi patch14.skip 0 patch14.skip.length = true := by decide +kernel
theorem patch15_points : pointRange checkNear hardWords fast patch15.g patch15.lo patch15.hi patch15.skip 0 patch15.skip.length = true := by decide +kernel
theorem patch16_points : pointRange checkNear hardWords fast patch16.g patch16.lo patch16.hi patch16.skip 0 patch16.skip.length = true := by decide +kernel
theorem patch17_points : pointRange checkNear hardWords fast patch17.g patch17.lo patch17.hi patch17.skip 0 patch17.skip.length = true := by decide +kernel
theorem patch18_points : pointRange checkNear hardWords fast patch18.g patch18.lo patch18.hi patch18.skip 0 patch18.skip.length = true := by decide +kernel
theorem patch19_points : pointRange checkNear hardWords fast patch19.g patch19.lo patch19.hi patch19.skip 0 patch19.skip.length = true := by decide +kernel
theorem patch20_points : pointRange checkNear hardWords fast patch20.g patch20.lo patch20.hi patch20.skip 0 patch20.skip.length = true := by decide +kernel
theorem patch21_points : pointRange checkNear hardWords fast patch21.g patch21.lo patch21.hi patch21.skip 0 patch21.skip.length = true := by decide +kernel
theorem patch22_points : pointRange checkNear hardWords fast patch22.g patch22.lo patch22.hi patch22.skip 0 patch22.skip.length = true := by decide +kernel
theorem patch23_points : pointRange checkNear hardWords fast patch23.g patch23.lo patch23.hi patch23.skip 0 patch23.skip.length = true := by decide +kernel
theorem patch24_points : pointRange checkNear hardWords fast patch24.g patch24.lo patch24.hi patch24.skip 0 patch24.skip.length = true := by decide +kernel
theorem patch25_points : pointRange checkNear hardWords fast patch25.g patch25.lo patch25.hi patch25.skip 0 patch25.skip.length = true := by decide +kernel
theorem patch26_points : pointRange checkNear hardWords fast patch26.g patch26.lo patch26.hi patch26.skip 0 patch26.skip.length = true := by decide +kernel
theorem patch27_points : pointRange checkNear hardWords fast patch27.g patch27.lo patch27.hi patch27.skip 0 patch27.skip.length = true := by decide +kernel
theorem patch28_points : pointRange checkNear hardWords fast patch28.g patch28.lo patch28.hi patch28.skip 0 patch28.skip.length = true := by decide +kernel
theorem patch29_points : pointRange checkNear hardWords fast patch29.g patch29.lo patch29.hi patch29.skip 0 patch29.skip.length = true := by decide +kernel
theorem patch30_points : pointRange checkNear hardWords fast patch30.g patch30.lo patch30.hi patch30.skip 0 patch30.skip.length = true := by decide +kernel
theorem patch31_points : pointRange checkNear hardWords fast patch31.g patch31.lo patch31.hi patch31.skip 0 patch31.skip.length = true := by decide +kernel
theorem patch32_points : pointRange checkNear hardWords fast patch32.g patch32.lo patch32.hi patch32.skip 0 patch32.skip.length = true := by decide +kernel
theorem patch33_points : pointRange checkNear hardWords fast patch33.g patch33.lo patch33.hi patch33.skip 0 patch33.skip.length = true := by decide +kernel
theorem patch34_points : pointRange checkNear hardWords fast patch34.g patch34.lo patch34.hi patch34.skip 0 patch34.skip.length = true := by decide +kernel
theorem patch35_points : pointRange checkNear hardWords fast patch35.g patch35.lo patch35.hi patch35.skip 0 patch35.skip.length = true := by decide +kernel
theorem patch36_points : pointRange checkNear hardWords fast patch36.g patch36.lo patch36.hi patch36.skip 0 patch36.skip.length = true := by decide +kernel
theorem patch37_points : pointRange checkNear hardWords fast patch37.g patch37.lo patch37.hi patch37.skip 0 patch37.skip.length = true := by decide +kernel
theorem patch38_points : pointRange checkNear hardWords fast patch38.g patch38.lo patch38.hi patch38.skip 0 patch38.skip.length = true := by decide +kernel
theorem patch39_points : pointRange checkNear hardWords fast patch39.g patch39.lo patch39.hi patch39.skip 0 patch39.skip.length = true := by decide +kernel
theorem patch40_points : pointRange checkNear hardWords fast patch40.g patch40.lo patch40.hi patch40.skip 0 patch40.skip.length = true := by decide +kernel
theorem patch41_points : pointRange checkNear hardWords fast patch41.g patch41.lo patch41.hi patch41.skip 0 patch41.skip.length = true := by decide +kernel
theorem patch42_points : pointRange checkNear hardWords fast patch42.g patch42.lo patch42.hi patch42.skip 0 patch42.skip.length = true := by decide +kernel
theorem patch43_points : pointRange checkNear hardWords fast patch43.g patch43.lo patch43.hi patch43.skip 0 patch43.skip.length = true := by decide +kernel
theorem patch44_points : pointRange checkNear hardWords fast patch44.g patch44.lo patch44.hi patch44.skip 0 patch44.skip.length = true := by decide +kernel
theorem patch45_points : pointRange checkNear hardWords fast patch45.g patch45.lo patch45.hi patch45.skip 0 patch45.skip.length = true := by decide +kernel
theorem patch46_points : pointRange checkNear hardWords fast patch46.g patch46.lo patch46.hi patch46.skip 0 patch46.skip.length = true := by decide +kernel
theorem patch47_points : pointRange checkNear hardWords fast patch47.g patch47.lo patch47.hi patch47.skip 0 patch47.skip.length = true := by decide +kernel
theorem patch48_points : pointRange checkNear hardWords fast patch48.g patch48.lo patch48.hi patch48.skip 0 patch48.skip.length = true := by decide +kernel
theorem patch49_points : pointRange checkNear hardWords fast patch49.g patch49.lo patch49.hi patch49.skip 0 patch49.skip.length = true := by decide +kernel
theorem patch50_points : pointRange checkNear hardWords fast patch50.g patch50.lo patch50.hi patch50.skip 0 patch50.skip.length = true := by decide +kernel
theorem patch51_points : pointRange checkNear hardWords fast patch51.g patch51.lo patch51.hi patch51.skip 0 patch51.skip.length = true := by decide +kernel
theorem patch52_points : pointRange checkNear hardWords fast patch52.g patch52.lo patch52.hi patch52.skip 0 patch52.skip.length = true := by decide +kernel
theorem patch53_points : pointRange checkNear hardWords fast patch53.g patch53.lo patch53.hi patch53.skip 0 patch53.skip.length = true := by decide +kernel
theorem patch54_points : pointRange checkNear hardWords fast patch54.g patch54.lo patch54.hi patch54.skip 0 patch54.skip.length = true := by decide +kernel
theorem patch55_points : pointRange checkNear hardWords fast patch55.g patch55.lo patch55.hi patch55.skip 0 patch55.skip.length = true := by decide +kernel
theorem patch56_points : pointRange checkNear hardWords fast patch56.g patch56.lo patch56.hi patch56.skip 0 patch56.skip.length = true := by decide +kernel
theorem patch57_points : pointRange checkNear hardWords fast patch57.g patch57.lo patch57.hi patch57.skip 0 patch57.skip.length = true := by decide +kernel
theorem patch58_points : pointRange checkNear hardWords fast patch58.g patch58.lo patch58.hi patch58.skip 0 patch58.skip.length = true := by decide +kernel
theorem patch59_points : pointRange checkNear hardWords fast patch59.g patch59.lo patch59.hi patch59.skip 0 patch59.skip.length = true := by decide +kernel
theorem patch60_points : pointRange checkNear hardWords fast patch60.g patch60.lo patch60.hi patch60.skip 0 patch60.skip.length = true := by decide +kernel
theorem patch61_points : pointRange checkNear hardWords fast patch61.g patch61.lo patch61.hi patch61.skip 0 patch61.skip.length = true := by decide +kernel
theorem patch62_points : pointRange checkNear hardWords fast patch62.g patch62.lo patch62.hi patch62.skip 0 patch62.skip.length = true := by decide +kernel
theorem patch63_points : pointRange checkNear hardWords fast patch63.g patch63.lo patch63.hi patch63.skip 0 patch63.skip.length = true := by decide +kernel
theorem patch64_points : pointRange checkNear hardWords fast patch64.g patch64.lo patch64.hi patch64.skip 0 patch64.skip.length = true := by decide +kernel
theorem patch65_points : pointRange checkNear hardWords fast patch65.g patch65.lo patch65.hi patch65.skip 0 patch65.skip.length = true := by decide +kernel
theorem patch66_points : pointRange checkNear hardWords fast patch66.g patch66.lo patch66.hi patch66.skip 0 patch66.skip.length = true := by decide +kernel
theorem patch67_points : pointRange checkNear hardWords fast patch67.g patch67.lo patch67.hi patch67.skip 0 patch67.skip.length = true := by decide +kernel
theorem patch68_points : pointRange checkNear hardWords fast patch68.g patch68.lo patch68.hi patch68.skip 0 patch68.skip.length = true := by decide +kernel
theorem patch69_points : pointRange checkNear hardWords fast patch69.g patch69.lo patch69.hi patch69.skip 0 patch69.skip.length = true := by decide +kernel
theorem patch70_points : pointRange checkNear hardWords fast patch70.g patch70.lo patch70.hi patch70.skip 0 patch70.skip.length = true := by decide +kernel
theorem patch71_points : pointRange checkNear hardWords fast patch71.g patch71.lo patch71.hi patch71.skip 0 patch71.skip.length = true := by decide +kernel
theorem patch72_points : pointRange checkNear hardWords fast patch72.g patch72.lo patch72.hi patch72.skip 0 patch72.skip.length = true := by decide +kernel
theorem patch73_points : pointRange checkNear hardWords fast patch73.g patch73.lo patch73.hi patch73.skip 0 patch73.skip.length = true := by decide +kernel
theorem patch74_points : pointRange checkNear hardWords fast patch74.g patch74.lo patch74.hi patch74.skip 0 patch74.skip.length = true := by decide +kernel
theorem patch75_points : pointRange checkNear hardWords fast patch75.g patch75.lo patch75.hi patch75.skip 0 patch75.skip.length = true := by decide +kernel
theorem patch76_points : pointRange checkNear hardWords fast patch76.g patch76.lo patch76.hi patch76.skip 0 patch76.skip.length = true := by decide +kernel
theorem patch77_points : pointRange checkNear hardWords fast patch77.g patch77.lo patch77.hi patch77.skip 0 patch77.skip.length = true := by decide +kernel
theorem patch78_points : pointRange checkNear hardWords fast patch78.g patch78.lo patch78.hi patch78.skip 0 patch78.skip.length = true := by decide +kernel
theorem patch79_points : pointRange checkNear hardWords fast patch79.g patch79.lo patch79.hi patch79.skip 0 patch79.skip.length = true := by decide +kernel
theorem patch80_points : pointRange checkNear hardWords fast patch80.g patch80.lo patch80.hi patch80.skip 0 patch80.skip.length = true := by decide +kernel
theorem patch81_points : pointRange checkNear hardWords fast patch81.g patch81.lo patch81.hi patch81.skip 0 patch81.skip.length = true := by decide +kernel
theorem patch82_points : pointRange checkNear hardWords fast patch82.g patch82.lo patch82.hi patch82.skip 0 patch82.skip.length = true := by decide +kernel
theorem patch83_points : pointRange checkNear hardWords fast patch83.g patch83.lo patch83.hi patch83.skip 0 patch83.skip.length = true := by decide +kernel
theorem patch84_points : pointRange checkNear hardWords fast patch84.g patch84.lo patch84.hi patch84.skip 0 patch84.skip.length = true := by decide +kernel
theorem patch85_points : pointRange checkNear hardWords fast patch85.g patch85.lo patch85.hi patch85.skip 0 patch85.skip.length = true := by decide +kernel
theorem patch86_points : pointRange checkNear hardWords fast patch86.g patch86.lo patch86.hi patch86.skip 0 patch86.skip.length = true := by decide +kernel
theorem patch87_points : pointRange checkNear hardWords fast patch87.g patch87.lo patch87.hi patch87.skip 0 patch87.skip.length = true := by decide +kernel
theorem patch88_points : pointRange checkNear hardWords fast patch88.g patch88.lo patch88.hi patch88.skip 0 patch88.skip.length = true := by decide +kernel
theorem patch89_points : pointRange checkNear hardWords fast patch89.g patch89.lo patch89.hi patch89.skip 0 patch89.skip.length = true := by decide +kernel
theorem patch90_points : pointRange checkNear hardWords fast patch90.g patch90.lo patch90.hi patch90.skip 0 patch90.skip.length = true := by decide +kernel
theorem patch91_points : pointRange checkNear hardWords fast patch91.g patch91.lo patch91.hi patch91.skip 0 patch91.skip.length = true := by decide +kernel
theorem patch92_points : pointRange checkNear hardWords fast patch92.g patch92.lo patch92.hi patch92.skip 0 patch92.skip.length = true := by decide +kernel
theorem patch93_points : pointRange checkNear hardWords fast patch93.g patch93.lo patch93.hi patch93.skip 0 patch93.skip.length = true := by decide +kernel
theorem patch94_points : pointRange checkNear hardWords fast patch94.g patch94.lo patch94.hi patch94.skip 0 patch94.skip.length = true := by decide +kernel
theorem patch95_points : pointRange checkNear hardWords fast patch95.g patch95.lo patch95.hi patch95.skip 0 patch95.skip.length = true := by decide +kernel
theorem patch96_points : pointRange checkNear hardWords fast patch96.g patch96.lo patch96.hi patch96.skip 0 patch96.skip.length = true := by decide +kernel
theorem patch97_points : pointRange checkNear hardWords fast patch97.g patch97.lo patch97.hi patch97.skip 0 patch97.skip.length = true := by decide +kernel
theorem patch98_points : pointRange checkNear hardWords fast patch98.g patch98.lo patch98.hi patch98.skip 0 patch98.skip.length = true := by decide +kernel
theorem patch99_points : pointRange checkNear hardWords fast patch99.g patch99.lo patch99.hi patch99.skip 0 patch99.skip.length = true := by decide +kernel
theorem patch100_points : pointRange checkNear hardWords fast patch100.g patch100.lo patch100.hi patch100.skip 0 patch100.skip.length = true := by decide +kernel
theorem patch101_points : pointRange checkNear hardWords fast patch101.g patch101.lo patch101.hi patch101.skip 0 patch101.skip.length = true := by decide +kernel
theorem patch102_points : pointRange checkNear hardWords fast patch102.g patch102.lo patch102.hi patch102.skip 0 patch102.skip.length = true := by decide +kernel
theorem patch103_points : pointRange checkNear hardWords fast patch103.g patch103.lo patch103.hi patch103.skip 0 patch103.skip.length = true := by decide +kernel
theorem patch104_points : pointRange checkNear hardWords fast patch104.g patch104.lo patch104.hi patch104.skip 0 patch104.skip.length = true := by decide +kernel
theorem patch105_points : pointRange checkNear hardWords fast patch105.g patch105.lo patch105.hi patch105.skip 0 patch105.skip.length = true := by decide +kernel
theorem patch106_points : pointRange checkNear hardWords fast patch106.g patch106.lo patch106.hi patch106.skip 0 patch106.skip.length = true := by decide +kernel
theorem patch107_points : pointRange checkNear hardWords fast patch107.g patch107.lo patch107.hi patch107.skip 0 patch107.skip.length = true := by decide +kernel
theorem patch108_points : pointRange checkNear hardWords fast patch108.g patch108.lo patch108.hi patch108.skip 0 patch108.skip.length = true := by decide +kernel
theorem patch109_points : pointRange checkNear hardWords fast patch109.g patch109.lo patch109.hi patch109.skip 0 patch109.skip.length = true := by decide +kernel
theorem patch110_points : pointRange checkNear hardWords fast patch110.g patch110.lo patch110.hi patch110.skip 0 patch110.skip.length = true := by decide +kernel
theorem patch111_points : pointRange checkNear hardWords fast patch111.g patch111.lo patch111.hi patch111.skip 0 patch111.skip.length = true := by decide +kernel
theorem patch112_points : pointRange checkNear hardWords fast patch112.g patch112.lo patch112.hi patch112.skip 0 patch112.skip.length = true := by decide +kernel
theorem patch113_points : pointRange checkNear hardWords fast patch113.g patch113.lo patch113.hi patch113.skip 0 patch113.skip.length = true := by decide +kernel
theorem patch114_points : pointRange checkNear hardWords fast patch114.g patch114.lo patch114.hi patch114.skip 0 patch114.skip.length = true := by decide +kernel
theorem patch115_points : pointRange checkNear hardWords fast patch115.g patch115.lo patch115.hi patch115.skip 0 patch115.skip.length = true := by decide +kernel
theorem patch116_points : pointRange checkNear hardWords fast patch116.g patch116.lo patch116.hi patch116.skip 0 patch116.skip.length = true := by decide +kernel
theorem patch117_points : pointRange checkNear hardWords fast patch117.g patch117.lo patch117.hi patch117.skip 0 patch117.skip.length = true := by decide +kernel
theorem patch118_points : pointRange checkNear hardWords fast patch118.g patch118.lo patch118.hi patch118.skip 0 patch118.skip.length = true := by decide +kernel
theorem patch119_points : pointRange checkNear hardWords fast patch119.g patch119.lo patch119.hi patch119.skip 0 patch119.skip.length = true := by decide +kernel
theorem patch120_points : pointRange checkNear hardWords fast patch120.g patch120.lo patch120.hi patch120.skip 0 patch120.skip.length = true := by decide +kernel
theorem patch121_points : pointRange checkNear hardWords fast patch121.g patch121.lo patch121.hi patch121.skip 0 patch121.skip.length = true := by decide +kernel
theorem patch122_points : pointRange checkNear hardWords fast patch122.g patch122.lo patch122.hi patch122.skip 0 patch122.skip.length = true := by decide +kernel
theorem patch123_points : pointRange checkNear hardWords fast patch123.g patch123.lo patch123.hi patch123.skip 0 patch123.skip.length = true := by decide +kernel
theorem patch124_points : pointRange checkNear hardWords fast patch124.g patch124.lo patch124.hi patch124.skip 0 patch124.skip.length = true := by decide +kernel
theorem patch125_points : pointRange checkNear hardWords fast patch125.g patch125.lo patch125.hi patch125.skip 0 patch125.skip.length = true := by decide +kernel
theorem patch126_points : pointRange checkNear hardWords fast patch126.g patch126.lo patch126.hi patch126.skip 0 patch126.skip.length = true := by decide +kernel
theorem patch127_points : pointRange checkNear hardWords fast patch127.g patch127.lo patch127.hi patch127.skip 0 patch127.skip.length = true := by decide +kernel
theorem patch128_points : pointRange checkNear hardWords fast patch128.g patch128.lo patch128.hi patch128.skip 0 patch128.skip.length = true := by decide +kernel
theorem patch129_points : pointRange checkNear hardWords fast patch129.g patch129.lo patch129.hi patch129.skip 0 patch129.skip.length = true := by decide +kernel
theorem patch130_points : pointRange checkNear hardWords fast patch130.g patch130.lo patch130.hi patch130.skip 0 patch130.skip.length = true := by decide +kernel
theorem patch131_points : pointRange checkNear hardWords fast patch131.g patch131.lo patch131.hi patch131.skip 0 patch131.skip.length = true := by decide +kernel

end AsIf.Exp10m1
