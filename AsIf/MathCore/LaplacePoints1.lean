import AsIf.MathCore.LaplaceRuns
import AsIf.MathCore.LaplaceMain

/-! The inputs that the sweeps of `laplace_cdff` skip, part 1: each is computed on its own. -/

namespace AsIf.Laplace
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_points : patch0.points 2 mirrored highP 0 patch0.skip.length = true := by decide +kernel
theorem patch1_points : patch1.points 2 mirrored highP 0 patch1.skip.length = true := by decide +kernel
theorem patch2_points : patch2.points 2 mirrored highP 0 patch2.skip.length = true := by decide +kernel
theorem patch3_points : patch3.points 2 mirrored highP 0 patch3.skip.length = true := by decide +kernel
theorem patch4_points : patch4.points 2 mirrored highP 0 patch4.skip.length = true := by decide +kernel
theorem patch5_points : patch5.points 2 mirrored highP 0 patch5.skip.length = true := by decide +kernel
theorem patch6_points : patch6.points 2 mirrored highP 0 patch6.skip.length = true := by decide +kernel
theorem patch7_points : patch7.points 2 mirrored highP 0 patch7.skip.length = true := by decide +kernel
theorem patch8_points : patch8.points 2 mirrored highP 0 patch8.skip.length = true := by decide +kernel
theorem patch9_points : patch9.points 2 mirrored highP 0 patch9.skip.length = true := by decide +kernel
theorem patch10_points : patch10.points 2 mirrored highP 0 patch10.skip.length = true := by decide +kernel
theorem patch11_points : patch11.points 2 mirrored highP 0 patch11.skip.length = true := by decide +kernel
theorem patch12_points : patch12.points 2 mirrored highP 0 patch12.skip.length = true := by decide +kernel
theorem patch13_points : patch13.points 2 mirrored highP 0 patch13.skip.length = true := by decide +kernel
theorem patch14_points : patch14.points 2 mirrored highP 0 patch14.skip.length = true := by decide +kernel
theorem patch15_points : patch15.points 2 mirrored highP 0 patch15.skip.length = true := by decide +kernel
theorem patch16_points : patch16.points 2 mirrored highP 0 patch16.skip.length = true := by decide +kernel
theorem patch17_points : patch17.points 2 mirrored highP 0 patch17.skip.length = true := by decide +kernel
theorem patch18_points : patch18.points 2 mirrored highP 0 patch18.skip.length = true := by decide +kernel
theorem patch19_points : patch19.points 2 mirrored highP 0 patch19.skip.length = true := by decide +kernel
theorem patch20_points : patch20.points 2 mirrored highP 0 patch20.skip.length = true := by decide +kernel
theorem patch21_points : patch21.points 2 mirrored highP 0 patch21.skip.length = true := by decide +kernel

end AsIf.Laplace
