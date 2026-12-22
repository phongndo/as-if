import AsIf.MathCore.SincosSweep1
import AsIf.MathCore.SincosSweep2
import AsIf.MathCore.SincosSweep3
import AsIf.MathCore.SincosSweep4
import AsIf.MathCore.SincosSweep5
import AsIf.MathCore.SincosSweep6
import AsIf.MathCore.SincosPoints1
import AsIf.MathCore.SincosPoints2
import AsIf.MathCore.SincosPoints3
import AsIf.MathCore.SincosPoints4
import AsIf.MathCore.SincosPoints5
import AsIf.MathCore.SincosPoints6
import AsIf.MathCore.SincosPoints7
import AsIf.MathCore.SincosPoints8

/-! Every run is clear, and its exceptions are fine. -/

namespace AsIf.Sincos

theorem clear_run {i : Nat} (h : i < 60) : (nth i).clear = true := by
  by_cases h1 : i < 13
  · have := sweep1 (i-0) (by omega)
    rwa [show 0+(i-0) = i by omega] at this
  by_cases h2 : i < 25
  · have := sweep2 (i-13) (by omega)
    rwa [show 13+(i-13) = i by omega] at this
  by_cases h3 : i < 37
  · have := sweep3 (i-25) (by omega)
    rwa [show 25+(i-25) = i by omega] at this
  by_cases h4 : i < 47
  · have := sweep4 (i-37) (by omega)
    rwa [show 37+(i-37) = i by omega] at this
  by_cases h5 : i < 53
  · have := sweep5 (i-47) (by omega)
    rwa [show 47+(i-47) = i by omega] at this
  · have := sweep6 (i-53) (by omega)
    rwa [show 53+(i-53) = i by omega] at this

theorem points_run {i : Nat} (h : i < 60) : pointsOk (nth i) = true := by
  by_cases h1 : i < 8
  · have := points1 (i-0) (by omega)
    rwa [show 0+(i-0) = i by omega] at this
  by_cases h2 : i < 16
  · have := points2 (i-8) (by omega)
    rwa [show 8+(i-8) = i by omega] at this
  by_cases h3 : i < 24
  · have := points3 (i-16) (by omega)
    rwa [show 16+(i-16) = i by omega] at this
  by_cases h4 : i < 32
  · have := points4 (i-24) (by omega)
    rwa [show 24+(i-24) = i by omega] at this
  by_cases h5 : i < 40
  · have := points5 (i-32) (by omega)
    rwa [show 32+(i-32) = i by omega] at this
  by_cases h6 : i < 47
  · have := points6 (i-40) (by omega)
    rwa [show 40+(i-40) = i by omega] at this
  by_cases h7 : i < 55
  · have := points7 (i-47) (by omega)
    rwa [show 47+(i-47) = i by omega] at this
  · have := points8 (i-55) (by omega)
    rwa [show 55+(i-55) = i by omega] at this

end AsIf.Sincos
