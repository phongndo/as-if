import AsIf.MathCore.TanpiRange
import AsIf.MathCore.TanpiSweep1
import AsIf.MathCore.TanpiSweep2
import AsIf.MathCore.TanpiSweep3
import AsIf.MathCore.TanpiSweep4
import AsIf.MathCore.TanpiSweep5
import AsIf.MathCore.TanpiPoints1
import AsIf.MathCore.TanpiPoints2
import AsIf.MathCore.TanpiPoints3
import AsIf.MathCore.TanpiPoints4
import AsIf.MathCore.TanpiPoints5
import AsIf.MathCore.TanpiPoints6
import AsIf.MathCore.TanpiPoints7
import AsIf.MathCore.TanpiPoints8
import AsIf.MathCore.TanpiPoints9
import AsIf.MathCore.TanpiPoints10
import AsIf.MathCore.TanpiPoints11
import AsIf.MathCore.TanpiPoints12

/-! All tiles together. -/

namespace AsIf.Tanpi

theorem far_tile {i : Nat} (h : i < 127) : (tile i).far = true := by
  by_cases h1 : i < 29
  · have := sweep1 (i-0) (by omega)
    rwa [show 0+(i-0) = i by omega] at this
  by_cases h2 : i < 71
  · have := sweep2 (i-29) (by omega)
    rwa [show 29+(i-29) = i by omega] at this
  by_cases h3 : i < 86
  · have := sweep3 (i-71) (by omega)
    rwa [show 71+(i-71) = i by omega] at this
  by_cases h4 : i < 104
  · have := sweep4 (i-86) (by omega)
    rwa [show 86+(i-86) = i by omega] at this
  have := sweep5 (i-104) (by omega)
  rwa [show 104+(i-104) = i by omega] at this

theorem points_tile {i : Nat} (h : i < 127) : pointsOk (tile i) = true := by
  by_cases h1 : i < 11
  · have := points1 (i-0) (by omega)
    rwa [show 0+(i-0) = i by omega] at this
  by_cases h2 : i < 17
  · have := points2 (i-11) (by omega)
    rwa [show 11+(i-11) = i by omega] at this
  by_cases h3 : i < 22
  · have := points3 (i-17) (by omega)
    rwa [show 17+(i-17) = i by omega] at this
  by_cases h4 : i < 29
  · have := points4 (i-22) (by omega)
    rwa [show 22+(i-22) = i by omega] at this
  by_cases h5 : i < 35
  · have := points5 (i-29) (by omega)
    rwa [show 29+(i-29) = i by omega] at this
  by_cases h6 : i < 42
  · have := points6 (i-35) (by omega)
    rwa [show 35+(i-35) = i by omega] at this
  by_cases h7 : i < 48
  · have := points7 (i-42) (by omega)
    rwa [show 42+(i-42) = i by omega] at this
  by_cases h8 : i < 54
  · have := points8 (i-48) (by omega)
    rwa [show 48+(i-48) = i by omega] at this
  by_cases h9 : i < 60
  · have := points9 (i-54) (by omega)
    rwa [show 54+(i-54) = i by omega] at this
  by_cases h10 : i < 67
  · have := points10 (i-60) (by omega)
    rwa [show 60+(i-60) = i by omega] at this
  by_cases h11 : i < 73
  · have := points11 (i-67) (by omega)
    rwa [show 67+(i-67) = i by omega] at this
  have := points12 (i-73) (by omega)
  rwa [show 73+(i-73) = i by omega] at this

end AsIf.Tanpi
