import AsIf.MathCore.J0Near

namespace AsIf.J0
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem points0_0 : points 0 (pieces0.take 1) = true := by decide +kernel
theorem points1_0 : points 1 (pieces1.take 1) = true := by decide +kernel
theorem points2_0 : points 2 (pieces2.take 1) = true := by decide +kernel
theorem points3_0 : points 3 (pieces3.take 1) = true := by decide +kernel
theorem points4_0 : points 4 (pieces4.take 1) = true := by decide +kernel
theorem points5_0 : points 5 (pieces5.take 1) = true := by decide +kernel
theorem points6_0 : points 6 (pieces6.take 1) = true := by decide +kernel
theorem points7_0 : points 7 (pieces7.take 1) = true := by decide +kernel
theorem points8_0 : points 8 (pieces8.take 1) = true := by decide +kernel
theorem points9_0 : points 9 (pieces9.take 1) = true := by decide +kernel
theorem points10_0 : points 10 (pieces10.take 1) = true := by decide +kernel
theorem points11_0 : points 11 (pieces11.take 2) = true := by decide +kernel
theorem points12_0 : points 12 (pieces12.take 4) = true := by decide +kernel
theorem points13_0 : points 13 (pieces13.take 7) = true := by decide +kernel
theorem points14_0 : points 14 (pieces14.take 1) = true := by decide +kernel
theorem points15_0 : points 15 (pieces15.take 22) = true := by decide +kernel
theorem points16_0 : points 16 (pieces16.take 27) = true := by decide +kernel
theorem points16_1 : points 16 ((pieces16.drop 27).take 4) = true := by decide +kernel
theorem points17_0 : points 17 (pieces17.take 1) = true := by decide +kernel
theorem points18_0 : points 18 (pieces18.take 1) = true := by decide +kernel
theorem points19_0 : points 19 (pieces19.take 1) = true := by decide +kernel
theorem points20_0 : points 20 (pieces20.take 29) = true := by decide +kernel
theorem points21_0 : points 21 (pieces21.take 29) = true := by decide +kernel
theorem points21_1 : points 21 ((pieces21.drop 29).take 1) = true := by decide +kernel
theorem points22_0 : points 22 (pieces22.take 1) = true := by decide +kernel

end AsIf.J0
