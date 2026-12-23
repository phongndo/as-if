import AsIf.MathCore.J0Near1
import AsIf.MathCore.J0Near2
import AsIf.MathCore.J0Near3
import AsIf.MathCore.J0Near4
import AsIf.MathCore.J0Points1
import AsIf.MathCore.J0Points2

/-! The checks of all zones of `j0f` below 8. -/

namespace AsIf.J0
open MathCore BesselJ

set_option maxRecDepth 100000

theorem good0 : Good 0 pieces0 := .of (a := 1) (b := 1) (by decide +kernel) shape0
    slice0_0
    points0_0
theorem good1 : Good 1 pieces1 := .of (a := 1) (b := 1) (by decide +kernel) shape1
    slice1_0
    points1_0
theorem good2 : Good 2 pieces2 := .of (a := 1) (b := 1) (by decide +kernel) shape2
    slice2_0
    points2_0
theorem good3 : Good 3 pieces3 := .of (a := 1) (b := 1) (by decide +kernel) shape3
    slice3_0
    points3_0
theorem good4 : Good 4 pieces4 := .of (a := 1) (b := 1) (by decide +kernel) shape4
    slice4_0
    points4_0
theorem good5 : Good 5 pieces5 := .of (a := 1) (b := 1) (by decide +kernel) shape5
    slice5_0
    points5_0
theorem good6 : Good 6 pieces6 := .of (a := 1) (b := 1) (by decide +kernel) shape6
    slice6_0
    points6_0
theorem good7 : Good 7 pieces7 := .of (a := 1) (b := 1) (by decide +kernel) shape7
    slice7_0
    points7_0
theorem good8 : Good 8 pieces8 := .of (a := 1) (b := 1) (by decide +kernel) shape8
    slice8_0
    points8_0
theorem good9 : Good 9 pieces9 := .of (a := 1) (b := 1) (by decide +kernel) shape9
    slice9_0
    points9_0
theorem good10 : Good 10 pieces10 := .of (a := 1) (b := 1) (by decide +kernel) shape10
    slice10_0
    points10_0
theorem good11 : Good 11 pieces11 := .of (a := 2) (b := 2) (by decide +kernel) shape11
    slice11_0
    points11_0
theorem good12 : Good 12 pieces12 := .of (a := 4) (b := 4) (by decide +kernel) shape12
    (sliceOk_add (a := 2) (b := 2) slice12_0 slice12_1)
    points12_0
theorem good13 : Good 13 pieces13 := .of (a := 7) (b := 7) (by decide +kernel) shape13
    (sliceOk_add (a := 5) (b := 2) (sliceOk_add (a := 4) (b := 1) (sliceOk_add (a := 2) (b := 2) slice13_0 slice13_1) slice13_2) slice13_3)
    points13_0
theorem good14 : Good 14 pieces14 := .of (a := 1) (b := 1) (by decide +kernel) shape14
    slice14_0
    points14_0
theorem good15 : Good 15 pieces15 := .of (a := 22) (b := 22) (by decide +kernel) shape15
    (sliceOk_add (a := 2) (b := 20) slice15_0 slice15_1)
    points15_0
theorem good16 : Good 16 pieces16 := .of (a := 31) (b := 31) (by decide +kernel) shape16
    (sliceOk_add (a := 30) (b := 1) (sliceOk_add (a := 28) (b := 2) (sliceOk_add (a := 26) (b := 2) (sliceOk_add (a := 24) (b := 2) (sliceOk_add (a := 22) (b := 2) (sliceOk_add (a := 20) (b := 2) slice16_0 slice16_1) slice16_2) slice16_3) slice16_4) slice16_5) slice16_6)
    (pointsOk_add (a := 27) (b := 4) points16_0 points16_1)
theorem good17 : Good 17 pieces17 := .of (a := 1) (b := 1) (by decide +kernel) shape17
    slice17_0
    points17_0
theorem good18 : Good 18 pieces18 := .of (a := 1) (b := 1) (by decide +kernel) shape18
    slice18_0
    points18_0
theorem good19 : Good 19 pieces19 := .of (a := 1) (b := 1) (by decide +kernel) shape19
    slice19_0
    points19_0
theorem good20 : Good 20 pieces20 := .of (a := 29) (b := 29) (by decide +kernel) shape20
    (sliceOk_add (a := 12) (b := 17) (sliceOk_add (a := 8) (b := 4) (sliceOk_add (a := 4) (b := 4) (sliceOk_add (a := 2) (b := 2) slice20_0 slice20_1) slice20_2) slice20_3) slice20_4)
    points20_0
theorem good21 : Good 21 pieces21 := .of (a := 30) (b := 30) (by decide +kernel) shape21
    (sliceOk_add (a := 28) (b := 2) (sliceOk_add (a := 26) (b := 2) (sliceOk_add (a := 24) (b := 2) (sliceOk_add (a := 22) (b := 2) (sliceOk_add (a := 20) (b := 2) slice21_0 slice21_1) slice21_2) slice21_3) slice21_4) slice21_5)
    (pointsOk_add (a := 29) (b := 1) points21_0 points21_1)
theorem good22 : Good 22 pieces22 := .of (a := 1) (b := 1) (by decide +kernel) shape22
    slice22_0
    points22_0
theorem good23 : Good 23 pieces23 := .of (a := 6) (b := 6) (by decide +kernel) shape23
    (sliceOk_add (a := 5) (b := 1) (sliceOk_add (a := 4) (b := 1) (sliceOk_add (a := 2) (b := 2) slice23_0 slice23_1) slice23_2) slice23_3)
    (pointsOk_add (a := 5) (b := 1) points23_0 points23_1)

/-- Every zone of the list holds. -/
theorem all_good : ∀ (i : Nat) (z : Zone), zones[i]? = some z → ∃ l, ZoneOk (jLocal 0) (seg z.seg) (run z.seg) (ASIF_HARD_J0 ++ tiesJ0) z l
  | 0, z, h => by obtain rfl : zone 0 = z := Option.some.inj ((rfl : zones[0]? = some (zone 0)).symm.trans h); exact ⟨_, good0⟩
  | 1, z, h => by obtain rfl : zone 1 = z := Option.some.inj ((rfl : zones[1]? = some (zone 1)).symm.trans h); exact ⟨_, good1⟩
  | 2, z, h => by obtain rfl : zone 2 = z := Option.some.inj ((rfl : zones[2]? = some (zone 2)).symm.trans h); exact ⟨_, good2⟩
  | 3, z, h => by obtain rfl : zone 3 = z := Option.some.inj ((rfl : zones[3]? = some (zone 3)).symm.trans h); exact ⟨_, good3⟩
  | 4, z, h => by obtain rfl : zone 4 = z := Option.some.inj ((rfl : zones[4]? = some (zone 4)).symm.trans h); exact ⟨_, good4⟩
  | 5, z, h => by obtain rfl : zone 5 = z := Option.some.inj ((rfl : zones[5]? = some (zone 5)).symm.trans h); exact ⟨_, good5⟩
  | 6, z, h => by obtain rfl : zone 6 = z := Option.some.inj ((rfl : zones[6]? = some (zone 6)).symm.trans h); exact ⟨_, good6⟩
  | 7, z, h => by obtain rfl : zone 7 = z := Option.some.inj ((rfl : zones[7]? = some (zone 7)).symm.trans h); exact ⟨_, good7⟩
  | 8, z, h => by obtain rfl : zone 8 = z := Option.some.inj ((rfl : zones[8]? = some (zone 8)).symm.trans h); exact ⟨_, good8⟩
  | 9, z, h => by obtain rfl : zone 9 = z := Option.some.inj ((rfl : zones[9]? = some (zone 9)).symm.trans h); exact ⟨_, good9⟩
  | 10, z, h => by obtain rfl : zone 10 = z := Option.some.inj ((rfl : zones[10]? = some (zone 10)).symm.trans h); exact ⟨_, good10⟩
  | 11, z, h => by obtain rfl : zone 11 = z := Option.some.inj ((rfl : zones[11]? = some (zone 11)).symm.trans h); exact ⟨_, good11⟩
  | 12, z, h => by obtain rfl : zone 12 = z := Option.some.inj ((rfl : zones[12]? = some (zone 12)).symm.trans h); exact ⟨_, good12⟩
  | 13, z, h => by obtain rfl : zone 13 = z := Option.some.inj ((rfl : zones[13]? = some (zone 13)).symm.trans h); exact ⟨_, good13⟩
  | 14, z, h => by obtain rfl : zone 14 = z := Option.some.inj ((rfl : zones[14]? = some (zone 14)).symm.trans h); exact ⟨_, good14⟩
  | 15, z, h => by obtain rfl : zone 15 = z := Option.some.inj ((rfl : zones[15]? = some (zone 15)).symm.trans h); exact ⟨_, good15⟩
  | 16, z, h => by obtain rfl : zone 16 = z := Option.some.inj ((rfl : zones[16]? = some (zone 16)).symm.trans h); exact ⟨_, good16⟩
  | 17, z, h => by obtain rfl : zone 17 = z := Option.some.inj ((rfl : zones[17]? = some (zone 17)).symm.trans h); exact ⟨_, good17⟩
  | 18, z, h => by obtain rfl : zone 18 = z := Option.some.inj ((rfl : zones[18]? = some (zone 18)).symm.trans h); exact ⟨_, good18⟩
  | 19, z, h => by obtain rfl : zone 19 = z := Option.some.inj ((rfl : zones[19]? = some (zone 19)).symm.trans h); exact ⟨_, good19⟩
  | 20, z, h => by obtain rfl : zone 20 = z := Option.some.inj ((rfl : zones[20]? = some (zone 20)).symm.trans h); exact ⟨_, good20⟩
  | 21, z, h => by obtain rfl : zone 21 = z := Option.some.inj ((rfl : zones[21]? = some (zone 21)).symm.trans h); exact ⟨_, good21⟩
  | 22, z, h => by obtain rfl : zone 22 = z := Option.some.inj ((rfl : zones[22]? = some (zone 22)).symm.trans h); exact ⟨_, good22⟩
  | 23, z, h => by obtain rfl : zone 23 = z := Option.some.inj ((rfl : zones[23]? = some (zone 23)).symm.trans h); exact ⟨_, good23⟩
  | _+24, z, h => by simp [zones] at h

end AsIf.J0
