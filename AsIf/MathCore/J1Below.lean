import AsIf.MathCore.J1Near1
import AsIf.MathCore.J1Near2
import AsIf.MathCore.J1Near3
import AsIf.MathCore.J1Near4
import AsIf.MathCore.J1Points1
import AsIf.MathCore.J1Points2

/-! The checks of all zones of `j1f` below 8. -/

namespace AsIf.J1
open BesselJ

set_option maxRecDepth 100000

theorem good0 : Good 0 pieces0 := .of (a := 3) (b := 3) (by decide +kernel) shape0
    slice0_0
    points0_0
theorem good1 : Good 1 pieces1 := .of (a := 3) (b := 3) (by decide +kernel) shape1
    slice1_0
    points1_0
theorem good2 : Good 2 pieces2 := .of (a := 3) (b := 3) (by decide +kernel) shape2
    slice2_0
    points2_0
theorem good3 : Good 3 pieces3 := .of (a := 3) (b := 3) (by decide +kernel) shape3
    slice3_0
    points3_0
theorem good4 : Good 4 pieces4 := .of (a := 3) (b := 3) (by decide +kernel) shape4
    slice4_0
    points4_0
theorem good5 : Good 5 pieces5 := .of (a := 3) (b := 3) (by decide +kernel) shape5
    slice5_0
    points5_0
theorem good6 : Good 6 pieces6 := .of (a := 3) (b := 3) (by decide +kernel) shape6
    slice6_0
    points6_0
theorem good7 : Good 7 pieces7 := .of (a := 3) (b := 3) (by decide +kernel) shape7
    slice7_0
    points7_0
theorem good8 : Good 8 pieces8 := .of (a := 3) (b := 3) (by decide +kernel) shape8
    slice8_0
    points8_0
theorem good9 : Good 9 pieces9 := .of (a := 3) (b := 3) (by decide +kernel) shape9
    slice9_0
    points9_0
theorem good10 : Good 10 pieces10 := .of (a := 3) (b := 3) (by decide +kernel) shape10
    slice10_0
    points10_0
theorem good11 : Good 11 pieces11 := .of (a := 3) (b := 3) (by decide +kernel) shape11
    slice11_0
    points11_0
theorem good12 : Good 12 pieces12 := .of (a := 5) (b := 5) (by decide +kernel) shape12
    (sliceOk_add (a := 3) (b := 2) slice12_0 slice12_1)
    points12_0
theorem good13 : Good 13 pieces13 := .of (a := 6) (b := 6) (by decide +kernel) shape13
    (sliceOk_add (a := 5) (b := 1) (sliceOk_add (a := 4) (b := 1) (sliceOk_add (a := 3) (b := 1) (sliceOk_add (a := 2) (b := 1) slice13_0 slice13_1) slice13_2) slice13_3) slice13_4)
    points13_0
theorem good14 : Good 14 pieces14 := .of (a := 1) (b := 1) (by decide +kernel) shape14
    slice14_0
    points14_0
theorem good15 : Good 15 pieces15 := .of (a := 1) (b := 1) (by decide +kernel) shape15
    slice15_0
    points15_0
theorem good16 : Good 16 pieces16 := .of (a := 1) (b := 1) (by decide +kernel) shape16
    slice16_0
    points16_0
theorem good17 : Good 17 pieces17 := .of (a := 33) (b := 33) (by decide +kernel) shape17
    (sliceOk_add (a := 15) (b := 18) (sliceOk_add (a := 12) (b := 3) (sliceOk_add (a := 9) (b := 3) (sliceOk_add (a := 7) (b := 2) (sliceOk_add (a := 6) (b := 1) (sliceOk_add (a := 5) (b := 1) (sliceOk_add (a := 4) (b := 1) (sliceOk_add (a := 2) (b := 2) slice17_0 slice17_1) slice17_2) slice17_3) slice17_4) slice17_5) slice17_6) slice17_7) slice17_8)
    (pointsOk_add (a := 10) (b := 23) points17_0 points17_1)
theorem good18 : Good 18 pieces18 := .of (a := 21) (b := 21) (by decide +kernel) shape18
    slice18_0
    points18_0
theorem good19 : Good 19 pieces19 := .of (a := 9) (b := 9) (by decide +kernel) shape19
    (sliceOk_add (a := 8) (b := 1) (sliceOk_add (a := 7) (b := 1) (sliceOk_add (a := 6) (b := 1) (sliceOk_add (a := 4) (b := 2) (sliceOk_add (a := 2) (b := 2) slice19_0 slice19_1) slice19_2) slice19_3) slice19_4) slice19_5)
    points19_0
theorem good20 : Good 20 pieces20 := .of (a := 1) (b := 1) (by decide +kernel) shape20
    slice20_0
    points20_0
theorem good21 : Good 21 pieces21 := .of (a := 1) (b := 1) (by decide +kernel) shape21
    slice21_0
    points21_0
theorem good22 : Good 22 pieces22 := .of (a := 30) (b := 30) (by decide +kernel) shape22
    (sliceOk_add (a := 10) (b := 20) (sliceOk_add (a := 7) (b := 3) (sliceOk_add (a := 5) (b := 2) (sliceOk_add (a := 3) (b := 2) (sliceOk_add (a := 2) (b := 1) (sliceOk_add (a := 1) (b := 1) slice22_0 slice22_1) slice22_2) slice22_3) slice22_4) slice22_5) slice22_6)
    points22_0
theorem good23 : Good 23 pieces23 := .of (a := 26) (b := 26) (by decide +kernel) shape23
    (sliceOk_add (a := 24) (b := 2) (sliceOk_add (a := 22) (b := 2) (sliceOk_add (a := 20) (b := 2) slice23_0 slice23_1) slice23_2) slice23_3)
    points23_0

/-- Every zone of the list holds. -/
theorem all_good : ∀ (i : Nat) (z : Zone), zones[i]? = some z → ∃ l, ZoneOk (jLocal 1) (seg z.seg) (run z.seg) hardsLow z l
  | 0, _, rfl => ⟨_, good0⟩
  | 1, _, rfl => ⟨_, good1⟩
  | 2, _, rfl => ⟨_, good2⟩
  | 3, _, rfl => ⟨_, good3⟩
  | 4, _, rfl => ⟨_, good4⟩
  | 5, _, rfl => ⟨_, good5⟩
  | 6, _, rfl => ⟨_, good6⟩
  | 7, _, rfl => ⟨_, good7⟩
  | 8, _, rfl => ⟨_, good8⟩
  | 9, _, rfl => ⟨_, good9⟩
  | 10, _, rfl => ⟨_, good10⟩
  | 11, _, rfl => ⟨_, good11⟩
  | 12, _, rfl => ⟨_, good12⟩
  | 13, _, rfl => ⟨_, good13⟩
  | 14, _, rfl => ⟨_, good14⟩
  | 15, _, rfl => ⟨_, good15⟩
  | 16, _, rfl => ⟨_, good16⟩
  | 17, _, rfl => ⟨_, good17⟩
  | 18, _, rfl => ⟨_, good18⟩
  | 19, _, rfl => ⟨_, good19⟩
  | 20, _, rfl => ⟨_, good20⟩
  | 21, _, rfl => ⟨_, good21⟩
  | 22, _, rfl => ⟨_, good22⟩
  | 23, _, rfl => ⟨_, good23⟩

end AsIf.J1
