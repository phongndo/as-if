import AsIf.MathCore.AsinhSweep1
import AsIf.MathCore.AsinhSweep2
import AsIf.MathCore.AsinhSweep3
import AsIf.MathCore.AsinhSweep4
import AsIf.MathCore.AsinhSweep5
import AsIf.MathCore.AsinhPoints1
import AsIf.MathCore.AsinhPoints2
import AsIf.MathCore.AsinhPoints3
import AsIf.MathCore.AsinhPoints4
import AsIf.MathCore.AsinhPoints5
import AsIf.MathCore.AsinhFarSweep1
import AsIf.MathCore.AsinhFarSweep2
import AsIf.MathCore.AsinhFarSweep3
import AsIf.MathCore.AsinhFarSweep4

/-! All parts together. -/

namespace AsIf.Asinh

theorem near_clear : nearParts.all (·.swept) = true := by
  unfold nearParts
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨near0_clear, near1_clear, near2_clear, near3_clear, near4_clear, near5_clear, near6_clear,
    near7_clear, near8_clear, near9_clear, near10_clear, near11_clear, near12_clear, near13_clear, near14_clear,
    near15_clear, near16_clear, near17_clear, near18_clear, near19_clear, near20_clear, near21_clear,
    near22_clear, near23_clear, near24_clear, near25_clear, near26_clear, near27_clear, near28_clear,
    near29_clear, near30_clear, near31_clear, near32_clear, near33_clear, near34_clear, near35_clear,
    near36_clear, near37_clear, near38_clear, near39_clear, near40_clear, near41_clear, near42_clear,
    near43_clear, near44_clear, near45_clear, near46_clear, near47_clear, near48_clear, near49_clear,
    near50_clear, near51_clear, near52_clear, near53_clear, near54_clear, near55_clear⟩

theorem far_clear : farParts.all (·.swept) = true := by
  unfold farParts
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨far0_clear, far1_clear, far2_clear, far3_clear, far4_clear, far5_clear, far6_clear, far7_clear,
    far8_clear⟩

theorem near_right : nearParts.all (·.right good) = true := by
  unfold nearParts
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨near0_right, near1_right, near2_right, near3_right, near4_right, near5_right, near6_right,
    near7_right, near8_right, near9_right, near10_right, near11_right, near12_right, near13_right, near14_right,
    near15_right, near16_right, near17_right, near18_right, near19_right, near20_right, near21_right,
    near22_right, near23_right, near24_right, near25_right, near26_right, near27_right, near28_right,
    near29_right, near30_right, near31_right, near32_right, near33_right, near34_right, near35_right,
    near36_right, near37_right, near38_right, near39_right, near40_right, near41_right, near42_right,
    near43_right, near44_right, near45_right, near46_right, near47_right, near48_right, near49_right,
    near50_right, near51_right, near52_right, near53_right, near54_right, near55_right⟩

theorem far_right : farParts.all (·.right good) = true := by
  unfold farParts
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨far0_right, far1_right, far2_right, far3_right, far4_right, far5_right, far6_right, far7_right,
    far8_right⟩

/-- **What the walk proves about each part.** -/
theorem parts_ok : ∀ p ∈ parts, p.ok = true ∧ p.swept = true ∧ p.right good = true := by
  intro p mem
  rcases List.mem_append.mp mem with h | h
  · exact ⟨List.all_eq_true.mp near_ok p h, List.all_eq_true.mp near_clear p h, List.all_eq_true.mp near_right
    p h⟩
  · exact ⟨List.all_eq_true.mp far_ok p h, List.all_eq_true.mp far_clear p h, List.all_eq_true.mp far_right p h⟩

end AsIf.Asinh
