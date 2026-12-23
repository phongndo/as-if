import AsIf.MathCore.Log10p1Walks1
import AsIf.MathCore.Log10p1Walks2
import AsIf.MathCore.Log10p1Table
import AsIf.MathCore.Log10p1Points1
import AsIf.MathCore.Log10p1Points2
import AsIf.MathCore.Log10p1Points3
import AsIf.MathCore.Log10p1Points4
import AsIf.MathCore.Log10p1Sweep1
import AsIf.MathCore.Log10p1Sweep2
import AsIf.MathCore.Log10p1Sweep3
import AsIf.MathCore.Log10p1Sweep4
import AsIf.MathCore.Log10p1Sweep5
import AsIf.MathCore.Log10p1Sweep6
import AsIf.MathCore.Log10p1Sweep7
import AsIf.MathCore.Log10p1Sweep8
import AsIf.MathCore.Log10p1Sweep9
import AsIf.MathCore.Log10p1Sweep10
import AsIf.MathCore.Log10p1Sweep11
import AsIf.MathCore.Log10p1Sweep12
import AsIf.MathCore.Log10p1Sweep13
import AsIf.MathCore.Log10p1Sweep14
import AsIf.MathCore.Log10p1Sweep15
import AsIf.MathCore.Log10p1Sweep16
import AsIf.MathCore.Log10p1Sweep17
import AsIf.MathCore.Log10p1Sweep18
import AsIf.MathCore.Log10p1Skips1
import AsIf.MathCore.Log10p1Skips2
import AsIf.MathCore.Log10p1Skips3
import AsIf.MathCore.Log10p1Skips4

/-! All kernel checks of `log10p1f`, gathered by walk and by binade. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000

theorem clear_allP : ∀ k, 4 ≤ k → k ≤ 51 → clearWith (pieces k false) k false = true := by
  intro k k1 k2
  match k, k1, k2 with
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ => exact absurd h (by decide)
  | 4, _, _ => exact clear4P
  | 5, _, _ => exact clear5P
  | 6, _, _ => exact clear6P
  | 7, _, _ => exact clear7P
  | 8, _, _ => exact clear8P
  | 9, _, _ => exact clear9P
  | 10, _, _ => exact clear10P
  | 11, _, _ => exact clear11P
  | 12, _, _ => exact clear12P
  | 13, _, _ => exact clear13P
  | 14, _, _ => exact clear14P
  | 15, _, _ => exact clear15P
  | 16, _, _ => exact clear16P
  | 17, _, _ => exact clear17P
  | 18, _, _ => exact clear18P
  | 19, _, _ => exact clear19P
  | 20, _, _ => exact clear20P
  | 21, _, _ => exact clear21P
  | 22, _, _ => exact clear22P
  | 23, _, _ => exact clear23P
  | 24, _, _ => exact clear24P
  | 25, _, _ => exact clear25P
  | 26, _, _ => exact clear26P
  | 27, _, _ => exact clear27P
  | 28, _, _ => exact clear28P
  | 29, _, _ => exact clear29P
  | 30, _, _ => exact clear30P
  | 31, _, _ => exact clear31P
  | 32, _, _ => exact clear32P
  | 33, _, _ => exact clear33P
  | 34, _, _ => exact clear34P
  | 35, _, _ => exact clear35P
  | 36, _, _ => exact clear36P
  | 37, _, _ => exact clear37P
  | 38, _, _ => exact clear38P
  | 39, _, _ => exact clear39P
  | 40, _, _ => exact clear40P
  | 41, _, _ => exact clear41P
  | 42, _, _ => exact clear42P
  | 43, _, _ => exact clear43P
  | 44, _, _ => exact clear44P
  | 45, _, _ => exact clear45P
  | 46, _, _ => exact clear46P
  | 47, _, _ => exact clear47P
  | 48, _, _ => exact clear48P
  | 49, _, _ => exact clear49P
  | 50, _, _ => exact clear50P
  | 51, _, _ => exact clear51P
  | _+52, _, h => exact absurd h (by omega)

theorem clear_allN : ∀ k, 4 ≤ k → k ≤ 51 → clearWith (pieces k true) k true = true := by
  intro k k1 k2
  match k, k1, k2 with
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ => exact absurd h (by decide)
  | 4, _, _ => exact clear4N
  | 5, _, _ => exact clear5N
  | 6, _, _ => exact clear6N
  | 7, _, _ => exact clear7N
  | 8, _, _ => exact clear8N
  | 9, _, _ => exact clear9N
  | 10, _, _ => exact clear10N
  | 11, _, _ => exact clear11N
  | 12, _, _ => exact clear12N
  | 13, _, _ => exact clear13N
  | 14, _, _ => exact clear14N
  | 15, _, _ => exact clear15N
  | 16, _, _ => exact clear16N
  | 17, _, _ => exact clear17N
  | 18, _, _ => exact clear18N
  | 19, _, _ => exact clear19N
  | 20, _, _ => exact clear20N
  | 21, _, _ => exact clear21N
  | 22, _, _ => exact clear22N
  | 23, _, _ => exact clear23N
  | 24, _, _ => exact clear24N
  | 25, _, _ => exact clear25N
  | 26, _, _ => exact clear26N
  | 27, _, _ => exact clear27N
  | 28, _, _ => exact clear28N
  | 29, _, _ => exact clear29N
  | 30, _, _ => exact clear30N
  | 31, _, _ => exact clear31N
  | 32, _, _ => exact clear32N
  | 33, _, _ => exact clear33N
  | 34, _, _ => exact clear34N
  | 35, _, _ => exact clear35N
  | 36, _, _ => exact clear36N
  | 37, _, _ => exact clear37N
  | 38, _, _ => exact clear38N
  | 39, _, _ => exact clear39N
  | 40, _, _ => exact clear40N
  | 41, _, _ => exact clear41N
  | 42, _, _ => exact clear42N
  | 43, _, _ => exact clear43N
  | 44, _, _ => exact clear44N
  | 45, _, _ => exact clear45N
  | 46, _, _ => exact clear46N
  | 47, _, _ => exact clear47N
  | 48, _, _ => exact clear48N
  | 49, _, _ => exact clear49N
  | 50, _, _ => exact clear50N
  | 51, _, _ => exact clear51N
  | _+52, _, h => exact absurd h (by omega)

theorem skips_allP : ∀ k, 4 ≤ k → k ≤ 51 → skipsWith (pieces k false) false = true := by
  intro k k1 k2
  match k, k1, k2 with
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ => exact absurd h (by decide)
  | 4, _, _ => exact skips4P
  | 5, _, _ => exact skips5P
  | 6, _, _ => exact skips6P
  | 7, _, _ => exact skips7P
  | 8, _, _ => exact skips8P
  | 9, _, _ => exact skips9P
  | 10, _, _ => exact skips10P
  | 11, _, _ => exact skips11P
  | 12, _, _ => exact skips12P
  | 13, _, _ => exact skips13P
  | 14, _, _ => exact skips14P
  | 15, _, _ => exact skips15P
  | 16, _, _ => exact skips16P
  | 17, _, _ => exact skips17P
  | 18, _, _ => exact skips18P
  | 19, _, _ => exact skips19P
  | 20, _, _ => exact skips20P
  | 21, _, _ => exact skips21P
  | 22, _, _ => exact skips22P
  | 23, _, _ => exact skips23P
  | 24, _, _ => exact skips24P
  | 25, _, _ => exact skips25P
  | 26, _, _ => exact skips26P
  | 27, _, _ => exact skips27P
  | 28, _, _ => exact skips28P
  | 29, _, _ => exact skips29P
  | 30, _, _ => exact skips30P
  | 31, _, _ => exact skips31P
  | 32, _, _ => exact skips32P
  | 33, _, _ => exact skips33P
  | 34, _, _ => exact skips34P
  | 35, _, _ => exact skips35P
  | 36, _, _ => exact skips36P
  | 37, _, _ => exact skips37P
  | 38, _, _ => exact skips38P
  | 39, _, _ => exact skips39P
  | 40, _, _ => exact skips40P
  | 41, _, _ => exact skips41P
  | 42, _, _ => exact skips42P
  | 43, _, _ => exact skips43P
  | 44, _, _ => exact skips44P
  | 45, _, _ => exact skips45P
  | 46, _, _ => exact skips46P
  | 47, _, _ => exact skips47P
  | 48, _, _ => exact skips48P
  | 49, _, _ => exact skips49P
  | 50, _, _ => exact skips50P
  | 51, _, _ => exact skips51P
  | _+52, _, h => exact absurd h (by omega)

theorem skips_allN : ∀ k, 4 ≤ k → k ≤ 51 → skipsWith (pieces k true) true = true := by
  intro k k1 k2
  match k, k1, k2 with
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ => exact absurd h (by decide)
  | 4, _, _ => exact skips4N
  | 5, _, _ => exact skips5N
  | 6, _, _ => exact skips6N
  | 7, _, _ => exact skips7N
  | 8, _, _ => exact skips8N
  | 9, _, _ => exact skips9N
  | 10, _, _ => exact skips10N
  | 11, _, _ => exact skips11N
  | 12, _, _ => exact skips12N
  | 13, _, _ => exact skips13N
  | 14, _, _ => exact skips14N
  | 15, _, _ => exact skips15N
  | 16, _, _ => exact skips16N
  | 17, _, _ => exact skips17N
  | 18, _, _ => exact skips18N
  | 19, _, _ => exact skips19N
  | 20, _, _ => exact skips20N
  | 21, _, _ => exact skips21N
  | 22, _, _ => exact skips22N
  | 23, _, _ => exact skips23N
  | 24, _, _ => exact skips24N
  | 25, _, _ => exact skips25N
  | 26, _, _ => exact skips26N
  | 27, _, _ => exact skips27N
  | 28, _, _ => exact skips28N
  | 29, _, _ => exact skips29N
  | 30, _, _ => exact skips30N
  | 31, _, _ => exact skips31N
  | 32, _, _ => exact skips32N
  | 33, _, _ => exact skips33N
  | 34, _, _ => exact skips34N
  | 35, _, _ => exact skips35N
  | 36, _, _ => exact skips36N
  | 37, _, _ => exact skips37N
  | 38, _, _ => exact skips38N
  | 39, _, _ => exact skips39N
  | 40, _, _ => exact skips40N
  | 41, _, _ => exact skips41N
  | 42, _, _ => exact skips42N
  | 43, _, _ => exact skips43N
  | 44, _, _ => exact skips44N
  | 45, _, _ => exact skips45N
  | 46, _, _ => exact skips46N
  | 47, _, _ => exact skips47N
  | 48, _, _ => exact skips48N
  | 49, _, _ => exact skips49N
  | 50, _, _ => exact skips50N
  | 51, _, _ => exact skips51N
  | _+52, _, h => exact absurd h (by omega)

theorem upm5_hits : ∀ x ∈ upm5.hits, hitOk x = true := settled_all (n := 208) (settled_join upm5_0 upm5_1 (by rfl) (by rfl)) (by decide +kernel)
theorem upm4_hits : ∀ x ∈ upm4.hits, hitOk x = true := settled_all (n := 272) (settled_join (settled_join (settled_join upm4_0 upm4_1 (by rfl) (by rfl)) upm4_2 (by rfl) (by rfl)) upm4_3 (by rfl) (by rfl)) (by decide +kernel)
theorem upm3_hits : ∀ x ∈ upm3.hits, hitOk x = true := settled_all (n := 337) (settled_join upm3_0 upm3_1 (by rfl) (by rfl)) (by decide +kernel)
theorem upm2_hits : ∀ x ∈ upm2.hits, hitOk x = true := settled_all (n := 137) (settled_join upm2_0 upm2_1 (by rfl) (by rfl)) (by decide +kernel)
theorem upm1_hits : ∀ x ∈ upm1.hits, hitOk x = true := settled_all (n := 99) (settled_join upm1_0 upm1_1 (by rfl) (by rfl)) (by decide +kernel)
theorem up0_hits : ∀ x ∈ up0.hits, hitOk x = true := settled_all (n := 129) (settled_join up0_0 up0_1 (by rfl) (by rfl)) (by decide +kernel)
theorem up1_hits : ∀ x ∈ up1.hits, hitOk x = true := settled_all (n := 171) (settled_join up1_0 up1_1 (by rfl) (by rfl)) (by decide +kernel)
theorem up2_hits : ∀ x ∈ up2.hits, hitOk x = true := settled_all (n := 253) (settled_join (settled_join up2_0 up2_1 (by rfl) (by rfl)) up2_2 (by rfl) (by rfl)) (by decide +kernel)
theorem up3_hits : ∀ x ∈ up3.hits, hitOk x = true := settled_all (n := 245) (settled_join (settled_join (settled_join up3_0 up3_1 (by rfl) (by rfl)) up3_2 (by rfl) (by rfl)) up3_3 (by rfl) (by rfl)) (by decide +kernel)
theorem up4_hits : ∀ x ∈ up4.hits, hitOk x = true := settled_all (n := 464) (settled_join (settled_join (settled_join (settled_join (settled_join (settled_join (settled_join up4_0 up4_1 (by rfl) (by rfl)) up4_2 (by rfl) (by rfl)) up4_3 (by rfl) (by rfl)) up4_4 (by rfl) (by rfl)) up4_5 (by rfl) (by rfl)) up4_6 (by rfl) (by rfl)) up4_7 (by rfl) (by rfl)) (by decide +kernel)
theorem up5_hits : ∀ x ∈ up5.hits, hitOk x = true := settled_all (n := 141) (settled_join up5_0 up5_1 (by rfl) (by rfl)) (by decide +kernel)
theorem downm5_hits : ∀ x ∈ downm5.hits, hitOk x = true := settled_all (n := 139) (downm5_0) (by decide +kernel)
theorem downm4_hits : ∀ x ∈ downm4.hits, hitOk x = true := settled_all (n := 143) (settled_join (settled_join downm4_0 downm4_1 (by rfl) (by rfl)) downm4_2 (by rfl) (by rfl)) (by decide +kernel)
theorem downm3_hits : ∀ x ∈ downm3.hits, hitOk x = true := settled_all (n := 142) (settled_join downm3_0 downm3_1 (by rfl) (by rfl)) (by decide +kernel)
theorem downm2_hits : ∀ x ∈ downm2.hits, hitOk x = true := settled_all (n := 90) (downm2_0) (by decide +kernel)
theorem downm1_hits : ∀ x ∈ downm1.hits, hitOk x = true := settled_all (n := 64) (downm1_0) (by decide +kernel)
theorem down0_hits : ∀ x ∈ down0.hits, hitOk x = true := settled_all (n := 85) (down0_0) (by decide +kernel)
theorem down1_hits : ∀ x ∈ down1.hits, hitOk x = true := settled_all (n := 113) (down1_0) (by decide +kernel)
theorem down2_hits : ∀ x ∈ down2.hits, hitOk x = true := settled_all (n := 137) (down2_0) (by decide +kernel)

theorem ups_hits : ∀ u ∈ ups, ∀ x ∈ u.hits, hitOk x = true := by
  simp only [ups, List.forall_mem_cons]
  exact ⟨upm5_hits, upm4_hits, upm3_hits, upm2_hits, upm1_hits, up0_hits, up1_hits, up2_hits, up3_hits, up4_hits, up5_hits,
    fun _ h => nomatch h⟩

theorem downs_hits : ∀ u ∈ downs, ∀ x ∈ u.hits, hitOk x = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨downm5_hits, downm4_hits, downm3_hits, downm2_hits, downm1_hits, down0_hits, down1_hits, down2_hits,
    fun _ h => nomatch h⟩

end AsIf.Log10p1
