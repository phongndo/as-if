import AsIf.MathCore.Log1pWalks1
import AsIf.MathCore.Log1pWalks2
import AsIf.MathCore.Log1pTable
import AsIf.MathCore.Log1pPoints1
import AsIf.MathCore.Log1pPoints2
import AsIf.MathCore.Log1pPoints3
import AsIf.MathCore.Log1pPoints4
import AsIf.MathCore.Log1pPoints5
import AsIf.MathCore.Log1pPoints6
import AsIf.MathCore.Log1pPoints7
import AsIf.MathCore.Log1pSweep1
import AsIf.MathCore.Log1pSweep2
import AsIf.MathCore.Log1pSweep3
import AsIf.MathCore.Log1pSweep4
import AsIf.MathCore.Log1pSweep5
import AsIf.MathCore.Log1pSweep6
import AsIf.MathCore.Log1pSweep7
import AsIf.MathCore.Log1pSweep8

/-! All kernel checks of `log1pf`, gathered by walk and by binade. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000

theorem clear_allP : ∀ k, 4 ≤ k → k ≤ 25 → clearWith (pieces k false) k false = true := by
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
  | _+26, _, h => exact absurd h (by omega)

theorem clear_allN : ∀ k, 4 ≤ k → k ≤ 25 → clearWith (pieces k true) k true = true := by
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
  | _+26, _, h => exact absurd h (by omega)

theorem upm4_hits : ∀ x ∈ upm4.hits, hitOk x = true := settled_all (n := 162) (upm4_0) (by decide +kernel)
theorem upm3_hits : ∀ x ∈ upm3.hits, hitOk x = true := settled_all (n := 177) (settled_join (settled_join upm3_0 upm3_1 (by rfl) (by rfl)) upm3_2 (by rfl) (by rfl)) (by decide +kernel)
theorem upm2_hits : ∀ x ∈ upm2.hits, hitOk x = true := settled_all (n := 207) (settled_join upm2_0 upm2_1 (by rfl) (by rfl)) (by decide +kernel)
theorem upm1_hits : ∀ x ∈ upm1.hits, hitOk x = true := settled_all (n := 148) (upm1_0) (by decide +kernel)
theorem up0_hits : ∀ x ∈ up0.hits, hitOk x = true := settled_all (n := 91) (settled_join up0_0 up0_1 (by rfl) (by rfl)) (by decide +kernel)
theorem up1_hits : ∀ x ∈ up1.hits, hitOk x = true := settled_all (n := 101) (up1_0) (by decide +kernel)
theorem up2_hits : ∀ x ∈ up2.hits, hitOk x = true := settled_all (n := 148) (settled_join up2_0 up2_1 (by rfl) (by rfl)) (by decide +kernel)
theorem up3_hits : ∀ x ∈ up3.hits, hitOk x = true := settled_all (n := 229) (settled_join up3_0 up3_1 (by rfl) (by rfl)) (by decide +kernel)
theorem up4_hits : ∀ x ∈ up4.hits, hitOk x = true := settled_all (n := 256) (settled_join (settled_join (settled_join up4_0 up4_1 (by rfl) (by rfl)) up4_2 (by rfl) (by rfl)) up4_3 (by rfl) (by rfl)) (by decide +kernel)
theorem up5_hits : ∀ x ∈ up5.hits, hitOk x = true := settled_all (n := 443) (settled_join (settled_join (settled_join (settled_join (settled_join (settled_join up5_0 up5_1 (by rfl) (by rfl)) up5_2 (by rfl) (by rfl)) up5_3 (by rfl) (by rfl)) up5_4 (by rfl) (by rfl)) up5_5 (by rfl) (by rfl)) up5_6 (by rfl) (by rfl)) (by decide +kernel)
theorem up6_hits : ∀ x ∈ up6.hits, hitOk x = true := settled_all (n := 318) (settled_join (settled_join (settled_join (settled_join up6_0 up6_1 (by rfl) (by rfl)) up6_2 (by rfl) (by rfl)) up6_3 (by rfl) (by rfl)) up6_4 (by rfl) (by rfl)) (by decide +kernel)
theorem downm3_hits : ∀ x ∈ downm3.hits, hitOk x = true := settled_all (n := 156) (settled_join (settled_join downm3_0 downm3_1 (by rfl) (by rfl)) downm3_2 (by rfl) (by rfl)) (by decide +kernel)
theorem downm2_hits : ∀ x ∈ downm2.hits, hitOk x = true := settled_all (n := 140) (settled_join downm2_0 downm2_1 (by rfl) (by rfl)) (by decide +kernel)
theorem downm1_hits : ∀ x ∈ downm1.hits, hitOk x = true := settled_all (n := 128) (downm1_0) (by decide +kernel)
theorem down0_hits : ∀ x ∈ down0.hits, hitOk x = true := settled_all (n := 56) (down0_0) (by decide +kernel)
theorem down1_hits : ∀ x ∈ down1.hits, hitOk x = true := settled_all (n := 80) (down1_0) (by decide +kernel)
theorem down2_hits : ∀ x ∈ down2.hits, hitOk x = true := settled_all (n := 103) (down2_0) (by decide +kernel)
theorem down3_hits : ∀ x ∈ down3.hits, hitOk x = true := settled_all (n := 158) (down3_0) (by decide +kernel)
theorem down4_hits : ∀ x ∈ down4.hits, hitOk x = true := settled_all (n := 7) (down4_0) (by decide +kernel)

theorem ups_hits : ∀ u ∈ ups, ∀ x ∈ u.hits, hitOk x = true := by
  simp only [ups, List.forall_mem_cons]
  exact ⟨upm4_hits, upm3_hits, upm2_hits, upm1_hits, up0_hits, up1_hits, up2_hits, up3_hits, up4_hits, up5_hits, up6_hits,
    fun _ h => nomatch h⟩

theorem downs_hits : ∀ u ∈ downs, ∀ x ∈ u.hits, hitOk x = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨downm3_hits, downm2_hits, downm1_hits, down0_hits, down1_hits, down2_hits, down3_hits, down4_hits,
    fun _ h => nomatch h⟩

end AsIf.Log1p
