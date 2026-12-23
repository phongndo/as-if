import AsIf.MathCore.Log2p1Sweep1
import AsIf.MathCore.Log2p1Sweep2
import AsIf.MathCore.Log2p1Sweep3
import AsIf.MathCore.Log2p1Sweep4
import AsIf.MathCore.Log2p1Sweep5
import AsIf.MathCore.Log2p1Sweep6
import AsIf.MathCore.Log2p1Sweep7
import AsIf.MathCore.Log2p1Sweep8
import AsIf.MathCore.Log2p1Sweep9
import AsIf.MathCore.Log2p1Sweep10
import AsIf.MathCore.Log2p1Sweep11
import AsIf.MathCore.Log2p1Sweep12
import AsIf.MathCore.Log2p1Skips1
import AsIf.MathCore.Log2p1Skips2
import AsIf.MathCore.Log2p1Skips3
import AsIf.MathCore.Log2p1Skips4
import AsIf.MathCore.Log2p1Walks
import AsIf.MathCore.Log2p1Hits1
import AsIf.MathCore.Log2p1Hits2
import AsIf.MathCore.Log2p1Hits3
import AsIf.MathCore.Log2p1Hits4

/-! The kernel checks of `log2p1f`, gathered by binade and by walk. Written by `.local/verify/log/p1all.py`. -/

namespace AsIf.Log2p1

theorem clear_allP : ∀ k, 4 ≤ k → k ≤ 51 → smallClear k false = true := by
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

theorem clear_allN : ∀ k, 4 ≤ k → k ≤ 51 → smallClear k true = true := by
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

theorem skips_all : ∀ k, 4 ≤ k → k ≤ 51 → (skipRuns k false && skipRuns k true) = true := by
  intro k k1 k2
  match k, k1, k2 with
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ => exact absurd h (by decide)
  | 4, _, _ => exact skips4
  | 5, _, _ => exact skips5
  | 6, _, _ => exact skips6
  | 7, _, _ => exact skips7
  | 8, _, _ => exact skips8
  | 9, _, _ => exact skips9
  | 10, _, _ => exact skips10
  | 11, _, _ => exact skips11
  | 12, _, _ => exact skips12
  | 13, _, _ => exact skips13
  | 14, _, _ => exact skips14
  | 15, _, _ => exact skips15
  | 16, _, _ => exact skips16
  | 17, _, _ => exact skips17
  | 18, _, _ => exact skips18
  | 19, _, _ => exact skips19
  | 20, _, _ => exact skips20
  | 21, _, _ => exact skips21
  | 22, _, _ => exact skips22
  | 23, _, _ => exact skips23
  | 24, _, _ => exact skips24
  | 25, _, _ => exact skips25
  | 26, _, _ => exact skips26
  | 27, _, _ => exact skips27
  | 28, _, _ => exact skips28
  | 29, _, _ => exact skips29
  | 30, _, _ => exact skips30
  | 31, _, _ => exact skips31
  | 32, _, _ => exact skips32
  | 33, _, _ => exact skips33
  | 34, _, _ => exact skips34
  | 35, _, _ => exact skips35
  | 36, _, _ => exact skips36
  | 37, _, _ => exact skips37
  | 38, _, _ => exact skips38
  | 39, _, _ => exact skips39
  | 40, _, _ => exact skips40
  | 41, _, _ => exact skips41
  | 42, _, _ => exact skips42
  | 43, _, _ => exact skips43
  | 44, _, _ => exact skips44
  | 45, _, _ => exact skips45
  | 46, _, _ => exact skips46
  | 47, _, _ => exact skips47
  | 48, _, _ => exact skips48
  | 49, _, _ => exact skips49
  | 50, _, _ => exact skips50
  | 51, _, _ => exact skips51
  | _+52, _, h => exact absurd h (by omega)

theorem ups_hits : ∀ u ∈ ups, u.hits.all hitOk = true := by
  simp only [ups, List.forall_mem_cons]
  exact ⟨hits_upm3, hits_upm2, hits_upm1, hits_up0, hits_up1, hits_up2, hits_up3, hits_up4, hits_up5, hits_up6, fun _ h => nomatch h⟩

theorem downs_hits : ∀ u ∈ downs, u.hits.all hitOk = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨hits_downm3, hits_downm2, hits_downm1, hits_down0, hits_down1, hits_down2, hits_down3, hits_down4, fun _ h => nomatch h⟩

end AsIf.Log2p1
