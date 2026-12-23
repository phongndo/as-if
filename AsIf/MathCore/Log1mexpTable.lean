import AsIf.MathCore.Log1mexpAll

/-! The table of `as_if_log1mexpf_cr`, and the ranges of its inputs. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Grid Sigmoid1
open Logit (Job floorOf)

set_option maxRecDepth 100000

theorem edge_codes : ∀ i < 125, 0x3f800001 ≤ edges.getD i 0 ∧ edges.getD i 0 ≤ 0x43000000 := by decide +kernel
theorem loss_range : ∀ i < 124, 0 < lossOf i ∧ lossOf i ≤ 2^13 := by decide +kernel
theorem edges_below : ((List.range 125).all fun i => job.edgeAt (2^30) (edges.getD i 0) (floorOf i) false) = true := by decide +kernel
theorem edges_above : ((List.range 125).all fun i => job.edgeAt (2^30) (edges.getD i 0 - 1) (floorOf i) true) = true := by decide +kernel
theorem walks_cover : ((List.range 124).all fun i =>
    coverOk ((walks.filter fun w => w.1.u == (i : Int) - 150).map (·.1.r)) true (edges.getD (i+1) 0) (edges.getD i 0)) = true := by
  decide +kernel
theorem walks_fit : (walks.all fun w => job.fits w.1) = true := by decide +kernel

theorem done : job.Done edges walks := ⟨edge_codes, loss_range, edges_below, edges_above, walks_cover, walks_fit, all_walks⟩

theorem directs_fit : directs.all Direct.fits = true := by decide +kernel
theorem direct_cover : coverOk (directs.map (·.r)) false 0x3e800000 0x42180000 = true := by decide +kernel

/-- The table: each entry is right. -/
theorem entries_ok : (hardWords.all fun x => Nat.blt 0 x.toNat && Nat.blt x.toNat 0x42180000 &&
    Nat.blt (2^31) (as_if_log1mexpf_cr x).toNat && cond (Nat.blt x.toNat 0x3e800000)
      (job.backIs (val x).toNat ((as_if_log1mexpf_cr x).toNat % 2^31)) (hardOk (sizeOne 1) x ((as_if_log1mexpf_cr x).toNat % 2^31))) = true := by
  decide +kernel

/-- From 38 on the result is the one of the exponential. This is the input that is close to a midpoint. -/
theorem large_point : pointIs (sizeOne 1) 17 11724696 0x000f6dce = true := by decide +kernel

end AsIf.Log1mexp
