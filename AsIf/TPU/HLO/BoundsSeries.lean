import AsIf.MathCore.Source
import AsIf.TPU.HLO.Clip

/-!
Two functions of `AsIf.MathCore` choose the number of steps of a loop from a few constants: the
continued fraction of `asif_e1e_gt_df` and the iteration of `as_if_lambert_w0f_cr`. The text runs each
loop as often as the largest constant says. The theorems hold for every word.
-/

namespace AsIf.TPU.HLO
open AsIf.MathCore

clipped Steps.asif_e1e_gt_df := asif_e1e_gt_df [36, 16]
clipped lambertSteps := as_if_lambert_w0f_cr [4]

namespace SeriesSteps

theorem e1e_counts (a b c : Bool) :
    let n := cond a 10#32 (cond b 18#32 (cond c 32#32 52#32))
    stepsTo 17#32 n ≤ 36 ∧ stepsTo 1#32 (cond (BitVec.slt n 16#32) n 16#32) ≤ 16 := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem lambert_count (c : Bool) : steps 0#32 (cond c 4#32 3#32) ≤ 4 := by cases c <;> decide +kernel

end SeriesSteps

open SeriesSteps

theorem e1e_gt_df_steps (x : W) : asif_e1e_gt_df x = Steps.asif_e1e_gt_df x := by
  obtain ⟨p, q⟩ := e1e_counts (fle 0x41800000#32 x) (fle 0x40c00000#32 x) (fle 0x40200000#32 x)
  unfold asif_e1e_gt_df Steps.asif_e1e_gt_df
  dsimp only
  rw [loop_stepsTo p (by decide), loop_stepsTo q (by decide)]

theorem lambert_steps (x : W) : as_if_lambert_w0f_cr x = lambertSteps x := by
  refine cond_else fun _ => cond_else fun _ => cond_else fun _ => cond_else fun _ =>
    cond_else fun _ => ?_
  dsimp only
  rw [loop_steps (lambert_count (flt x (fneg 0x3eb33333#32))) (by decide)]

end AsIf.TPU.HLO
