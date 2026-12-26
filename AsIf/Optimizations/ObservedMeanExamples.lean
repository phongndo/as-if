import AsIf.Optimizations.ObservedMean

/-!
Three kinds of refusal. Actual permutations can disagree on a threshold,
the interval can contain an unattainable sum, and the ends of an interval
can agree even when the interior disagrees.
-/

namespace AsIf.Optimizations.ObservedMean

open Format IEEE754 OrderedMean

set_option exponentiation.threshold 3072
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

/-- Reuse the shortest order-sensitive row from SquareMean. A filter
can avoid recomputation on it by asking for a coarser observation. -/
theorem triplet :
    let a := [0x3f800000, 0x3a5b6186, 0x323504f4]
    let b := [0x3a5b6186, 0x323504f4, 0x3f800000]
    let t := (b.map SquareMean.term).foldl (fadd binary64 .rn 0) 0
    SquareMean.reference a = 0x3eaaaab3 ∧ SquareMean.reference b = 0x3eaaaab2 ∧
    t = 0x3ff00000bc000000 ∧
    guard 3 t [] (.le 0x3eaaaab3) = some true ∧
    guard 3 t [] (.le 0x3eaaaab2) = none := by
  decide +kernel

/-- One test on the exact sum, two on the observed center. The
three-way answer is true, then unknown for four ranks, then false. -/
theorem two_tests :
    let k := 0x3ff00000bc000000
    let f := Filter.le 0x3eaaaab2
    (table 3 [] f).rows = [(k, true)] ∧
    (decision 3 [] f).tests = [k-2, k+2] ∧
    (decision 3 [] f).depth = 2 ∧
    [k-2, k-1, k+2, k+3].map (fun t => guard 3 t [] f) =
      [some true, none, none, some false] := by
  have cut : Filter.firstAbove binary64.inf (mean (count 3))
      (Preimage.pull binary32 [] 0x3eaaaab2) = 0x3ff00000bc000001 := by
    decide +kernel
  dsimp only [decision, guard, table, compile, Filter.pull]
  rw [cut]
  have candidates : (Filter.lessThan 0x3ff00000bc000001).candidates binary64.inf
      binary64.inf (lower 3) (upper 3) = [0x3ff00000bc000002, 0x3ff00000bbfffffe] := by
    decide +kernel
  unfold Filter.windowTree ThresholdTree.compile
  rw [ThresholdTree.balanced_tests, ThresholdTree.balanced_depth, candidates]
  have keep : ([0x3ff00000bc000002, 0x3ff00000bbfffffe] : List Nat).eraseDups.filter
      (fun k => decide (k < binary64.inf ∧
        ((Filter.lessThan 0x3ff00000bc000001).prepare binary64.inf).window (lower 3) (upper 3) k ≠
        ((Filter.lessThan 0x3ff00000bc000001).prepare binary64.inf).window (lower 3) (upper 3) (k+1))) =
      [0x3ff00000bc000002, 0x3ff00000bbfffffe] := by decide +kernel
  unfold ThresholdTree.changes
  rw [keep, List.mergeSort_pair]
  decide +kernel

/-- Both orders give the same sum, exactly on a rounding boundary.
The next rank is permitted by the distance bound but unreachable by a
permutation of these two squares. The guard correctly refuses. -/
theorem pair_refusal :
    let xs := [0x3fb504f3, 0x3a000000]
    let t := 0x4000000010000000
    let sum := fun ys : List Nat => (ys.map SquareMean.term).foldl (fadd binary64 .rn 0) 0
    sum xs = t ∧ sum xs.reverse = t ∧
    mean (count 2) t = 0x3f800000 ∧ mean (count 2) (t+1) = 0x3f800001 ∧
    guard 2 t [] (.le 0x3f800000) = none := by
  decide +kernel

/-- A Boolean filter selecting just the middle word. Agreement at both
ends of a wide interval cannot justify accepting this filter. -/
theorem island :
    let n := 2^29
    let t := 0x41c0000020000000
    let f := Filter.both (.le 0x3f800001) (.gt 0x3f800000)
    let atSum := fun s => observe [] f (mean (count n) s)
    atSum (lower n t) = false ∧ atSum t = true ∧ atSum (upper n t) = false ∧
    guard n t [] f = none ∧
    (table n [] f).rows = [(0x41c0000010000000, false), (0x41c000002fffffff, true)] := by
  have edges :
      ((compile (2^29) [] (Filter.both (.le 0x3f800001) (.gt 0x3f800000))).boundaries.filter
        fun k => decide (k < binary64.inf)) = [0x41c000002fffffff, 0x41c0000010000000] := by
    decide +kernel
  dsimp only [guard, table, Filter.prepare, Filter.keys]
  rw [edges, List.mergeSort_pair]
  decide +kernel

end AsIf.Optimizations.ObservedMean
