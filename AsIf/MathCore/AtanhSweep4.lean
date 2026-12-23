import AsIf.MathCore.AtanhRuns

/-! No unlisted input of `atanhf` has a result near a midpoint, part 4. The run is cut to save memory. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false

private theorem cut {l : List Piece} {f : Piece → Bool} (n : Nat) (a : (l.take n).all f = true)
    (b : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, a, b]; rfl

theorem run10_a : (run10.take 3).all (·.clear) = true := by decide +kernel
theorem run10_b : ((run10.drop 3).take 3).all (·.clear) = true := by decide +kernel
theorem run10_c : (((run10.drop 3).drop 3).take 3).all (·.clear) = true := by decide +kernel
theorem run10_d : (((run10.drop 3).drop 3).drop 3).all (·.clear) = true := by decide +kernel
theorem run10_clear : run10.all (·.clear) = true := cut 3 run10_a (cut 3 run10_b (cut 3 run10_c run10_d))

end AsIf.Atanh
