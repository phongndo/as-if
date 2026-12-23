import AsIf.MathCore.AtanhRuns

/-! No unlisted input of `atanhf` has a result near a midpoint, part 6. The run is cut to save memory. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false

private theorem cut {l : List Piece} {f : Piece → Bool} (n : Nat) (a : (l.take n).all f = true)
    (b : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, a, b]; rfl

theorem run12_a : (run12.take 4).all (·.clear) = true := by decide +kernel
theorem run12_b : ((run12.drop 4).take 4).all (·.clear) = true := by decide +kernel
theorem run12_c : (((run12.drop 4).drop 4).take 4).all (·.clear) = true := by decide +kernel
theorem run12_d : (((run12.drop 4).drop 4).drop 4).all (·.clear) = true := by decide +kernel
theorem run12_clear : run12.all (·.clear) = true := cut 4 run12_a (cut 4 run12_b (cut 4 run12_c run12_d))

end AsIf.Atanh
