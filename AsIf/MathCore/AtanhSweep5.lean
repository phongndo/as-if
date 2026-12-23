import AsIf.MathCore.AtanhRuns

/-! No unlisted input of `atanhf` has a result near a midpoint, part 5. The run is cut to save memory. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false

private theorem cut {l : List Piece} {f : Piece → Bool} (n : Nat) (a : (l.take n).all f = true)
    (b : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, a, b]; rfl

theorem run11_a : (run11.take 4).all (·.clear) = true := by decide +kernel
theorem run11_b : ((run11.drop 4).take 4).all (·.clear) = true := by decide +kernel
theorem run11_c : (((run11.drop 4).drop 4).take 4).all (·.clear) = true := by decide +kernel
theorem run11_d : (((run11.drop 4).drop 4).drop 4).all (·.clear) = true := by decide +kernel
theorem run11_clear : run11.all (·.clear) = true := cut 4 run11_a (cut 4 run11_b (cut 4 run11_c run11_d))

end AsIf.Atanh
