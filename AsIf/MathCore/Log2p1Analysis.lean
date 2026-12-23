import AsIf.MathCore.Log2p1Stages

/-! The error analyses of the three parts of the branch `|x| ≤ 1/8` of `log2p1f`, the last one per binade. -/

namespace AsIf.Log2p1
open Poly Program MathCore EFT EFT.Lane Real32 LogTools Model Model.Model

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
set_option Elab.async false

theorem a1_analysis : analyze (2^88) stageA1 rangeA1 (a1Ok (2^88) (2^120) (2^155) (2^135)) = true := by
  decide +kernel

theorem a2_analysis : analyze (2^88) stageA2 rangeA2 (a2Ok (2^88) (2^115) (2^156) (2^136)) = true := by
  decide +kernel

/-- Binade `k = i+4`, `|x| ≤ 2^(1-k)`: gap `2^(118-k)` with trimming at `2^(100-k)`. -/
theorem b_analysis : ((List.range 48).all fun i => bOk (i+4) (2^(96-i)) (2^(114-i))) = true := by
  decide +kernel

end AsIf.Log2p1
