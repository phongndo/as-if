import AsIf.MathCore.TrigSincSmall
import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The checks behind `sincf` reject wrong facts. Each case is a real computation with one thing changed. -/

namespace AsIf.TrigSinc

set_option Elab.async false
set_option maxRecDepth 100000

/-! ### Main branch, `2^-5 ≤ |x| < 2^23` -/

/-- The table word of `M/2^22`, `M = 12688648`, and its two neighbours. -/
theorem main_word_ok : hardOk 22 12688648 (BitVec.ofNat 32 0xbc08631b) = true := by decide +kernel
theorem main_word_up : hardOk 22 12688648 (BitVec.ofNat 32 0xbc08631c) = false := by decide +kernel
theorem main_word_down : hardOk 22 12688648 (BitVec.ofNat 32 0xbc08631a) = false := by decide +kernel

/-- The block of the sweep with that input passes, and fails when the input is not listed. -/
theorem main_block_ok : run (deepOf 22) 22 131 1 = true := by decide +kernel
theorem main_block_needs_hard : run (fun M => deepOf 22 M && M != 12688648) 22 131 1 = false := by decide +kernel

/-- A listed input: the exact check accepts the C result, not its neighbours. -/
theorem main_deep_ok : deepOk 22 8388609 = true := by decide +kernel
theorem main_deep_up : exactF 22 8388609 (fun n r k => codeF 22 8388609 n r fun w => k (w + 1#32)) = false := by
  decide +kernel
theorem main_deep_down : exactF 22 8388609 (fun n r k => codeF 22 8388609 n r fun w => k (w - 1#32)) = false := by
  decide +kernel

/-! ### Small branch, `2^-13 ≤ |x| < 2^-5` -/

/-- The table word of `M/2^33`, `M = 13826395`, and its two neighbours. -/
theorem small_word_ok : hardSmallOk 33 13826395 (BitVec.ofNat 32 0x3f7fffb9) = true := by decide +kernel
theorem small_word_up : hardSmallOk 33 13826395 (BitVec.ofNat 32 0x3f7fffba) = false := by decide +kernel
theorem small_word_down : hardSmallOk 33 13826395 (BitVec.ofNat 32 0x3f7fffb8) = false := by decide +kernel

/-- The walk of binade 33 fails without the table input, and without any exact run. -/
theorem small_walk_needs_hard :
    (lowOk 33 26 8388608 && walk 33 (fun M => smallDeep 33 M && M != 13826395) 16777216 81 26 8388608) = false := by
  decide +kernel
theorem small_walk_needs_deep : (lowOk 33 26 8388608 && walk 33 (fun _ => false) 16777216 81 26 8388608) = false := by
  decide +kernel

/-- The level of the first input is checked: one level higher is rejected. -/
theorem small_level : lowOk 33 27 8388608 = false := by decide +kernel
/-- An input of the walk that was run exactly: the C result passes, its neighbours do not. -/
theorem small_deep_ok : smallOk 33 10784511 = true := by decide +kernel
theorem small_deep_up : smallExact 33 10784511 (fun k => smallF (word 33 10784511) fun w => k (w + 1#32)) = false := by
  decide +kernel
theorem small_deep_down : smallExact 33 10784511 (fun k => smallF (word 33 10784511) fun w => k (w - 1#32)) = false := by
  decide +kernel

end AsIf.TrigSinc
