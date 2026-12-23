import AsIf.MathCore.TrigSincDeep
import AsIf.MathCore.TrigSincTable

/-! The exact checks of the table of the binade `t = 9`, chunk `1` of 36 inputs. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem points_9_1 : (((deepList 9).drop (36*1)).take 36).all (deepOk 9) = true := by
  decide +kernel

end AsIf.TrigSinc
