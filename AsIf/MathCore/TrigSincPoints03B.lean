import AsIf.MathCore.TrigSincDeep
import AsIf.MathCore.TrigSincTable

/-! The exact checks of the table of the binade `t = 3`, chunk `1` of 36 inputs. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem points_3_1 : (((deepList 3).drop (36*1)).take 36).all (deepOk 3) = true := by
  decide +kernel

end AsIf.TrigSinc
