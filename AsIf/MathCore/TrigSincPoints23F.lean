import AsIf.MathCore.TrigSincDeep
import AsIf.MathCore.TrigSincTable

/-! The exact checks of the table of the binade `t = 23`, chunk `5` of 36 inputs. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem points_23_5 : (((deepList 23).drop (36*5)).take 36).all (deepOk 23) = true := by
  decide +kernel

end AsIf.TrigSinc
