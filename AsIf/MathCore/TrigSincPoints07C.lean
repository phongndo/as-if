import AsIf.MathCore.TrigSincDeep
import AsIf.MathCore.TrigSincTable

/-! The exact checks of the table of the binade `t = 7`, chunk `2` of 36 inputs. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem points_7_2 : (((deepList 7).drop (36*2)).take 36).all (deepOk 7) = true := by
  decide +kernel

end AsIf.TrigSinc
