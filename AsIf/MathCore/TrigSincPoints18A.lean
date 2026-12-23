import AsIf.MathCore.TrigSincDeep
import AsIf.MathCore.TrigSincTable

/-! The exact checks of the table of the binade `t = 18`, chunk `0` of 36 inputs. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem points_18_0 : (((deepList 18).drop (36*0)).take 36).all (deepOk 18) = true := by
  decide +kernel

end AsIf.TrigSinc
