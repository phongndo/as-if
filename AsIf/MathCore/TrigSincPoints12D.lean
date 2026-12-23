import AsIf.MathCore.TrigSincDeep
import AsIf.MathCore.TrigSincTable

/-! The exact checks of the table of the binade `t = 12`, chunk `3` of 36 inputs. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem points_12_3 : (((deepList 12).drop (36*3)).take 36).all (deepOk 12) = true := by
  decide +kernel

end AsIf.TrigSinc
