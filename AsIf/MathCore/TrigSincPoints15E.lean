import AsIf.MathCore.TrigSincDeep
import AsIf.MathCore.TrigSincTable

/-! The exact checks of the table of the binade `t = 15`, chunk `4` of 36 inputs. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem points_15_4 : (((deepList 15).drop (36*4)).take 36).all (deepOk 15) = true := by
  decide +kernel

end AsIf.TrigSinc
