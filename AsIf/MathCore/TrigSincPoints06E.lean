import AsIf.MathCore.TrigSincDeep
import AsIf.MathCore.TrigSincTable

/-! The exact checks of the table of the binade `t = 6`, chunk `4` of 36 inputs. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem points_6_4 : (((deepList 6).drop (36*4)).take 36).all (deepOk 6) = true := by
  decide +kernel

end AsIf.TrigSinc
