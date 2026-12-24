import AsIf.Math64.Source.Acos
import AsIf.Math64.Source.Acosh
import AsIf.Math64.Source.Acospi
import AsIf.Math64.Source.ArcCore
import AsIf.Math64.Source.Asin
import AsIf.Math64.Source.Asinh
import AsIf.Math64.Source.Asinpi
import AsIf.Math64.Source.Atan
import AsIf.Math64.Source.Atan2
import AsIf.Math64.Source.Atan2f
import AsIf.Math64.Source.AtanCore
import AsIf.Math64.Source.AtanNear
import AsIf.Math64.Source.AtanSide
import AsIf.Math64.Source.Atanh
import AsIf.Math64.Source.Atanpi
import AsIf.Math64.Source.Base
import AsIf.Math64.Source.Cbrt
import AsIf.Math64.Source.Cos
import AsIf.Math64.Source.Cosh
import AsIf.Math64.Source.Cospi
import AsIf.Math64.Source.Dd
import AsIf.Math64.Source.DdRound
import AsIf.Math64.Source.Exp
import AsIf.Math64.Source.Exp10
import AsIf.Math64.Source.Exp2
import AsIf.Math64.Source.ExpCore
import AsIf.Math64.Source.Expm1
import AsIf.Math64.Source.Expm1Core
import AsIf.Math64.Source.Fma
import AsIf.Math64.Source.Fmaf
import AsIf.Math64.Source.Fmod
import AsIf.Math64.Source.Fmodf
import AsIf.Math64.Source.HyperNear
import AsIf.Math64.Source.HyperSide
import AsIf.Math64.Source.Hypot
import AsIf.Math64.Source.Hypotf
import AsIf.Math64.Source.Limbs
import AsIf.Math64.Source.LnSide
import AsIf.Math64.Source.Log
import AsIf.Math64.Source.Log10
import AsIf.Math64.Source.Log1p
import AsIf.Math64.Source.Log2
import AsIf.Math64.Source.LogCore
import AsIf.Math64.Source.LogDd
import AsIf.Math64.Source.LogRound
import AsIf.Math64.Source.Pow
import AsIf.Math64.Source.PowCore
import AsIf.Math64.Source.PowNear
import AsIf.Math64.Source.PowerRound
import AsIf.Math64.Source.Powf
import AsIf.Math64.Source.PowfNear
import AsIf.Math64.Source.Round
import AsIf.Math64.Source.Rsqrt
import AsIf.Math64.Source.Sin
import AsIf.Math64.Source.Sinh
import AsIf.Math64.Source.Sinpi
import AsIf.Math64.Source.Tan
import AsIf.Math64.Source.TanCore
import AsIf.Math64.Source.TanSide
import AsIf.Math64.Source.Tanh
import AsIf.Math64.Source.Tanpi
import AsIf.Math64.Source.TrigCore
import AsIf.Math64.Source.TrigReduce
import AsIf.Math64.Source.TrigSide
import AsIf.Math64.Source.TrigTurn
import AsIf.Math64.Source.Wide

/-! Written by `tests/oracle/lean_core64.py`. Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

/-- The name of each public function, its argument types and result type (`f` or `d`), and
its value on words, with a number of steps for its loops. -/
def table : List (String × String × (Nat → List W64 → Option W64)) := [
  ("as_if_acos_cr", "dd", fun n w => (as_if_acos_cr n w[0]!).map id),
  ("as_if_acosh_cr", "dd", fun n w => (as_if_acosh_cr n w[0]!).map id),
  ("as_if_acospi_cr", "dd", fun n w => (as_if_acospi_cr n w[0]!).map id),
  ("as_if_asin_cr", "dd", fun n w => (as_if_asin_cr n w[0]!).map id),
  ("as_if_asinh_cr", "dd", fun n w => (as_if_asinh_cr n w[0]!).map id),
  ("as_if_asinpi_cr", "dd", fun n w => (as_if_asinpi_cr n w[0]!).map id),
  ("as_if_atan_cr", "dd", fun n w => (as_if_atan_cr n w[0]!).map id),
  ("as_if_atan2_cr", "ddd", fun n w => (as_if_atan2_cr n w[0]! w[1]!).map id),
  ("as_if_atan2f_cr", "fff", fun n w => (as_if_atan2f_cr n (w[0]!.setWidth 32) (w[1]!.setWidth 32)).map (·.setWidth 64)),
  ("as_if_atanh_cr", "dd", fun n w => (as_if_atanh_cr n w[0]!).map id),
  ("as_if_atanpi_cr", "dd", fun n w => (as_if_atanpi_cr n w[0]!).map id),
  ("as_if_cbrt_cr", "dd", fun n w => some ((as_if_cbrt_cr w[0]!))),
  ("as_if_cos_cr", "dd", fun n w => (as_if_cos_cr n w[0]!).map id),
  ("as_if_cosh_cr", "dd", fun n w => (as_if_cosh_cr n w[0]!).map id),
  ("as_if_cospi_cr", "dd", fun n w => (as_if_cospi_cr n w[0]!).map id),
  ("as_if_exp_cr", "dd", fun n w => (as_if_exp_cr n w[0]!).map id),
  ("as_if_exp10_cr", "dd", fun n w => (as_if_exp10_cr n w[0]!).map id),
  ("as_if_exp2_cr", "dd", fun n w => (as_if_exp2_cr n w[0]!).map id),
  ("as_if_expm1_cr", "dd", fun n w => (as_if_expm1_cr n w[0]!).map id),
  ("as_if_fma_cr", "dddd", fun n w => some ((as_if_fma_cr w[0]! w[1]! w[2]!))),
  ("as_if_fmaf_cr", "ffff", fun n w => some ((as_if_fmaf_cr (w[0]!.setWidth 32) (w[1]!.setWidth 32) (w[2]!.setWidth 32)).setWidth 64)),
  ("as_if_fmod_cr", "ddd", fun n w => some ((as_if_fmod_cr w[0]! w[1]!))),
  ("as_if_fmodf_cr", "fff", fun n w => some ((as_if_fmodf_cr (w[0]!.setWidth 32) (w[1]!.setWidth 32)).setWidth 64)),
  ("as_if_hypot_cr", "ddd", fun n w => some ((as_if_hypot_cr w[0]! w[1]!))),
  ("as_if_hypotf_cr", "fff", fun n w => some ((as_if_hypotf_cr (w[0]!.setWidth 32) (w[1]!.setWidth 32)).setWidth 64)),
  ("as_if_log_cr", "dd", fun n w => (as_if_log_cr n w[0]!).map id),
  ("as_if_log10_cr", "dd", fun n w => (as_if_log10_cr n w[0]!).map id),
  ("as_if_log1p_cr", "dd", fun n w => (as_if_log1p_cr n w[0]!).map id),
  ("as_if_log2_cr", "dd", fun n w => (as_if_log2_cr n w[0]!).map id),
  ("as_if_pow_cr", "ddd", fun n w => (as_if_pow_cr n w[0]! w[1]!).map id),
  ("as_if_powf_cr", "fff", fun n w => (as_if_powf_cr n (w[0]!.setWidth 32) (w[1]!.setWidth 32)).map (·.setWidth 64)),
  ("as_if_rsqrt_cr", "dd", fun n w => some ((as_if_rsqrt_cr w[0]!))),
  ("as_if_sin_cr", "dd", fun n w => (as_if_sin_cr n w[0]!).map id),
  ("as_if_sinh_cr", "dd", fun n w => (as_if_sinh_cr n w[0]!).map id),
  ("as_if_sinpi_cr", "dd", fun n w => (as_if_sinpi_cr n w[0]!).map id),
  ("as_if_tan_cr", "dd", fun n w => (as_if_tan_cr n w[0]!).map id),
  ("as_if_tanh_cr", "dd", fun n w => (as_if_tanh_cr n w[0]!).map id),
  ("as_if_tanpi_cr", "dd", fun n w => (as_if_tanpi_cr n w[0]!).map id)]

end AsIf.Math64
