import AsIf.GPU.PTX64.Closed
import AsIf.GPU.PTX64.Math64.Add
import AsIf.GPU.PTX64.Math64.AngleSide
import AsIf.GPU.PTX64.Math64.Arc
import AsIf.GPU.PTX64.Math64.ArcPublic
import AsIf.GPU.PTX64.Math64.Arctan
import AsIf.GPU.PTX64.Math64.Asin
import AsIf.GPU.PTX64.Math64.AsinPublic
import AsIf.GPU.PTX64.Math64.Atan
import AsIf.GPU.PTX64.Math64.Atan2
import AsIf.GPU.PTX64.Math64.Atan2f
import AsIf.GPU.PTX64.Math64.Atan2fPublic
import AsIf.GPU.PTX64.Math64.Atan2Tiny
import AsIf.GPU.PTX64.Math64.AtanAbove
import AsIf.GPU.PTX64.Math64.AtanAll
import AsIf.GPU.PTX64.Math64.AtanPublic
import AsIf.GPU.PTX64.Math64.AtanSide
import AsIf.GPU.PTX64.Math64.Bisect
import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.CbrtPublic
import AsIf.GPU.PTX64.Math64.CbrtSearch
import AsIf.GPU.PTX64.Math64.Copy
import AsIf.GPU.PTX64.Math64.CosRest
import AsIf.GPU.PTX64.Math64.DivLimb
import AsIf.GPU.PTX64.Math64.Exact
import AsIf.GPU.PTX64.Math64.Exp
import AsIf.GPU.PTX64.Math64.ExpAll
import AsIf.GPU.PTX64.Math64.ExpLimbs
import AsIf.GPU.PTX64.Math64.ExpPublic
import AsIf.GPU.PTX64.Math64.Fma
import AsIf.GPU.PTX64.Math64.Fmaf
import AsIf.GPU.PTX64.Math64.Fmod
import AsIf.GPU.PTX64.Math64.Fmodf
import AsIf.GPU.PTX64.Math64.Free
import AsIf.GPU.PTX64.Math64.Hyper
import AsIf.GPU.PTX64.Math64.HyperAbove
import AsIf.GPU.PTX64.Math64.HyperAll
import AsIf.GPU.PTX64.Math64.HyperPublic
import AsIf.GPU.PTX64.Math64.HyperSide
import AsIf.GPU.PTX64.Math64.Hypot
import AsIf.GPU.PTX64.Math64.Hypotf
import AsIf.GPU.PTX64.Math64.HypotPublic
import AsIf.GPU.PTX64.Math64.HypotSearch
import AsIf.GPU.PTX64.Math64.Limbs
import AsIf.GPU.PTX64.Math64.LnSide
import AsIf.GPU.PTX64.Math64.LnSideAll
import AsIf.GPU.PTX64.Math64.LnSideAtanh
import AsIf.GPU.PTX64.Math64.LnSideSearch
import AsIf.GPU.PTX64.Math64.LnSideTry
import AsIf.GPU.PTX64.Math64.LnTwo
import AsIf.GPU.PTX64.Math64.Log
import AsIf.GPU.PTX64.Math64.Log1p
import AsIf.GPU.PTX64.Math64.Log1pPublic
import AsIf.GPU.PTX64.Math64.LogPublic
import AsIf.GPU.PTX64.Math64.Memory
import AsIf.GPU.PTX64.Math64.More
import AsIf.GPU.PTX64.Math64.Mul
import AsIf.GPU.PTX64.Math64.MulLimb
import AsIf.GPU.PTX64.Math64.Order
import AsIf.GPU.PTX64.Math64.Part
import AsIf.GPU.PTX64.Math64.Pi
import AsIf.GPU.PTX64.Math64.PowAll
import AsIf.GPU.PTX64.Math64.PowerRound
import AsIf.GPU.PTX64.Math64.Quarter
import AsIf.GPU.PTX64.Math64.Round
import AsIf.GPU.PTX64.Math64.Rsqrt
import AsIf.GPU.PTX64.Math64.RsqrtSearch
import AsIf.GPU.PTX64.Math64.Shr
import AsIf.GPU.PTX64.Math64.SinRest
import AsIf.GPU.PTX64.Math64.Sub
import AsIf.GPU.PTX64.Math64.Tail
import AsIf.GPU.PTX64.Math64.TanAbove
import AsIf.GPU.PTX64.Math64.TanPublic
import AsIf.GPU.PTX64.Math64.TanSide
import AsIf.GPU.PTX64.Math64.Trig
import AsIf.GPU.PTX64.Math64.TrigAbove
import AsIf.GPU.PTX64.Math64.TrigAll
import AsIf.GPU.PTX64.Math64.TrigNear
import AsIf.GPU.PTX64.Math64.TrigPi
import AsIf.GPU.PTX64.Math64.TrigPiPublic
import AsIf.GPU.PTX64.Math64.TrigPublic
import AsIf.GPU.PTX64.Math64.TrigReduce
import AsIf.GPU.PTX64.Math64.TrigRound
import AsIf.GPU.PTX64.Math64.TrigSide
import AsIf.GPU.PTX64.Math64.Whole

/-!
The final theorems about the 38 public functions of kernels/ptx/math64/library.ptx, one for each
function `F` with a complete proof: the text of `F` keeps the contract `Specs.F`, and the text of
every function that it calls was used for this, not only its contract. Fn.lean says what `Fn₀` and
`Fn` mean. Some functions have the hypothesis `Places` of AsIf/Machine/Divisions.lean: some results
of the Lean definitions are finite. It is not about the text, and `AsIfReal.Machine.places` proves
it.

`ptx_open` has the functions without such a theorem, and there are none. The build fails if a
theorem is missing here and its function is not in the list, or if the list has a function too many
(see Closed.lean).
-/

namespace AsIf.GPU.PTX64

namespace Public

open AsIf.Machine (Places)
open Machine64 (limbs more order)

variable {W : World}

/-! The slow paths of `asin`, `acos`, `asinpi` and `acospi`. -/

theorem trig_above (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.asif_m64_trig_above Specs.asif_m64_trig_above :=
  Machine64.TrigAbove.right h
    (Machine64.trig_side h (limbs h y) (order h y) (Machine64.free h y)) (more h)

theorem sinpi_above (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.asif_m64_sinpi_above Specs.asif_m64_sinpi_above :=
  Machine64.SinpiAbove.right h
    (Machine64.sinpi_side h (limbs h y) (order h y) (Machine64.free h y)) (more h)

/-! The public functions. -/

theorem as_if_acos_cr (pl : Places) : Fn W Lib.as_if_acos_cr Specs.as_if_acos_cr :=
  fun h y => Machine64.acos h pl (trig_above h y)
theorem as_if_acosh_cr : Fn W Lib.as_if_acosh_cr Specs.as_if_acosh_cr :=
  fun h y => Machine64.acosh h (Machine64.hyper_above h y)
theorem as_if_acospi_cr (pl : Places) : Fn W Lib.as_if_acospi_cr Specs.as_if_acospi_cr :=
  fun h y => Machine64.acospi h pl (sinpi_above h y)
theorem as_if_asin_cr (pl : Places) : Fn W Lib.as_if_asin_cr Specs.as_if_asin_cr :=
  fun h y => Machine64.asin h pl (trig_above h y)
theorem as_if_asinh_cr : Fn W Lib.as_if_asinh_cr Specs.as_if_asinh_cr :=
  fun h y => Machine64.asinh h (Machine64.hyper_above h y)
theorem as_if_asinpi_cr (pl : Places) : Fn W Lib.as_if_asinpi_cr Specs.as_if_asinpi_cr :=
  fun h y => Machine64.asinpi h pl (sinpi_above h y)
theorem as_if_atan_cr (pl : Places) : Fn W Lib.as_if_atan_cr Specs.as_if_atan_cr :=
  Machine64.atan_cr pl
theorem as_if_atan2_cr (pl : Places) : Fn W Lib.as_if_atan2_cr Specs.as_if_atan2_cr :=
  Machine64.atan2_cr pl
theorem as_if_atan2f_cr (pl : Places) : Fn W Lib.as_if_atan2f_cr Specs.as_if_atan2f_cr :=
  Machine64.atan2f_cr pl
theorem as_if_atanh_cr : Fn W Lib.as_if_atanh_cr Specs.as_if_atanh_cr :=
  fun h y => Machine64.atanh h (Machine64.hyper_above h y)
theorem as_if_atanpi_cr (pl : Places) : Fn W Lib.as_if_atanpi_cr Specs.as_if_atanpi_cr :=
  Machine64.atanpi_cr pl
theorem as_if_cbrt_cr : Fn₀ W Lib.as_if_cbrt_cr Specs.as_if_cbrt_cr := Machine64.cbrt
theorem as_if_cos_cr : Fn W Lib.as_if_cos_cr Specs.as_if_cos_cr := Machine64.cos_cr
theorem as_if_cosh_cr (pl : Places) : Fn W Lib.as_if_cosh_cr Specs.as_if_cosh_cr :=
  Machine64.cosh_cr pl
theorem as_if_cospi_cr : Fn W Lib.as_if_cospi_cr Specs.as_if_cospi_cr := Machine64.cospi_cr
theorem as_if_exp_cr : Fn W Lib.as_if_exp_cr Specs.as_if_exp_cr := Machine64.exp_cr
theorem as_if_exp10_cr : Fn W Lib.as_if_exp10_cr Specs.as_if_exp10_cr := Machine64.exp10_cr
theorem as_if_exp2_cr : Fn W Lib.as_if_exp2_cr Specs.as_if_exp2_cr := Machine64.exp2_cr
theorem as_if_expm1_cr : Fn W Lib.as_if_expm1_cr Specs.as_if_expm1_cr := Machine64.expm1_cr
theorem as_if_fma_cr : Fn₀ W Lib.as_if_fma_cr Specs.as_if_fma_cr := Machine64.fma
theorem as_if_fmaf_cr : Fn₀ W Lib.as_if_fmaf_cr Specs.as_if_fmaf_cr := fun _ => Machine64.fmaf
theorem as_if_fmod_cr : Fn₀ W Lib.as_if_fmod_cr Specs.as_if_fmod_cr := fun _ => Machine64.fmod
theorem as_if_fmodf_cr : Fn₀ W Lib.as_if_fmodf_cr Specs.as_if_fmodf_cr := fun _ => Machine64.fmodf
theorem as_if_hypot_cr : Fn₀ W Lib.as_if_hypot_cr Specs.as_if_hypot_cr := Machine64.hypot
theorem as_if_hypotf_cr : Fn₀ W Lib.as_if_hypotf_cr Specs.as_if_hypotf_cr :=
  fun _ => Machine64.hypotf
theorem as_if_log_cr : Fn W Lib.as_if_log_cr Specs.as_if_log_cr :=
  fun h y => Machine64.log h (Machine64.ln_side h y)
theorem as_if_log10_cr : Fn W Lib.as_if_log10_cr Specs.as_if_log10_cr :=
  fun h y => Machine64.log10 h (Machine64.ln_side h y)
theorem as_if_log1p_cr : Fn W Lib.as_if_log1p_cr Specs.as_if_log1p_cr :=
  fun h y => Machine64.log1p h (Machine64.hyper_above h y)
theorem as_if_log2_cr : Fn W Lib.as_if_log2_cr Specs.as_if_log2_cr :=
  fun h y => Machine64.log2 h (Machine64.ln_side h y)
theorem as_if_pow_cr : Fn W Lib.as_if_pow_cr Specs.as_if_pow_cr := Machine64.pow_cr
theorem as_if_powf_cr : Fn W Lib.as_if_powf_cr Specs.as_if_powf_cr := Machine64.powf_cr
theorem as_if_rsqrt_cr : Fn₀ W Lib.as_if_rsqrt_cr Specs.as_if_rsqrt_cr := Machine64.rsqrt
theorem as_if_sin_cr : Fn W Lib.as_if_sin_cr Specs.as_if_sin_cr := Machine64.sin_cr
theorem as_if_sinh_cr (pl : Places) : Fn W Lib.as_if_sinh_cr Specs.as_if_sinh_cr :=
  Machine64.sinh_cr pl
theorem as_if_sinpi_cr : Fn W Lib.as_if_sinpi_cr Specs.as_if_sinpi_cr := Machine64.sinpi_cr
theorem as_if_tan_cr (pl : Places) : Fn W Lib.as_if_tan_cr Specs.as_if_tan_cr := Machine64.tan_cr pl
theorem as_if_tanh_cr (pl : Places) : Fn W Lib.as_if_tanh_cr Specs.as_if_tanh_cr :=
  Machine64.tanh_cr pl
theorem as_if_tanpi_cr (pl : Places) : Fn W Lib.as_if_tanpi_cr Specs.as_if_tanpi_cr :=
  Machine64.tanpi_cr pl

end Public

ptx_open []

end AsIf.GPU.PTX64
