import AsIf.AArch64.Math64.ArcAll
import AsIf.AArch64.Math64.AsinPublic
import AsIf.AArch64.Math64.Atan2
import AsIf.AArch64.Math64.Atan2f
import AsIf.AArch64.Math64.AtanPublic
import AsIf.AArch64.Math64.ExpAll
import AsIf.AArch64.Math64.HyperAll
import AsIf.AArch64.Math64.LogAll
import AsIf.AArch64.Math64.PowAll
import AsIf.AArch64.Math64.TanAbove
import AsIf.AArch64.Math64.TanPublic
import AsIf.AArch64.Math64.TrigAbove
import AsIf.AArch64.Math64.TrigAll
import AsIf.X86.Math64.ArcAll
import AsIf.X86.Math64.AsinPublic
import AsIf.X86.Math64.Atan2
import AsIf.X86.Math64.Atan2f
import AsIf.X86.Math64.AtanPublic
import AsIf.X86.Math64.ExpAll
import AsIf.X86.Math64.HyperAll
import AsIf.X86.Math64.LogAll
import AsIf.X86.Math64.PowAll
import AsIf.X86.Math64.TanAbove
import AsIf.X86.Math64.TanPublic
import AsIf.X86.Math64.TrigAbove
import AsIf.X86.Math64.TrigAll
import AsIfReal.Machine.Binary
import AsIfReal.Machine.Places
import AsIfReal.Machine.Unary

/-!
**The functions with a slow path, from the bytes to real numbers**, on x86-64 Linux and Apple
silicon. `Spec.X86`, `Spec.Arm64` and their forms for two words say what is proved and assumed.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Machine.Math64

theorem exp_x86 : Spec.exp.X86 X86.Calls64.as_if_exp_cr :=
  Spec.x86 Spec.exp_holds exp_mono rfl rfl
    X86.Machine64.exp_cr
theorem exp_arm64 : Spec.exp.Arm64 AArch64.Calls64.as_if_exp_cr :=
  Spec.arm64 Spec.exp_holds exp_mono rfl rfl
    AArch64.Machine64.exp_cr

theorem exp2_x86 : Spec.exp2.X86 X86.Calls64.as_if_exp2_cr :=
  Spec.x86 Spec.exp2_holds exp2_mono rfl rfl
    X86.Machine64.exp2_cr
theorem exp2_arm64 : Spec.exp2.Arm64 AArch64.Calls64.as_if_exp2_cr :=
  Spec.arm64 Spec.exp2_holds exp2_mono rfl rfl
    AArch64.Machine64.exp2_cr

theorem exp10_x86 : Spec.exp10.X86 X86.Calls64.as_if_exp10_cr :=
  Spec.x86 Spec.exp10_holds exp10_mono rfl rfl
    X86.Machine64.exp10_cr
theorem exp10_arm64 : Spec.exp10.Arm64 AArch64.Calls64.as_if_exp10_cr :=
  Spec.arm64 Spec.exp10_holds exp10_mono rfl rfl
    AArch64.Machine64.exp10_cr

theorem expm1_x86 : Spec.expm1.X86 X86.Calls64.as_if_expm1_cr :=
  Spec.x86 Spec.expm1_holds expm1_mono rfl rfl
    (X86.Machine64.expm1_cr X86.Machine64.hyper_above_all)
theorem expm1_arm64 : Spec.expm1.Arm64 AArch64.Calls64.as_if_expm1_cr :=
  Spec.arm64 Spec.expm1_holds expm1_mono rfl rfl
    (AArch64.Machine64.expm1_cr AArch64.Machine64.hyper_above_all)

theorem cosh_x86 : Spec.cosh.X86 X86.Calls64.as_if_cosh_cr :=
  Spec.x86 Spec.cosh_holds cosh_mono rfl rfl
    (X86.Machine64.cosh_cr places X86.Machine64.hyper_above_all)
theorem cosh_arm64 : Spec.cosh.Arm64 AArch64.Calls64.as_if_cosh_cr :=
  Spec.arm64 Spec.cosh_holds cosh_mono rfl rfl
    (AArch64.Machine64.cosh_cr places AArch64.Machine64.hyper_above_all)

theorem sinh_x86 : Spec.sinh.X86 X86.Calls64.as_if_sinh_cr :=
  Spec.x86 Spec.sinh_holds sinh_mono rfl rfl
    (X86.Machine64.sinh_cr places X86.Machine64.hyper_above_all)
theorem sinh_arm64 : Spec.sinh.Arm64 AArch64.Calls64.as_if_sinh_cr :=
  Spec.arm64 Spec.sinh_holds sinh_mono rfl rfl
    (AArch64.Machine64.sinh_cr places AArch64.Machine64.hyper_above_all)

theorem tanh_x86 : Spec.tanh.X86 X86.Calls64.as_if_tanh_cr :=
  Spec.x86 Spec.tanh_holds tanh_mono rfl rfl
    (X86.Machine64.tanh_cr places X86.Machine64.hyper_above_all)
theorem tanh_arm64 : Spec.tanh.Arm64 AArch64.Calls64.as_if_tanh_cr :=
  Spec.arm64 Spec.tanh_holds tanh_mono rfl rfl
    (AArch64.Machine64.tanh_cr places AArch64.Machine64.hyper_above_all)

theorem sin_x86 : Spec.sin.X86 X86.Calls64.as_if_sin_cr :=
  Spec.x86 Spec.sin_holds sin_mono rfl rfl
    X86.Machine64.sin_cr
theorem sin_arm64 : Spec.sin.Arm64 AArch64.Calls64.as_if_sin_cr :=
  Spec.arm64 Spec.sin_holds sin_mono rfl rfl
    AArch64.Machine64.sin_cr

theorem cos_x86 : Spec.cos.X86 X86.Calls64.as_if_cos_cr :=
  Spec.x86 Spec.cos_holds cos_mono rfl rfl
    X86.Machine64.cos_cr
theorem cos_arm64 : Spec.cos.Arm64 AArch64.Calls64.as_if_cos_cr :=
  Spec.arm64 Spec.cos_holds cos_mono rfl rfl
    AArch64.Machine64.cos_cr

theorem sinpi_x86 : Spec.sinpi.X86 X86.Calls64.as_if_sinpi_cr :=
  Spec.x86 Spec.sinpi_holds sinpi_mono rfl rfl
    X86.Machine64.sinpi_cr
theorem sinpi_arm64 : Spec.sinpi.Arm64 AArch64.Calls64.as_if_sinpi_cr :=
  Spec.arm64 Spec.sinpi_holds sinpi_mono rfl rfl
    AArch64.Machine64.sinpi_cr

theorem cospi_x86 : Spec.cospi.X86 X86.Calls64.as_if_cospi_cr :=
  Spec.x86 Spec.cospi_holds cospi_mono rfl rfl
    X86.Machine64.cospi_cr
theorem cospi_arm64 : Spec.cospi.Arm64 AArch64.Calls64.as_if_cospi_cr :=
  Spec.arm64 Spec.cospi_holds cospi_mono rfl rfl
    AArch64.Machine64.cospi_cr

theorem tan_x86 : Spec.tan.X86 X86.Calls64.as_if_tan_cr :=
  Spec.x86 Spec.tan_holds tan_mono rfl rfl
    (X86.Machine64.Trig.tan_over places X86.Machine64.tan_above)
theorem tan_arm64 : Spec.tan.Arm64 AArch64.Calls64.as_if_tan_cr :=
  Spec.arm64 Spec.tan_holds tan_mono rfl rfl
    (AArch64.Machine64.Trig.tan_over places AArch64.Machine64.tan_above)

theorem tanpi_x86 : Spec.tanpi.X86 X86.Calls64.as_if_tanpi_cr :=
  Spec.x86 Spec.tanpi_holds tanpi_mono rfl rfl
    (X86.Machine64.Trig.tanpi_over places X86.Machine64.tanpi_above)
theorem tanpi_arm64 : Spec.tanpi.Arm64 AArch64.Calls64.as_if_tanpi_cr :=
  Spec.arm64 Spec.tanpi_holds tanpi_mono rfl rfl
    (AArch64.Machine64.Trig.tanpi_over places AArch64.Machine64.tanpi_above)

theorem log_x86 : Spec.log.X86 X86.Calls64.as_if_log_cr :=
  Spec.x86 Spec.log_holds log_mono rfl rfl
    X86.Machine64.log_cr
theorem log_arm64 : Spec.log.Arm64 AArch64.Calls64.as_if_log_cr :=
  Spec.arm64 Spec.log_holds log_mono rfl rfl
    AArch64.Machine64.log_cr

theorem log2_x86 : Spec.log2.X86 X86.Calls64.as_if_log2_cr :=
  Spec.x86 Spec.log2_holds log2_mono rfl rfl
    X86.Machine64.log2_cr
theorem log2_arm64 : Spec.log2.Arm64 AArch64.Calls64.as_if_log2_cr :=
  Spec.arm64 Spec.log2_holds log2_mono rfl rfl
    AArch64.Machine64.log2_cr

theorem log10_x86 : Spec.log10.X86 X86.Calls64.as_if_log10_cr :=
  Spec.x86 Spec.log10_holds log10_mono rfl rfl
    X86.Machine64.log10_cr
theorem log10_arm64 : Spec.log10.Arm64 AArch64.Calls64.as_if_log10_cr :=
  Spec.arm64 Spec.log10_holds log10_mono rfl rfl
    AArch64.Machine64.log10_cr

theorem log1p_x86 : Spec.log1p.X86 X86.Calls64.as_if_log1p_cr :=
  Spec.x86 Spec.log1p_holds log1p_mono rfl rfl
    X86.Machine64.log1p_cr
theorem log1p_arm64 : Spec.log1p.Arm64 AArch64.Calls64.as_if_log1p_cr :=
  Spec.arm64 Spec.log1p_holds log1p_mono rfl rfl
    AArch64.Machine64.log1p_cr

theorem asinh_x86 : Spec.asinh.X86 X86.Calls64.as_if_asinh_cr :=
  Spec.x86 Spec.asinh_holds asinh_mono rfl rfl
    X86.Machine64.asinh_cr
theorem asinh_arm64 : Spec.asinh.Arm64 AArch64.Calls64.as_if_asinh_cr :=
  Spec.arm64 Spec.asinh_holds asinh_mono rfl rfl
    AArch64.Machine64.asinh_cr

theorem acosh_x86 : Spec.acosh.X86 X86.Calls64.as_if_acosh_cr :=
  Spec.x86 Spec.acosh_holds acosh_mono rfl rfl
    X86.Machine64.acosh_cr
theorem acosh_arm64 : Spec.acosh.Arm64 AArch64.Calls64.as_if_acosh_cr :=
  Spec.arm64 Spec.acosh_holds acosh_mono rfl rfl
    AArch64.Machine64.acosh_cr

theorem atanh_x86 : Spec.atanh.X86 X86.Calls64.as_if_atanh_cr :=
  Spec.x86 Spec.atanh_holds atanh_mono rfl rfl
    X86.Machine64.atanh_cr
theorem atanh_arm64 : Spec.atanh.Arm64 AArch64.Calls64.as_if_atanh_cr :=
  Spec.arm64 Spec.atanh_holds atanh_mono rfl rfl
    AArch64.Machine64.atanh_cr

theorem atan_x86 : Spec.atan.X86 X86.Calls64.as_if_atan_cr :=
  Spec.x86 Spec.atan_holds atan_mono rfl rfl
    (X86.Machine64.atan places)
theorem atan_arm64 : Spec.atan.Arm64 AArch64.Calls64.as_if_atan_cr :=
  Spec.arm64 Spec.atan_holds atan_mono rfl rfl
    (AArch64.Machine64.atan places)

theorem atanpi_x86 : Spec.atanpi.X86 X86.Calls64.as_if_atanpi_cr :=
  Spec.x86 Spec.atanpi_holds atanpi_mono rfl rfl
    (X86.Machine64.atanpi places)
theorem atanpi_arm64 : Spec.atanpi.Arm64 AArch64.Calls64.as_if_atanpi_cr :=
  Spec.arm64 Spec.atanpi_holds atanpi_mono rfl rfl
    (AArch64.Machine64.atanpi places)

theorem asin_x86 : Spec.asin.X86 X86.Calls64.as_if_asin_cr :=
  Spec.x86 Spec.asin_holds asin_mono rfl rfl
    (X86.Machine64.asin places X86.Machine64.trig_above)
theorem asin_arm64 : Spec.asin.Arm64 AArch64.Calls64.as_if_asin_cr :=
  Spec.arm64 Spec.asin_holds asin_mono rfl rfl
    (AArch64.Machine64.asin places AArch64.Machine64.trig_above)

theorem asinpi_x86 : Spec.asinpi.X86 X86.Calls64.as_if_asinpi_cr :=
  Spec.x86 Spec.asinpi_holds asinpi_mono rfl rfl
    (X86.Machine64.asinpi places X86.Machine64.sinpi_above)
theorem asinpi_arm64 : Spec.asinpi.Arm64 AArch64.Calls64.as_if_asinpi_cr :=
  Spec.arm64 Spec.asinpi_holds asinpi_mono rfl rfl
    (AArch64.Machine64.asinpi places AArch64.Machine64.sinpi_above)

theorem acos_x86 : Spec.acos.X86 X86.Calls64.as_if_acos_cr :=
  Spec.x86 Spec.acos_holds acos_mono rfl rfl
    (X86.Machine64.acos places X86.Machine64.trig_above)
theorem acos_arm64 : Spec.acos.Arm64 AArch64.Calls64.as_if_acos_cr :=
  Spec.arm64 Spec.acos_holds acos_mono rfl rfl
    (AArch64.Machine64.acos places AArch64.Machine64.trig_above)

theorem acospi_x86 : Spec.acospi.X86 X86.Calls64.as_if_acospi_cr :=
  Spec.x86 Spec.acospi_holds acospi_mono rfl rfl
    (X86.Machine64.acospi places X86.Machine64.sinpi_above)
theorem acospi_arm64 : Spec.acospi.Arm64 AArch64.Calls64.as_if_acospi_cr :=
  Spec.arm64 Spec.acospi_holds acospi_mono rfl rfl
    (AArch64.Machine64.acospi places AArch64.Machine64.sinpi_above)

theorem pow_x86 : X86Pair Spec.Pow X86.Calls64.as_if_pow_cr :=
  x86_pair Spec.pow_holds pow_mono rfl rfl
    X86.Machine64.pow_cr
theorem pow_arm64 : Arm64Pair Spec.Pow AArch64.Calls64.as_if_pow_cr :=
  arm64_pair Spec.pow_holds pow_mono rfl rfl
    AArch64.Machine64.pow_cr

theorem powf_x86 : X86Pair32 Spec.Powf X86.Calls64.as_if_powf_cr :=
  fun _ _ _ _ _ l => answers32s powf_mono Spec.powf_holds rfl (fun _ _ h => h) (fun _ _ => rfl)
    (X86.Machine64.powf_cr _ _ _ l)
    rfl rfl
theorem powf_arm64 : Arm64Pair32 Spec.Powf AArch64.Calls64.as_if_powf_cr :=
  fun _ _ _ _ _ l => answers32s powf_mono Spec.powf_holds rfl (fun _ _ h => h) (fun _ _ => rfl)
    (AArch64.Machine64.powf_cr _ _ _ l)
    rfl rfl

theorem atan2_x86 : X86Pair Spec.Atan2 X86.Calls64.as_if_atan2_cr :=
  x86_pair Spec.atan2_holds atan2_mono rfl rfl
    (X86.Machine64.atan2 places)
theorem atan2_arm64 : Arm64Pair Spec.Atan2 AArch64.Calls64.as_if_atan2_cr :=
  arm64_pair Spec.atan2_holds atan2_mono rfl rfl
    (AArch64.Machine64.atan2 places)

theorem atan2f_x86 : X86Pair32 Spec.Atan2f X86.Calls64.as_if_atan2f_cr :=
  fun _ _ _ _ _ l => answers32s atan2f_mono Spec.atan2f_holds rfl (fun _ _ h => h) (fun _ _ => rfl)
    (X86.Machine64.atan2f places _ _ _ l)
    rfl rfl
theorem atan2f_arm64 : Arm64Pair32 Spec.Atan2f AArch64.Calls64.as_if_atan2f_cr :=
  fun _ _ _ _ _ l => answers32s atan2f_mono Spec.atan2f_holds rfl (fun _ _ h => h) (fun _ _ => rfl)
    (AArch64.Machine64.atan2f places _ _ _ l)
    rfl rfl

end AsIfReal.Machine
