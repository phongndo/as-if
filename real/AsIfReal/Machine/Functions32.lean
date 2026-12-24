import AsIf.AArch64.Math32.Coshf
import AsIf.AArch64.Math32.Df
import AsIf.AArch64.Math32.Exp10f
import AsIf.AArch64.Math32.Exp2DfCore
import AsIf.AArch64.Math32.Exp2f
import AsIf.AArch64.Math32.ExpDfScaled
import AsIf.AArch64.Math32.ExpNegSqf
import AsIf.AArch64.Math32.Expf
import AsIf.AArch64.Math32.Expm1f
import AsIf.AArch64.Math32.Hypot1f
import AsIf.AArch64.Math32.LogNormPdfF
import AsIf.AArch64.Math32.LorentzGammaf
import AsIf.AArch64.Math32.McRtoAdd3
import AsIf.AArch64.Math32.McScaleDfPow2
import AsIf.AArch64.Math32.RsqrtDfPos
import AsIf.AArch64.Math32.Sechf
import AsIf.AArch64.Math32.SigmoidDerivf
import AsIf.AArch64.Math32.SqrtDf2
import AsIf.AArch64.Math32.TanhDerivf
import AsIf.AArch64.Math32.TanhOverXf
import AsIf.X86.Math32.Coshf
import AsIf.X86.Math32.Df
import AsIf.X86.Math32.Exp10f
import AsIf.X86.Math32.Exp2DfCore
import AsIf.X86.Math32.Exp2f
import AsIf.X86.Math32.ExpDfScaled
import AsIf.X86.Math32.ExpNegSqf
import AsIf.X86.Math32.Expf
import AsIf.X86.Math32.Expm1f
import AsIf.X86.Math32.Hypot1f
import AsIf.X86.Math32.LogNormPdfF
import AsIf.X86.Math32.LorentzGammaf
import AsIf.X86.Math32.McRtoAdd3
import AsIf.X86.Math32.McScaleDfPow2
import AsIf.X86.Math32.RsqrtDfPos
import AsIf.X86.Math32.Sechf
import AsIf.X86.Math32.SigmoidDerivf
import AsIf.X86.Math32.SqrtDf2
import AsIf.X86.Math32.TanhDerivf
import AsIf.X86.Math32.TanhOverXf
import AsIfReal.Machine.Unary32

/-!
**The functions of the binary32 library, from the bytes to real numbers**, on x86-64 Linux and Apple
silicon. `Unary32.lean` says what `Spec32.X86` and `Spec32.Arm64` assume and prove.

A theorem in `Code32` puts the proof about the bytes of one function together with those about the
functions that it calls.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Machine AsIf.Machine.Math32

namespace Code32.X86

theorem asif_mc_scale_df_pow2 {E Ab} : X64.Fn32 E Ab (C.asif_mc_scale_df_pow2
    Math32.scaleCallX64) :=
  X86.Machine32.asif_mc_scale_df_pow2.fn every_nil

theorem asif_df_add {E Ab} : X64.Fn32 E Ab (C.asif_df_add X86.Calls32.asif_df_add) :=
  X86.Machine32.asif_df_add.fn every_nil

theorem asif_df_add_f {E Ab} : X64.Fn32 E Ab (C.asif_df_add_f X86.Calls32.asif_df_add_f) :=
  X86.Machine32.asif_df_add_f.fn every_nil

theorem asif_df_mul {E Ab} : X64.Fn32 E Ab (C.asif_df_mul X86.Calls32.asif_df_mul) :=
  X86.Machine32.asif_df_mul.fn every_nil

theorem asif_exp_df_scaled_regs {E Ab} : X64.Fn32 E Ab (C.asif_exp_df_scaled_regs
    X86.Calls32.asif_exp_df_scaled_regs) :=
  X86.Machine32.asif_exp_df_scaled_regs.fn (every_cons asif_df_add (every_cons asif_df_add_f
    (every_cons asif_df_mul every_nil)))

theorem as_if_expf_cr {E Ab} : X64.Fn32 E Ab (C.as_if_expf_cr X86.Calls32.as_if_expf_cr) :=
  X86.Machine32.as_if_expf_cr.fn (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_exp_df_scaled_regs every_nil))

theorem asif_df_mul_f {E Ab} : X64.Fn32 E Ab (C.asif_df_mul_f X86.Calls32.asif_df_mul_f) :=
  X86.Machine32.asif_df_mul_f.fn every_nil

theorem asif_exp2_df_core_regs {E Ab} : X64.Fn32 E Ab (C.asif_exp2_df_core_regs
    X86.Calls32.asif_exp2_df_core_regs) :=
  X86.Machine32.asif_exp2_df_core_regs.fn (every_cons asif_df_add (every_cons asif_df_add_f
    (every_cons asif_df_mul (every_cons asif_df_mul_f every_nil))))

theorem as_if_exp2f_cr {E Ab} : X64.Fn32 E Ab (C.as_if_exp2f_cr X86.Calls32.as_if_exp2f_cr) :=
  X86.Machine32.as_if_exp2f_cr.fn (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_exp2_df_core_regs every_nil))

theorem as_if_exp10f_cr {E Ab} : X64.Fn32 E Ab (C.as_if_exp10f_cr X86.Calls32.as_if_exp10f_cr) :=
  X86.Machine32.as_if_exp10f_cr.fn (every_cons asif_df_add (every_cons asif_df_add_f (every_cons
    asif_df_mul (every_cons asif_df_mul_f (every_cons asif_mc_scale_df_pow2 every_nil)))))

theorem asif_mc_rto_add3 {E Ab} : X64.Fn32 E Ab (C.asif_mc_rto_add3 X86.Calls32.asif_mc_rto_add3) :=
  X86.Machine32.asif_mc_rto_add3.fn every_nil

theorem as_if_expm1f_cr {E Ab} : X64.Fn32 E Ab (C.as_if_expm1f_cr X86.Calls32.as_if_expm1f_cr) :=
  X86.Machine32.as_if_expm1f_cr.fn (every_cons asif_df_add (every_cons asif_df_add_f (every_cons
    asif_df_mul (every_cons asif_df_mul_f (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_mc_rto_add3 (every_cons asif_exp_df_scaled_regs every_nil)))))))

theorem asif_df_div {E Ab} : X64.Fn32 E Ab (C.asif_df_div X86.Calls32.asif_df_div) :=
  X86.Machine32.asif_df_div.fn (every_cons asif_df_add (every_cons asif_df_add_f (every_cons
    asif_df_mul_f every_nil)))

theorem as_if_coshf_cr {E Ab} : X64.Fn32 E Ab (C.as_if_coshf_cr X86.Calls32.as_if_coshf_cr) :=
  X86.Machine32.as_if_coshf_cr.fn (every_cons asif_df_add (every_cons asif_df_add_f (every_cons
    asif_df_mul (every_cons asif_df_div (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_mc_rto_add3 (every_cons asif_exp_df_scaled_regs every_nil)))))))

theorem as_if_tanh_over_xf_cr {E Ab} : X64.Fn32 E Ab (C.as_if_tanh_over_xf_cr
    X86.Calls32.as_if_tanh_over_xf_cr) :=
  X86.Machine32.as_if_tanh_over_xf_cr.fn (every_cons asif_df_add (every_cons asif_df_add_f
    (every_cons asif_df_mul (every_cons asif_df_mul_f (every_cons asif_df_div (every_cons
    asif_mc_scale_df_pow2 (every_cons asif_exp_df_scaled_regs every_nil)))))))

theorem as_if_sigmoid_derivf_cr {E Ab} : X64.Fn32 E Ab (C.as_if_sigmoid_derivf_cr
    X86.Calls32.as_if_sigmoid_derivf_cr) :=
  X86.Machine32.as_if_sigmoid_derivf_cr.fn (every_cons asif_df_add_f (every_cons asif_df_mul
    (every_cons asif_df_div (every_cons asif_mc_scale_df_pow2 (every_cons asif_exp_df_scaled_regs
    every_nil)))))

theorem as_if_tanh_derivf_cr {E Ab} : X64.Fn32 E Ab (C.as_if_tanh_derivf_cr
    X86.Calls32.as_if_tanh_derivf_cr) :=
  X86.Machine32.as_if_tanh_derivf_cr.fn (every_cons asif_df_add_f (every_cons asif_df_mul
    (every_cons asif_df_div (every_cons asif_mc_scale_df_pow2 (every_cons asif_exp_df_scaled_regs
    every_nil)))))

theorem as_if_sechf_cr {E Ab} : X64.Fn32 E Ab (C.as_if_sechf_cr X86.Calls32.as_if_sechf_cr) :=
  X86.Machine32.as_if_sechf_cr.fn (every_cons asif_df_add_f (every_cons asif_df_mul (every_cons
    asif_df_div (every_cons asif_mc_scale_df_pow2 (every_cons asif_exp_df_scaled_regs every_nil)))))

theorem as_if_exp_neg_sqf_cr {E Ab} : X64.Fn32 E Ab (C.as_if_exp_neg_sqf_cr
    X86.Calls32.as_if_exp_neg_sqf_cr) :=
  X86.Machine32.as_if_exp_neg_sqf_cr.fn (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_exp_df_scaled_regs every_nil))

theorem asif_sqrt_df2 {E Ab} : X64.Fn32 E Ab (C.asif_sqrt_df2 X86.Calls32.asif_sqrt_df2) :=
  X86.Machine32.asif_sqrt_df2.fn every_nil

theorem as_if_hypot1f_cr {E Ab} : X64.Fn32 E Ab (C.as_if_hypot1f_cr X86.Calls32.as_if_hypot1f_cr) :=
  X86.Machine32.as_if_hypot1f_cr.fn (every_cons asif_df_add_f (every_cons asif_sqrt_df2 every_nil))

theorem asif_rsqrt_df_pos {E Ab} : X64.Fn32 E Ab (C.asif_rsqrt_df_pos
    X86.Calls32.asif_rsqrt_df_pos) :=
  X86.Machine32.asif_rsqrt_df_pos.fn (every_cons asif_df_add (every_cons asif_df_add_f (every_cons
    asif_df_mul every_nil)))

theorem as_if_lorentz_gammaf_cr {E Ab} : X64.Fn32 E Ab (C.as_if_lorentz_gammaf_cr
    X86.Calls32.as_if_lorentz_gammaf_cr) :=
  X86.Machine32.as_if_lorentz_gammaf_cr.fn (every_cons asif_df_mul (every_cons asif_rsqrt_df_pos
    every_nil))

theorem as_if_log_norm_pdf_f_cr {E Ab} : X64.Fn32 E Ab (C.as_if_log_norm_pdf_f_cr
    X86.Calls32.as_if_log_norm_pdf_f_cr) :=
  X86.Machine32.as_if_log_norm_pdf_f_cr.fn (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_mc_rto_add3 every_nil))

end Code32.X86

theorem expf_x86 : Spec32.expf.X86 X86.Calls32.as_if_expf_cr :=
  Spec32.x86 Spec32.expf_holds rfl rfl Code32.X86.as_if_expf_cr

theorem exp2f_x86 : Spec32.exp2f.X86 X86.Calls32.as_if_exp2f_cr :=
  Spec32.x86 Spec32.exp2f_holds rfl rfl Code32.X86.as_if_exp2f_cr

theorem exp10f_x86 : Spec32.exp10f.X86 X86.Calls32.as_if_exp10f_cr :=
  Spec32.x86 Spec32.exp10f_holds rfl rfl Code32.X86.as_if_exp10f_cr

theorem expm1f_x86 : Spec32.expm1f.X86 X86.Calls32.as_if_expm1f_cr :=
  Spec32.x86 Spec32.expm1f_holds rfl rfl Code32.X86.as_if_expm1f_cr

theorem coshf_x86 : Spec32.coshf.X86 X86.Calls32.as_if_coshf_cr :=
  Spec32.x86 Spec32.coshf_holds rfl rfl Code32.X86.as_if_coshf_cr

theorem tanh_over_xf_x86 : Spec32.tanh_over_xf.X86 X86.Calls32.as_if_tanh_over_xf_cr :=
  Spec32.x86 Spec32.tanh_over_xf_holds rfl rfl Code32.X86.as_if_tanh_over_xf_cr

theorem sigmoid_derivf_x86 : Spec32.sigmoid_derivf.X86 X86.Calls32.as_if_sigmoid_derivf_cr :=
  Spec32.x86 Spec32.sigmoid_derivf_holds rfl rfl Code32.X86.as_if_sigmoid_derivf_cr

theorem tanh_derivf_x86 : Spec32.tanh_derivf.X86 X86.Calls32.as_if_tanh_derivf_cr :=
  Spec32.x86 Spec32.tanh_derivf_holds rfl rfl Code32.X86.as_if_tanh_derivf_cr

theorem sechf_x86 : Spec32.sechf.X86 X86.Calls32.as_if_sechf_cr :=
  Spec32.x86 Spec32.sechf_holds rfl rfl Code32.X86.as_if_sechf_cr

theorem exp_neg_sqf_x86 : Spec32.exp_neg_sqf.X86 X86.Calls32.as_if_exp_neg_sqf_cr :=
  Spec32.x86 Spec32.exp_neg_sqf_holds rfl rfl Code32.X86.as_if_exp_neg_sqf_cr

theorem hypot1f_x86 : Spec32.hypot1f.X86 X86.Calls32.as_if_hypot1f_cr :=
  Spec32.x86 Spec32.hypot1f_holds rfl rfl Code32.X86.as_if_hypot1f_cr

theorem lorentz_gammaf_x86 : Spec32.lorentz_gammaf.X86 X86.Calls32.as_if_lorentz_gammaf_cr :=
  Spec32.x86 Spec32.lorentz_gammaf_holds rfl rfl Code32.X86.as_if_lorentz_gammaf_cr

theorem log_norm_pdf_f_x86 : Spec32.log_norm_pdf_f.X86 X86.Calls32.as_if_log_norm_pdf_f_cr :=
  Spec32.x86 Spec32.log_norm_pdf_f_holds rfl rfl Code32.X86.as_if_log_norm_pdf_f_cr

namespace Code32.AArch64

theorem asif_mc_scale_df_pow2 {E Ab} : A64.Fn32 E Ab (C.asif_mc_scale_df_pow2
    Math32.scaleCallA64) :=
  AArch64.Machine32.asif_mc_scale_df_pow2.fn every_nil

theorem asif_df_add {E Ab} : A64.Fn32 E Ab (C.asif_df_add AArch64.Calls32.asif_df_add) :=
  AArch64.Machine32.asif_df_add.fn every_nil

theorem asif_df_add_f {E Ab} : A64.Fn32 E Ab (C.asif_df_add_f AArch64.Calls32.asif_df_add_f) :=
  AArch64.Machine32.asif_df_add_f.fn every_nil

theorem asif_df_mul {E Ab} : A64.Fn32 E Ab (C.asif_df_mul AArch64.Calls32.asif_df_mul) :=
  AArch64.Machine32.asif_df_mul.fn every_nil

theorem asif_exp_df_scaled_regs {E Ab} : A64.Fn32 E Ab (C.asif_exp_df_scaled_regs
    AArch64.Calls32.asif_exp_df_scaled_regs) :=
  AArch64.Machine32.asif_exp_df_scaled_regs.fn (every_cons asif_df_add (every_cons asif_df_add_f
    (every_cons asif_df_mul every_nil)))

theorem as_if_expf_cr {E Ab} : A64.Fn32 E Ab (C.as_if_expf_cr AArch64.Calls32.as_if_expf_cr) :=
  AArch64.Machine32.as_if_expf_cr.fn (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_exp_df_scaled_regs every_nil))

theorem asif_df_mul_f {E Ab} : A64.Fn32 E Ab (C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f) :=
  AArch64.Machine32.asif_df_mul_f.fn every_nil

theorem asif_exp2_df_core_regs {E Ab} : A64.Fn32 E Ab (C.asif_exp2_df_core_regs
    AArch64.Calls32.asif_exp2_df_core_regs) :=
  AArch64.Machine32.asif_exp2_df_core_regs.fn (every_cons asif_df_add (every_cons asif_df_add_f
    (every_cons asif_df_mul (every_cons asif_df_mul_f every_nil))))

theorem as_if_exp2f_cr {E Ab} : A64.Fn32 E Ab (C.as_if_exp2f_cr AArch64.Calls32.as_if_exp2f_cr) :=
  AArch64.Machine32.as_if_exp2f_cr.fn (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_exp2_df_core_regs every_nil))

theorem as_if_exp10f_cr {E Ab} : A64.Fn32 E Ab (C.as_if_exp10f_cr
    AArch64.Calls32.as_if_exp10f_cr) :=
  AArch64.Machine32.as_if_exp10f_cr.fn (every_cons asif_df_add (every_cons asif_df_add_f (every_cons
    asif_df_mul (every_cons asif_df_mul_f (every_cons asif_mc_scale_df_pow2 every_nil)))))

theorem asif_mc_rto_add3 {E Ab} : A64.Fn32 E Ab (C.asif_mc_rto_add3
    AArch64.Calls32.asif_mc_rto_add3) :=
  AArch64.Machine32.asif_mc_rto_add3.fn every_nil

theorem as_if_expm1f_cr {E Ab} : A64.Fn32 E Ab (C.as_if_expm1f_cr
    AArch64.Calls32.as_if_expm1f_cr) :=
  AArch64.Machine32.as_if_expm1f_cr.fn (every_cons asif_df_add (every_cons asif_df_add_f (every_cons
    asif_df_mul (every_cons asif_df_mul_f (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_mc_rto_add3 (every_cons asif_exp_df_scaled_regs every_nil)))))))

theorem asif_df_div {E Ab} : A64.Fn32 E Ab (C.asif_df_div AArch64.Calls32.asif_df_div) :=
  AArch64.Machine32.asif_df_div.fn (every_cons asif_df_add (every_cons asif_df_add_f (every_cons
    asif_df_mul_f every_nil)))

theorem as_if_coshf_cr {E Ab} : A64.Fn32 E Ab (C.as_if_coshf_cr AArch64.Calls32.as_if_coshf_cr) :=
  AArch64.Machine32.as_if_coshf_cr.fn (every_cons asif_df_add (every_cons asif_df_add_f (every_cons
    asif_df_mul (every_cons asif_df_div (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_mc_rto_add3 (every_cons asif_exp_df_scaled_regs every_nil)))))))

theorem as_if_tanh_over_xf_cr {E Ab} : A64.Fn32 E Ab (C.as_if_tanh_over_xf_cr
    AArch64.Calls32.as_if_tanh_over_xf_cr) :=
  AArch64.Machine32.as_if_tanh_over_xf_cr.fn (every_cons asif_df_add (every_cons asif_df_add_f
    (every_cons asif_df_mul (every_cons asif_df_mul_f (every_cons asif_df_div (every_cons
    asif_mc_scale_df_pow2 (every_cons asif_exp_df_scaled_regs every_nil)))))))

theorem as_if_sigmoid_derivf_cr {E Ab} : A64.Fn32 E Ab (C.as_if_sigmoid_derivf_cr
    AArch64.Calls32.as_if_sigmoid_derivf_cr) :=
  AArch64.Machine32.as_if_sigmoid_derivf_cr.fn (every_cons asif_df_add_f (every_cons asif_df_mul
    (every_cons asif_df_div (every_cons asif_mc_scale_df_pow2 (every_cons asif_exp_df_scaled_regs
    every_nil)))))

theorem as_if_tanh_derivf_cr {E Ab} : A64.Fn32 E Ab (C.as_if_tanh_derivf_cr
    AArch64.Calls32.as_if_tanh_derivf_cr) :=
  AArch64.Machine32.as_if_tanh_derivf_cr.fn (every_cons asif_df_add_f (every_cons asif_df_mul
    (every_cons asif_df_div (every_cons asif_mc_scale_df_pow2 (every_cons asif_exp_df_scaled_regs
    every_nil)))))

theorem as_if_sechf_cr {E Ab} : A64.Fn32 E Ab (C.as_if_sechf_cr AArch64.Calls32.as_if_sechf_cr) :=
  AArch64.Machine32.as_if_sechf_cr.fn (every_cons asif_df_add_f (every_cons asif_df_mul (every_cons
    asif_df_div (every_cons asif_mc_scale_df_pow2 (every_cons asif_exp_df_scaled_regs every_nil)))))

theorem as_if_exp_neg_sqf_cr {E Ab} : A64.Fn32 E Ab (C.as_if_exp_neg_sqf_cr
    AArch64.Calls32.as_if_exp_neg_sqf_cr) :=
  AArch64.Machine32.as_if_exp_neg_sqf_cr.fn (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_exp_df_scaled_regs every_nil))

theorem asif_sqrt_df2 {E Ab} : A64.Fn32 E Ab (C.asif_sqrt_df2 AArch64.Calls32.asif_sqrt_df2) :=
  AArch64.Machine32.asif_sqrt_df2.fn every_nil

theorem as_if_hypot1f_cr {E Ab} : A64.Fn32 E Ab (C.as_if_hypot1f_cr
    AArch64.Calls32.as_if_hypot1f_cr) :=
  AArch64.Machine32.as_if_hypot1f_cr.fn (every_cons asif_df_add_f (every_cons asif_sqrt_df2
    every_nil))

theorem asif_rsqrt_df_pos {E Ab} : A64.Fn32 E Ab (C.asif_rsqrt_df_pos
    AArch64.Calls32.asif_rsqrt_df_pos) :=
  AArch64.Machine32.asif_rsqrt_df_pos.fn (every_cons asif_df_add (every_cons asif_df_add_f
    (every_cons asif_df_mul every_nil)))

theorem as_if_lorentz_gammaf_cr {E Ab} : A64.Fn32 E Ab (C.as_if_lorentz_gammaf_cr
    AArch64.Calls32.as_if_lorentz_gammaf_cr) :=
  AArch64.Machine32.as_if_lorentz_gammaf_cr.fn (every_cons asif_df_mul (every_cons asif_rsqrt_df_pos
    every_nil))

theorem as_if_log_norm_pdf_f_cr {E Ab} : A64.Fn32 E Ab (C.as_if_log_norm_pdf_f_cr
    AArch64.Calls32.as_if_log_norm_pdf_f_cr) :=
  AArch64.Machine32.as_if_log_norm_pdf_f_cr.fn (every_cons asif_mc_scale_df_pow2 (every_cons
    asif_mc_rto_add3 every_nil))

end Code32.AArch64

theorem expf_arm64 : Spec32.expf.Arm64 AArch64.Calls32.as_if_expf_cr :=
  Spec32.arm64 Spec32.expf_holds rfl rfl Code32.AArch64.as_if_expf_cr

theorem exp2f_arm64 : Spec32.exp2f.Arm64 AArch64.Calls32.as_if_exp2f_cr :=
  Spec32.arm64 Spec32.exp2f_holds rfl rfl Code32.AArch64.as_if_exp2f_cr

theorem exp10f_arm64 : Spec32.exp10f.Arm64 AArch64.Calls32.as_if_exp10f_cr :=
  Spec32.arm64 Spec32.exp10f_holds rfl rfl Code32.AArch64.as_if_exp10f_cr

theorem expm1f_arm64 : Spec32.expm1f.Arm64 AArch64.Calls32.as_if_expm1f_cr :=
  Spec32.arm64 Spec32.expm1f_holds rfl rfl Code32.AArch64.as_if_expm1f_cr

theorem coshf_arm64 : Spec32.coshf.Arm64 AArch64.Calls32.as_if_coshf_cr :=
  Spec32.arm64 Spec32.coshf_holds rfl rfl Code32.AArch64.as_if_coshf_cr

theorem tanh_over_xf_arm64 : Spec32.tanh_over_xf.Arm64 AArch64.Calls32.as_if_tanh_over_xf_cr :=
  Spec32.arm64 Spec32.tanh_over_xf_holds rfl rfl Code32.AArch64.as_if_tanh_over_xf_cr

theorem sigmoid_derivf_arm64 : Spec32.sigmoid_derivf.Arm64
    AArch64.Calls32.as_if_sigmoid_derivf_cr :=
  Spec32.arm64 Spec32.sigmoid_derivf_holds rfl rfl Code32.AArch64.as_if_sigmoid_derivf_cr

theorem tanh_derivf_arm64 : Spec32.tanh_derivf.Arm64 AArch64.Calls32.as_if_tanh_derivf_cr :=
  Spec32.arm64 Spec32.tanh_derivf_holds rfl rfl Code32.AArch64.as_if_tanh_derivf_cr

theorem sechf_arm64 : Spec32.sechf.Arm64 AArch64.Calls32.as_if_sechf_cr :=
  Spec32.arm64 Spec32.sechf_holds rfl rfl Code32.AArch64.as_if_sechf_cr

theorem exp_neg_sqf_arm64 : Spec32.exp_neg_sqf.Arm64 AArch64.Calls32.as_if_exp_neg_sqf_cr :=
  Spec32.arm64 Spec32.exp_neg_sqf_holds rfl rfl Code32.AArch64.as_if_exp_neg_sqf_cr

theorem hypot1f_arm64 : Spec32.hypot1f.Arm64 AArch64.Calls32.as_if_hypot1f_cr :=
  Spec32.arm64 Spec32.hypot1f_holds rfl rfl Code32.AArch64.as_if_hypot1f_cr

theorem lorentz_gammaf_arm64 : Spec32.lorentz_gammaf.Arm64
    AArch64.Calls32.as_if_lorentz_gammaf_cr :=
  Spec32.arm64 Spec32.lorentz_gammaf_holds rfl rfl Code32.AArch64.as_if_lorentz_gammaf_cr

theorem log_norm_pdf_f_arm64 : Spec32.log_norm_pdf_f.Arm64
    AArch64.Calls32.as_if_log_norm_pdf_f_cr :=
  Spec32.arm64 Spec32.log_norm_pdf_f_holds rfl rfl Code32.AArch64.as_if_log_norm_pdf_f_cr

end AsIfReal.Machine
