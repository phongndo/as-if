; Multi-target LLVM 23 codegen verification for As-If passes (as-if-hypot, as-if-cbrt).
; Verifies that IR transformed by build/AsIf.so lowers cleanly via llc to:
;   1. NVIDIA Hopper GPU (nvptx64-nvidia-cuda, sm_90)
;   2. AMD RDNA 3 GPU    (amdgcn-amd-amdhsa, gfx1100)
;   3. ARM64             (aarch64-unknown-linux-gnu)
;   4. RISC-V RV64GCV    (riscv64-unknown-linux-gnu, +d,+v)

declare float @cbrtf(float) #0
declare float @hypotf(float, float) #0
declare float @expf(float) #0
declare float @logf(float) #0
declare float @tanhf(float) #0
declare float @erff(float) #0
declare float @atanf(float) #0
declare float @asinf(float) #0
declare float @acosf(float) #0
declare float @sinhf(float) #0
declare float @coshf(float) #0
declare float @asinhf(float) #0
declare float @atanhf(float) #0
declare float @expm1f(float) #0
declare float @log1pf(float) #0
declare float @exp10f(float) #0
declare float @log10f(float) #0
declare float @acoshf(float) #0
declare float @erfcf(float) #0
declare float @exp2m1f(float) #0
declare float @log2p1f(float) #0
declare float @exp10m1f(float) #0
declare float @log10p1f(float) #0
declare float @asinpif(float) #0
declare float @acospif(float) #0
declare float @atanpif(float) #0
declare float @softplusf(float) #0
declare float @logsigmoidf(float) #0
declare float @normcdff(float) #0
declare float @erfcxf(float) #0
declare float @erfinvf(float) #0
declare float @normcdfinvf(float) #0
declare float @rcbrtf(float) #0
declare float @erfcinvf(float) #0
declare float @lgammaf(float) #0
declare float @cyl_bessel_i0f(float) #0
declare float @cyl_bessel_i1f(float) #0
declare float @cyl_bessel_i0ef(float) #0
declare float @cyl_bessel_k0f(float) #0
declare float @cyl_bessel_k1ef(float) #0
declare float @logitf(float) #0
declare float @log1mexpf(float) #0
declare float @trigammaf(float) #0
declare float @logndtrf(float) #0
declare float @exprelf(float) #0
declare float @logerfcf(float) #0
declare float @lambert_w0f(float) #0
declare float @cloglogf(float) #0
declare float @invcloglogf(float) #0
declare float @softsignf(float) #0
declare float @e1f(float) #0
declare float @e1ef(float) #0
declare float @eluf(float) #0
declare float @seluf(float) #0
declare float @invsoftplusf(float) #0
declare float @exp_neg_sqf(float) #0
declare float @logcoshf(float) #0
declare float @rsqrt1pf(float) #0
declare float @sqrt1pm1f(float) #0
declare float @hypot1f(float) #0
declare float @log1p_div_xf(float) #0
declare float @tanh_over_xf(float) #0
declare float @atan_over_xf(float) #0
declare float @sinh_over_xf(float) #0
declare float @sigmoid_derivf(float) #0
declare float @tanh_derivf(float) #0
declare float @coshm1f(float) #0
declare float @lorentz_gammaf(float) #0
declare float @norm_pdf_f(float) #0
declare float @log_norm_pdf_f(float) #0
declare float @cauchy_cdff(float) #0
declare float @cauchy_pdff(float) #0
declare float @log_cauchy_pdff(float) #0
declare float @laplace_cdff(float) #0
declare float @gumbel_cdff(float) #0
declare float @sechf(float) #0
declare float @llvm.fabs.f32(float) #0

; sigmoid(x) > 0.8f  -->  single exact ordered comparison (zero expf/fdiv/fadd!)
define i1 @sigmoid_gt_08(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) sigmoid_gt_08
; NVPTX-NOT:   expf
; NVPTX:       setp.gt.f32
;
; AMDGCN-LABEL: sigmoid_gt_08:
; AMDGCN-NOT:   expf
; AMDGCN:       v_cmp_lt_f32
;
; AARCH64-LABEL: sigmoid_gt_08:
; AARCH64-NOT:   expf
; AARCH64:       fcmp
;
; RISCV-LABEL: sigmoid_gt_08:
; RISCV-NOT:   expf
; RISCV:       flt.s
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %r = fcmp ogt float %s, 0x3FE99999A0000000
  ret i1 %r
}

; tanhf(x) > 0.5f  -->  single exact ordered comparison (zero tanhf!)
define i1 @tanh_gt_half(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) tanh_gt_half
; NVPTX-NOT:   tanhf
; NVPTX:       setp.gt.f32
;
; AMDGCN-LABEL: tanh_gt_half:
; AMDGCN-NOT:   tanhf
; AMDGCN:       v_cmp_lt_f32
;
; AARCH64-LABEL: tanh_gt_half:
; AARCH64-NOT:   tanhf
; AARCH64:       fcmp
;
; RISCV-LABEL: tanh_gt_half:
; RISCV-NOT:   tanhf
; RISCV:       flt.s
  %t = call float @tanhf(float %x)
  %r = fcmp ogt float %t, 5.000000e-01
  ret i1 %r
}

; erff(x) > 0.5f  -->  single exact ordered comparison (zero erff!)
define i1 @erf_gt_half(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) erf_gt_half
; NVPTX-NOT:   erff
; NVPTX:       setp.gt.f32
;
; AMDGCN-LABEL: erf_gt_half:
; AMDGCN-NOT:   erff
; AMDGCN:       v_cmp_lt_f32
;
; AARCH64-LABEL: erf_gt_half:
; AARCH64-NOT:   erff
; AARCH64:       fcmp
;
; RISCV-LABEL: erf_gt_half:
; RISCV-NOT:   erff
; RISCV:       flt.s
  %e = call float @erff(float %x)
  %r = fcmp ogt float %e, 5.000000e-01
  ret i1 %r
}

; expf(x) > 0.5f  -->  single exact ordered comparison (zero expf on every target!)
define i1 @exp_gt_half(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) exp_gt_half
; NVPTX-NOT:   expf
; NVPTX:       setp.gt.f32
;
; AMDGCN-LABEL: exp_gt_half:
; AMDGCN-NOT:   expf
; AMDGCN:       v_cmp_lt_f32
;
; AARCH64-LABEL: exp_gt_half:
; AARCH64-NOT:   expf
; AARCH64:       fcmp
;
; RISCV-LABEL: exp_gt_half:
; RISCV-NOT:   expf
; RISCV:       flt.s
  %e = call float @expf(float %x)
  %r = fcmp ogt float %e, 5.000000e-01
  ret i1 %r
}

; logf(x) > -1.0f  -->  single exact ordered comparison (zero logf, auto-excludes x < 0!)
define i1 @log_gt_neg1(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) log_gt_neg1
; NVPTX-NOT:   logf
; NVPTX:       setp.gt.f32
;
; AMDGCN-LABEL: log_gt_neg1:
; AMDGCN-NOT:   logf
; AMDGCN:       v_cmp_lt_f32
;
; AARCH64-LABEL: log_gt_neg1:
; AARCH64-NOT:   logf
; AARCH64:       fcmp
;
; RISCV-LABEL: log_gt_neg1:
; RISCV-NOT:   logf
; RISCV:       flt.s
  %l = call float @logf(float %x)
  %r = fcmp ogt float %l, -1.000000e+00
  ret i1 %r
}

; cbrtf(x) < 2.0f  -->  single exact ordered comparison (zero libm call on every target!)
define i1 @cbrt_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) cbrt_lt_two
; NVPTX-NOT:   cbrtf
; NVPTX:       setp.le.f32 {{%p[0-9]+}}, {{%r[0-9]+}}, 0f40FFFFFE
;
; AMDGCN-LABEL: cbrt_lt_two:
; AMDGCN-NOT:   cbrtf
; AMDGCN:       v_cmp_ge_f32_e32 vcc_lo, 0x40fffffe
;
; AARCH64-LABEL: cbrt_lt_two:
; AARCH64-NOT:   cbrtf
; AARCH64:       fcmp
;
; RISCV-LABEL: cbrt_lt_two:
; RISCV-NOT:   cbrtf
; RISCV:       fle.s
  %c = call float @cbrtf(float %x)
  %r = fcmp olt float %c, 2.000000e+00
  ret i1 %r
}

; hypotf(x, y) < 1.0f  -->  branchless exact binary64 Sterbenz (zero hypotf, zero sqrt!)
define i1 @hypot_lt_one(float %x, float %y) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) hypot_lt_one
; NVPTX-NOT:   hypotf
; NVPTX-NOT:   sqrt
; NVPTX:       cvt.f64.f32
; NVPTX:       mul.rn.f64
; NVPTX:       sub.rn.f64
;
; AMDGCN-LABEL: hypot_lt_one:
; AMDGCN-NOT:   hypotf
; AMDGCN-NOT:   v_sqrt
; AMDGCN:       v_cvt_f64_f32
; AMDGCN:       v_mul_f64
;
; AARCH64-LABEL: hypot_lt_one:
; AARCH64-NOT:   hypotf
; AARCH64-NOT:   fsqrt
; AARCH64:       fcvt
; AARCH64:       fmul
;
; RISCV-LABEL: hypot_lt_one:
; RISCV-NOT:   hypotf
; RISCV-NOT:   fsqrt
; RISCV:       fcvt.d.s
; RISCV:       fmul.d
  %h = call float @hypotf(float %x, float %y)
  %r = fcmp olt float %h, 1.000000e+00
  ret i1 %r
}

; atanf(x) < 1.0f  -->  single exact ordered comparison (zero atanf on every target!)
define i1 @atan_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) atan_lt_one
; NVPTX-NOT:   atanf
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: atan_lt_one:
; AMDGCN-NOT:   atanf
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: atan_lt_one:
; AARCH64-NOT:   atanf
; AARCH64:       fcmp
;
; RISCV-LABEL: atan_lt_one:
; RISCV-NOT:   atanf
; RISCV:       fle.s
  %a = call float @atanf(float %x)
  %r = fcmp olt float %a, 1.000000e+00
  ret i1 %r
}

; asinf(x) < 1.0f  -->  domain-guarded closed interval [-1.0, k] (zero asinf on every target!)
define i1 @asin_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) asin_lt_one
; NVPTX-NOT:   asinf
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: asin_lt_one:
; AMDGCN-NOT:   asinf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: asin_lt_one:
; AARCH64-NOT:   asinf
; AARCH64:       fcmp
;
; RISCV-LABEL: asin_lt_one:
; RISCV-NOT:   asinf
; RISCV:       fle.s
  %a = call float @asinf(float %x)
  %r = fcmp olt float %a, 1.000000e+00
  ret i1 %r
}

; acosf(x) < 1.0f  -->  antitone domain-guarded closed interval [k, +1.0] (zero acosf on every target!)
define i1 @acos_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) acos_lt_one
; NVPTX-NOT:   acosf
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: acos_lt_one:
; AMDGCN-NOT:   acosf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: acos_lt_one:
; AARCH64-NOT:   acosf
; AARCH64:       fcmp
;
; RISCV-LABEL: acos_lt_one:
; RISCV-NOT:   acosf
; RISCV:       fle.s
  %a = call float @acosf(float %x)
  %r = fcmp olt float %a, 1.000000e+00
  ret i1 %r
}

; sinhf(x) < 2.0f  -->  single exact ordered comparison (zero sinhf on every target!)
define i1 @sinh_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) sinh_lt_two
; NVPTX-NOT:   sinhf
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: sinh_lt_two:
; AMDGCN-NOT:   sinhf
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: sinh_lt_two:
; AARCH64-NOT:   sinhf
; AARCH64:       fcmp
;
; RISCV-LABEL: sinh_lt_two:
; RISCV-NOT:   sinhf
; RISCV:       fle.s
  %a = call float @sinhf(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; coshf(x) < 2.0f  -->  even-unimodal fabs + single compare (zero coshf on every target!)
define i1 @cosh_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) cosh_lt_two
; NVPTX-NOT:   coshf
; NVPTX:       abs.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: cosh_lt_two:
; AMDGCN-NOT:   coshf
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: cosh_lt_two:
; AARCH64-NOT:   coshf
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: cosh_lt_two:
; RISCV-NOT:   coshf
; RISCV:       fabs.s
; RISCV:       fle.s
  %a = call float @coshf(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; asinhf(x) < 2.0f  -->  single exact ordered comparison (zero asinhf on every target!)
define i1 @asinh_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) asinh_lt_two
; NVPTX-NOT:   asinhf
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: asinh_lt_two:
; AMDGCN-NOT:   asinhf
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: asinh_lt_two:
; AARCH64-NOT:   asinhf
; AARCH64:       fcmp
;
; RISCV-LABEL: asinh_lt_two:
; RISCV-NOT:   asinhf
; RISCV:       fle.s
  %a = call float @asinhf(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; atanhf(x) < 2.0f  -->  pole-domain closed interval [-1.0, k] (zero atanhf on every target!)
define i1 @atanh_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) atanh_lt_two
; NVPTX-NOT:   atanhf
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: atanh_lt_two:
; AMDGCN-NOT:   atanhf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: atanh_lt_two:
; AARCH64-NOT:   atanhf
; AARCH64:       fcmp
;
; RISCV-LABEL: atanh_lt_two:
; RISCV-NOT:   atanhf
; RISCV:       fle.s
  %a = call float @atanhf(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; expm1f(x) < 2.0f  -->  single exact ordered comparison (zero expm1f on every target!)
define i1 @expm1_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) expm1_lt_two
; NVPTX-NOT:   expm1f
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: expm1_lt_two:
; AMDGCN-NOT:   expm1f
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: expm1_lt_two:
; AARCH64-NOT:   expm1f
; AARCH64:       fcmp
;
; RISCV-LABEL: expm1_lt_two:
; RISCV-NOT:   expm1f
; RISCV:       fle.s
  %a = call float @expm1f(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; log1pf(x) < 2.0f  -->  shifted-pole closed interval [-1.0, k] (zero log1pf on every target!)
define i1 @log1p_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) log1p_lt_two
; NVPTX-NOT:   log1pf
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: log1p_lt_two:
; AMDGCN-NOT:   log1pf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: log1p_lt_two:
; AARCH64-NOT:   log1pf
; AARCH64:       fcmp
;
; RISCV-LABEL: log1p_lt_two:
; RISCV-NOT:   log1pf
; RISCV:       fle.s
  %a = call float @log1pf(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; exp10f(x) < 100.0f  -->  single exact ordered comparison (zero exp10f on every target!)
define i1 @exp10_lt_100(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) exp10_lt_100
; NVPTX-NOT:   exp10f
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: exp10_lt_100:
; AMDGCN-NOT:   exp10f
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: exp10_lt_100:
; AARCH64-NOT:   exp10f
; AARCH64:       fcmp
;
; RISCV-LABEL: exp10_lt_100:
; RISCV-NOT:   exp10f
; RISCV:       fle.s
  %a = call float @exp10f(float %x)
  %r = fcmp olt float %a, 1.000000e+02
  ret i1 %r
}

; log10f(x) < 2.0f  -->  signed-zero-pole closed interval [0.0, k] (zero log10f on every target!)
define i1 @log10_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) log10_lt_two
; NVPTX-NOT:   log10f
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: log10_lt_two:
; AMDGCN-NOT:   log10f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: log10_lt_two:
; AARCH64-NOT:   log10f
; AARCH64:       fcmp
;
; RISCV-LABEL: log10_lt_two:
; RISCV-NOT:   log10f
; RISCV:       fle.s
  %a = call float @log10f(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; acoshf(x) < 2.0f  -->  lower-bounded closed interval [1.0, k] (zero acoshf on every target!)
define i1 @acosh_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) acosh_lt_two
; NVPTX-NOT:   acoshf
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: acosh_lt_two:
; AMDGCN-NOT:   acoshf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: acosh_lt_two:
; AARCH64-NOT:   acoshf
; AARCH64:       fcmp
;
; RISCV-LABEL: acosh_lt_two:
; RISCV-NOT:   acoshf
; RISCV:       fle.s
  %a = call float @acoshf(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; erfcf(x) < 0.05f  -->  antitone single comparison x >= cut (zero erfcf on every target!)
define i1 @erfc_lt_005(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) erfc_lt_005
; NVPTX-NOT:   erfcf
; NVPTX:       setp.ge.f32
;
; AMDGCN-LABEL: erfc_lt_005:
; AMDGCN-NOT:   erfcf
; AMDGCN:       v_cmp_le_f32
;
; AARCH64-LABEL: erfc_lt_005:
; AARCH64-NOT:   erfcf
; AARCH64:       fcmp
;
; RISCV-LABEL: erfc_lt_005:
; RISCV-NOT:   erfcf
; RISCV:       fle.s
  %a = call float @erfcf(float %x)
  %r = fcmp olt float %a, 0x3FA99999A0000000
  ret i1 %r
}

; exp2m1f(x) < 2.0f  -->  single exact ordered comparison (zero exp2m1f on every target!)
define i1 @exp2m1_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) exp2m1_lt_two
; NVPTX-NOT:   exp2m1f
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: exp2m1_lt_two:
; AMDGCN-NOT:   exp2m1f
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: exp2m1_lt_two:
; AARCH64-NOT:   exp2m1f
; AARCH64:       fcmp
;
; RISCV-LABEL: exp2m1_lt_two:
; RISCV-NOT:   exp2m1f
; RISCV:       fle.s
  %e = call float @exp2m1f(float %x)
  %r = fcmp olt float %e, 2.000000e+00
  ret i1 %r
}

; log2p1f(x) < 2.0f  -->  shifted-pole interval [-1.0f, cut] (zero log2p1f on every target!)
define i1 @log2p1_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) log2p1_lt_two
; NVPTX-NOT:   log2p1f
; NVPTX:       setp.ge.f32
;
; AMDGCN-LABEL: log2p1_lt_two:
; AMDGCN-NOT:   log2p1f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: log2p1_lt_two:
; AARCH64-NOT:   log2p1f
; AARCH64:       fcmp
;
; RISCV-LABEL: log2p1_lt_two:
; RISCV-NOT:   log2p1f
; RISCV:       fle.s
  %l = call float @log2p1f(float %x)
  %r = fcmp olt float %l, 2.000000e+00
  ret i1 %r
}

; exp10m1f(x) < 9.0f  -->  single exact ordered comparison (zero exp10m1f on every target!)
define i1 @exp10m1_lt_nine(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) exp10m1_lt_nine
; NVPTX-NOT:   exp10m1f
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: exp10m1_lt_nine:
; AMDGCN-NOT:   exp10m1f
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: exp10m1_lt_nine:
; AARCH64-NOT:   exp10m1f
; AARCH64:       fcmp
;
; RISCV-LABEL: exp10m1_lt_nine:
; RISCV-NOT:   exp10m1f
; RISCV:       fle.s
  %e = call float @exp10m1f(float %x)
  %r = fcmp olt float %e, 9.000000e+00
  ret i1 %r
}

; log10p1f(x) < 1.0f  -->  shifted-pole interval [-1.0f, cut] (zero log10p1f on every target!)
define i1 @log10p1_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) log10p1_lt_one
; NVPTX-NOT:   log10p1f
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: log10p1_lt_one:
; AMDGCN-NOT:   log10p1f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: log10p1_lt_one:
; AARCH64-NOT:   log10p1f
; AARCH64:       fcmp
;
; RISCV-LABEL: log10p1_lt_one:
; RISCV-NOT:   log10p1f
; RISCV:       fle.s
  %l = call float @log10p1f(float %x)
  %r = fcmp olt float %l, 1.000000e+00
  ret i1 %r
}

; asinpif(x) < 0.25f  -->  closed domain interval [-1.0f, cut] (zero asinpif on every target!)
define i1 @asinpi_lt_quarter(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) asinpi_lt_quarter
; NVPTX-NOT:   asinpif
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: asinpi_lt_quarter:
; AMDGCN-NOT:   asinpif
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: asinpi_lt_quarter:
; AARCH64-NOT:   asinpif
; AARCH64:       fcmp
;
; RISCV-LABEL: asinpi_lt_quarter:
; RISCV-NOT:   asinpif
; RISCV:       fle.s
  %a = call float @asinpif(float %x)
  %r = fcmp olt float %a, 2.500000e-01
  ret i1 %r
}

; acospif(x) < 0.25f  -->  antitone closed interval [cut, +1.0f] (zero acospif on every target!)
define i1 @acospi_lt_quarter(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) acospi_lt_quarter
; NVPTX-NOT:   acospif
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: acospi_lt_quarter:
; AMDGCN-NOT:   acospif
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: acospi_lt_quarter:
; AARCH64-NOT:   acospif
; AARCH64:       fcmp
;
; RISCV-LABEL: acospi_lt_quarter:
; RISCV-NOT:   acospif
; RISCV:       fle.s
  %a = call float @acospif(float %x)
  %r = fcmp olt float %a, 2.500000e-01
  ret i1 %r
}

; atanpif(x) < 0.25f  -->  single exact ordered comparison (zero atanpif on every target!)
define i1 @atanpi_lt_quarter(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) atanpi_lt_quarter
; NVPTX-NOT:   atanpif
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: atanpi_lt_quarter:
; AMDGCN-NOT:   atanpif
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: atanpi_lt_quarter:
; AARCH64-NOT:   atanpif
; AARCH64:       fcmp
;
; RISCV-LABEL: atanpi_lt_quarter:
; RISCV-NOT:   atanpif
; RISCV:       fle.s
  %a = call float @atanpif(float %x)
  %r = fcmp olt float %a, 2.500000e-01
  ret i1 %r
}

; softplusf(x) > 1.0f  -->  single exact ordered comparison (zero softplusf on every target!)
define i1 @softplus_gt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) softplus_gt_one
; NVPTX-NOT:   softplusf
; NVPTX:       setp.gt.f32
;
; AMDGCN-LABEL: softplus_gt_one:
; AMDGCN-NOT:   softplusf
; AMDGCN:       v_cmp_lt_f32
;
; AARCH64-LABEL: softplus_gt_one:
; AARCH64-NOT:   softplusf
; AARCH64:       fcmp
;
; RISCV-LABEL: softplus_gt_one:
; RISCV-NOT:   softplusf
; RISCV:       flt.s
  %s = call float @softplusf(float %x)
  %r = fcmp ogt float %s, 1.000000e+00
  ret i1 %r
}

; logsigmoidf(x) < -1.0f  -->  single exact ordered comparison (zero logsigmoidf on every target!)
define i1 @logsig_lt_neg1(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) logsig_lt_neg1
; NVPTX-NOT:   logsigmoidf
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: logsig_lt_neg1:
; AMDGCN-NOT:   logsigmoidf
; AMDGCN:       v_cmp_ge_f32
;
; AARCH64-LABEL: logsig_lt_neg1:
; AARCH64-NOT:   logsigmoidf
; AARCH64:       fcmp
;
; RISCV-LABEL: logsig_lt_neg1:
; RISCV-NOT:   logsigmoidf
; RISCV:       fle.s
  %s = call float @logsigmoidf(float %x)
  %r = fcmp olt float %s, -1.000000e+00
  ret i1 %r
}

; normcdff(x) > 0.95f  -->  single exact ordered comparison (zero normcdff on every target!)
define i1 @normcdf_gt_095(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) normcdf_gt_095
; NVPTX-NOT:   normcdff
; NVPTX:       setp.gt.f32
;
; AMDGCN-LABEL: normcdf_gt_095:
; AMDGCN-NOT:   normcdff
; AMDGCN:       v_cmp_lt_f32
;
; AARCH64-LABEL: normcdf_gt_095:
; AARCH64-NOT:   normcdff
; AARCH64:       fcmp
;
; RISCV-LABEL: normcdf_gt_095:
; RISCV-NOT:   normcdff
; RISCV:       flt.s
  %p = call float @normcdff(float %x)
  %r = fcmp ogt float %p, 0x3fee666660000000
  ret i1 %r
}

; erfcxf(x) < 0.5f  -->  antitone direction-reversed single compare (zero erfcxf on every target!)
define i1 @erfcx_lt_half(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) erfcx_lt_half
; NVPTX-NOT:   erfcxf
; NVPTX:       setp.ge.f32
;
; AMDGCN-LABEL: erfcx_lt_half:
; AMDGCN-NOT:   erfcxf
; AMDGCN:       v_cmp_le_f32
;
; AARCH64-LABEL: erfcx_lt_half:
; AARCH64-NOT:   erfcxf
; AARCH64:       fcmp
;
; RISCV-LABEL: erfcx_lt_half:
; RISCV-NOT:   erfcxf
; RISCV:       fle.s
  %e = call float @erfcxf(float %x)
  %r = fcmp olt float %e, 5.000000e-01
  ret i1 %r
}

; erfinvf(x) > 1.0f  -->  domain-guarded closed interval [k, +1.0] (zero erfinvf on every target!)
define i1 @erfinv_gt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) erfinv_gt_one
; NVPTX-NOT:   erfinvf
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: erfinv_gt_one:
; AMDGCN-NOT:   erfinvf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: erfinv_gt_one:
; AARCH64-NOT:   erfinvf
; AARCH64:       fcmp
;
; RISCV-LABEL: erfinv_gt_one:
; RISCV-NOT:   erfinvf
; RISCV:       fle.s
  %e = call float @erfinvf(float %x)
  %r = fcmp ogt float %e, 1.000000e+00
  ret i1 %r
}

; normcdfinvf(p) < -2.0f  -->  domain-guarded closed interval [0.0, k] (zero normcdfinvf on every target!)
define i1 @ndtri_lt_neg2(float %p) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) ndtri_lt_neg2
; NVPTX-NOT:   normcdfinvf
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: ndtri_lt_neg2:
; AMDGCN-NOT:   normcdfinvf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: ndtri_lt_neg2:
; AARCH64-NOT:   normcdfinvf
; AARCH64:       fcmp
;
; RISCV-LABEL: ndtri_lt_neg2:
; RISCV-NOT:   normcdfinvf
; RISCV:       fle.s
  %z = call float @normcdfinvf(float %p)
  %r = fcmp olt float %z, -2.000000e+00
  ret i1 %r
}

; rcbrtf(x) < 1.0f  -->  two-branch signed-zero-exact bit-range compare (zero rcbrtf on every target!)
define i1 @rcbrt_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) rcbrt_lt_one
; NVPTX-NOT:   rcbrtf
; NVPTX:       setp.
;
; AMDGCN-LABEL: rcbrt_lt_one:
; AMDGCN-NOT:   rcbrtf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: rcbrt_lt_one:
; AARCH64-NOT:   rcbrtf
; AARCH64:       cmp
;
; RISCV-LABEL: rcbrt_lt_one:
; RISCV-NOT:   rcbrtf
; RISCV:       sltu
  %v = call float @rcbrtf(float %x)
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; erfcinvf(x) > 1.0f  -->  domain-guarded closed interval [0.0, k] (zero erfcinvf on every target!)
define i1 @erfcinv_gt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) erfcinv_gt_one
; NVPTX-NOT:   erfcinvf
; NVPTX:       setp.ge.f32
; NVPTX:       setp.le.f32
;
; AMDGCN-LABEL: erfcinv_gt_one:
; AMDGCN-NOT:   erfcinvf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: erfcinv_gt_one:
; AARCH64-NOT:   erfcinvf
; AARCH64:       fcmp
;
; RISCV-LABEL: erfcinv_gt_one:
; RISCV-NOT:   erfcinvf
; RISCV:       fle.s
  %v = call float @erfcinvf(float %x)
  %r = fcmp ogt float %v, 1.000000e+00
  ret i1 %r
}

; lgammaf(|x|) < 2.0f  -->  unimodal single bit-range check (zero lgammaf/fabsf on every target!)
define i1 @lgamma_abs_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) lgamma_abs_lt_two
; NVPTX-NOT:   lgammaf
; NVPTX:       setp.
;
; AMDGCN-LABEL: lgamma_abs_lt_two:
; AMDGCN-NOT:   lgammaf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: lgamma_abs_lt_two:
; AARCH64-NOT:   lgammaf
; AARCH64:       cmp
;
; RISCV-LABEL: lgamma_abs_lt_two:
; RISCV-NOT:   lgammaf
; RISCV:       sltu
  %a = call float @llvm.fabs.f32(float %x)
  %v = call float @lgammaf(float %a)
  %r = fcmp olt float %v, 2.000000e+00
  ret i1 %r
}

; cyl_bessel_i0f(x) < 2.0f  -->  even monotone bit-range check (zero cyl_bessel_i0f on every target!)
define i1 @besseli_i0_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) besseli_i0_lt_two
; NVPTX-NOT:   cyl_bessel_i0f
; NVPTX:       setp.
;
; AMDGCN-LABEL: besseli_i0_lt_two:
; AMDGCN-NOT:   cyl_bessel_i0f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: besseli_i0_lt_two:
; AARCH64-NOT:   cyl_bessel_i0f
; AARCH64:       cmp
;
; RISCV-LABEL: besseli_i0_lt_two:
; RISCV-NOT:   cyl_bessel_i0f
; RISCV:       sltu
  %v = call float @cyl_bessel_i0f(float %x)
  %r = fcmp olt float %v, 2.000000e+00
  ret i1 %r
}

; cyl_bessel_i0ef(x) < 0.5f  -->  even antitone bit-range check (zero cyl_bessel_i0ef on every target!)
define i1 @besseli_i0e_lt_half(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) besseli_i0e_lt_half
; NVPTX-NOT:   cyl_bessel_i0ef
; NVPTX:       setp.
;
; AMDGCN-LABEL: besseli_i0e_lt_half:
; AMDGCN-NOT:   cyl_bessel_i0ef
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: besseli_i0e_lt_half:
; AARCH64-NOT:   cyl_bessel_i0ef
; AARCH64:       cmp
;
; RISCV-LABEL: besseli_i0e_lt_half:
; RISCV-NOT:   cyl_bessel_i0ef
; RISCV:       sltu
  %v = call float @cyl_bessel_i0ef(float %x)
  %r = fcmp olt float %v, 5.000000e-01
  ret i1 %r
}

; cyl_bessel_k0f(x) < 1.0f  -->  antitone positive-domain bit-range check (zero cyl_bessel_k0f!)
define i1 @besselk_k0_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) besselk_k0_lt_one
; NVPTX-NOT:   cyl_bessel_k0f
; NVPTX:       setp.
;
; AMDGCN-LABEL: besselk_k0_lt_one:
; AMDGCN-NOT:   cyl_bessel_k0f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: besselk_k0_lt_one:
; AARCH64-NOT:   cyl_bessel_k0f
; AARCH64:       cmp
;
; RISCV-LABEL: besselk_k0_lt_one:
; RISCV-NOT:   cyl_bessel_k0f
; RISCV:       sltu
  %v = call float @cyl_bessel_k0f(float %x)
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; cyl_bessel_k1ef(x) < 1.0f  -->  antitone positive-domain bit-range check (zero cyl_bessel_k1ef!)
define i1 @besselk_k1e_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) besselk_k1e_lt_one
; NVPTX-NOT:   cyl_bessel_k1ef
; NVPTX:       setp.
;
; AMDGCN-LABEL: besselk_k1e_lt_one:
; AMDGCN-NOT:   cyl_bessel_k1ef
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: besselk_k1e_lt_one:
; AARCH64-NOT:   cyl_bessel_k1ef
; AARCH64:       cmp
;
; RISCV-LABEL: besselk_k1e_lt_one:
; RISCV-NOT:   cyl_bessel_k1ef
; RISCV:       sltu
  %v = call float @cyl_bessel_k1ef(float %x)
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; logitf(x) < 0.0f  -->  monotone [0, 1] domain bit-range check (zero logitf!)
define i1 @logit_lt_zero(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) logit_lt_zero
; NVPTX-NOT:   logitf
; NVPTX:       setp.
;
; AMDGCN-LABEL: logit_lt_zero:
; AMDGCN-NOT:   logitf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: logit_lt_zero:
; AARCH64-NOT:   logitf
; AARCH64:       cmp
;
; RISCV-LABEL: logit_lt_zero:
; RISCV-NOT:   logitf
; RISCV:       sltiu
  %v = call float @logitf(float %x)
  %r = fcmp olt float %v, 0.000000e+00
  ret i1 %r
}

; log1mexpf(x) < -1.0f  -->  monotone [0, +Inf] domain bit-range check (zero log1mexpf!)
define i1 @log1mexp_lt_m1(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) log1mexp_lt_m1
; NVPTX-NOT:   log1mexpf
; NVPTX:       setp.
;
; AMDGCN-LABEL: log1mexp_lt_m1:
; AMDGCN-NOT:   log1mexpf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: log1mexp_lt_m1:
; AARCH64-NOT:   log1mexpf
; AARCH64:       cmp
;
; RISCV-LABEL: log1mexp_lt_m1:
; RISCV-NOT:   log1mexpf
; RISCV:       sltu
  %v = call float @log1mexpf(float %x)
  %r = fcmp olt float %v, -1.000000e+00
  ret i1 %r
}

; trigammaf(x) < 1.0f  -->  single positive-domain tail bit-range check (zero trigammaf!)
define i1 @trigamma_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) trigamma_lt_one
; NVPTX-NOT:   trigammaf
; NVPTX:       setp.
;
; AMDGCN-LABEL: trigamma_lt_one:
; AMDGCN-NOT:   trigammaf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: trigamma_lt_one:
; AARCH64-NOT:   trigammaf
; AARCH64:       cmp
;
; RISCV-LABEL: trigamma_lt_one:
; RISCV-NOT:   trigammaf
; RISCV:       sltu
  %v = call float @trigammaf(float %x)
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; logndtrf(x) < -1.0f  -->  global monotone bit-range check (zero logndtrf!)
define i1 @logndtr_lt_m1(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) logndtr_lt_m1
; NVPTX-NOT:   logndtrf
; NVPTX:       setp.
;
; AMDGCN-LABEL: logndtr_lt_m1:
; AMDGCN-NOT:   logndtrf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: logndtr_lt_m1:
; AARCH64-NOT:   logndtrf
; AARCH64:       cmp
;
; RISCV-LABEL: logndtr_lt_m1:
; RISCV-NOT:   logndtrf
; RISCV:       sltu
  %v = call float @logndtrf(float %x)
  %r = fcmp olt float %v, -1.000000e+00
  ret i1 %r
}

; lambert_w0f(x) < 1.0f  -->  domain-bounded bit-range check (zero lambert_w0f!)
define i1 @lambertw_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) lambertw_lt_one
; NVPTX-NOT:   lambert_w0f
; NVPTX:       setp.
;
; AMDGCN-LABEL: lambertw_lt_one:
; AMDGCN-NOT:   lambert_w0f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: lambertw_lt_one:
; AARCH64-NOT:   lambert_w0f
; AARCH64:       cmp
;
; RISCV-LABEL: lambertw_lt_one:
; RISCV-NOT:   lambert_w0f
; RISCV:       sltu
  %v = call float @lambert_w0f(float %x)
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; cloglogf(x) < 0.0f  -->  unit-domain bit-range check (zero cloglogf!)
define i1 @cloglog_lt_zero(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) cloglog_lt_zero
; NVPTX-NOT:   cloglogf
; NVPTX:       setp.
;
; AMDGCN-LABEL: cloglog_lt_zero:
; AMDGCN-NOT:   cloglogf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: cloglog_lt_zero:
; AARCH64-NOT:   cloglogf
; AARCH64:       cmp
;
; RISCV-LABEL: cloglog_lt_zero:
; RISCV-NOT:   cloglogf
; RISCV:       sltu
  %v = call float @cloglogf(float %x)
  %r = fcmp olt float %v, 0.000000e+00
  ret i1 %r
}

; e1f(x) < 1.0f  -->  positive-domain antitone tail check (zero e1f!)
define i1 @e1_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) e1_lt_one
; NVPTX-NOT:   e1f
; NVPTX:       setp.
;
; AMDGCN-LABEL: e1_lt_one:
; AMDGCN-NOT:   e1f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: e1_lt_one:
; AARCH64-NOT:   e1f
; AARCH64:       cmp
;
; RISCV-LABEL: e1_lt_one:
; RISCV-NOT:   e1f
; RISCV:       sltu
  %v = call float @e1f(float %x)
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; seluf(x) > 1.0f  -->  global monotone preimage compare (zero seluf!)
define i1 @selu_gt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) selu_gt_one
; NVPTX-NOT:   seluf
; NVPTX:       setp.
;
; AMDGCN-LABEL: selu_gt_one:
; AMDGCN-NOT:   seluf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: selu_gt_one:
; AARCH64-NOT:   seluf
; AARCH64:       cmp
;
; RISCV-LABEL: selu_gt_one:
; RISCV-NOT:   seluf
; RISCV:       sltu
  %v = call float @seluf(float %x)
  %r = fcmp ogt float %v, 1.000000e+00
  ret i1 %r
}

; exp_neg_sqf(x) > 0.5f  -->  even fabs + single compare (zero exp_neg_sqf!)
define i1 @exp_neg_sq_gt_half(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) exp_neg_sq_gt_half
; NVPTX-NOT:   exp_neg_sqf
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: exp_neg_sq_gt_half:
; AMDGCN-NOT:   exp_neg_sqf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: exp_neg_sq_gt_half:
; AARCH64-NOT:   exp_neg_sqf
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: exp_neg_sq_gt_half:
; RISCV-NOT:   exp_neg_sqf
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @exp_neg_sqf(float %x)
  %r = fcmp ogt float %v, 5.000000e-01
  ret i1 %r
}

; logcoshf(x) < 1.0f  -->  even fabs + single compare (zero logcoshf!)
define i1 @logcosh_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) logcosh_lt_one
; NVPTX-NOT:   logcoshf
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: logcosh_lt_one:
; AMDGCN-NOT:   logcoshf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: logcosh_lt_one:
; AARCH64-NOT:   logcoshf
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: logcosh_lt_one:
; RISCV-NOT:   logcoshf
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @logcoshf(float %x)
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; rsqrt1pf(x) > 0.5f  -->  domain-guarded [-1, k] compare (zero rsqrt1pf!)
define i1 @rsqrt1p_gt_half(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) rsqrt1p_gt_half
; NVPTX-NOT:   rsqrt1pf
; NVPTX:       setp.
;
; AMDGCN-LABEL: rsqrt1p_gt_half:
; AMDGCN-NOT:   rsqrt1pf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: rsqrt1p_gt_half:
; AARCH64-NOT:   rsqrt1pf
; AARCH64:       fcmp
;
; RISCV-LABEL: rsqrt1p_gt_half:
; RISCV-NOT:   rsqrt1pf
; RISCV:       fle.s
  %v = call float @rsqrt1pf(float %x)
  %r = fcmp ogt float %v, 5.000000e-01
  ret i1 %r
}

; hypot1f(x) < 2.0f  -->  even fabs + single compare (zero hypot1f!)
define i1 @hypot1_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) hypot1_lt_two
; NVPTX-NOT:   hypot1f
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: hypot1_lt_two:
; AMDGCN-NOT:   hypot1f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: hypot1_lt_two:
; AARCH64-NOT:   hypot1f
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: hypot1_lt_two:
; RISCV-NOT:   hypot1f
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @hypot1f(float %x)
  %r = fcmp olt float %v, 2.000000e+00
  ret i1 %r
}

; tanh_over_xf(x) > 0.5f  -->  even fabs + single compare (zero tanh_over_xf!)
define i1 @tanh_over_x_gt_half(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) tanh_over_x_gt_half
; NVPTX-NOT:   tanh_over_xf
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: tanh_over_x_gt_half:
; AMDGCN-NOT:   tanh_over_xf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: tanh_over_x_gt_half:
; AARCH64-NOT:   tanh_over_xf
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: tanh_over_x_gt_half:
; RISCV-NOT:   tanh_over_xf
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @tanh_over_xf(float %x)
  %r = fcmp ogt float %v, 5.000000e-01
  ret i1 %r
}

; sinh_over_xf(x) < 2.0f  -->  even fabs + single compare (zero sinh_over_xf!)
define i1 @sinh_over_x_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) sinh_over_x_lt_two
; NVPTX-NOT:   sinh_over_xf
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: sinh_over_x_lt_two:
; AMDGCN-NOT:   sinh_over_xf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: sinh_over_x_lt_two:
; AARCH64-NOT:   sinh_over_xf
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: sinh_over_x_lt_two:
; RISCV-NOT:   sinh_over_xf
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @sinh_over_xf(float %x)
  %r = fcmp olt float %v, 2.000000e+00
  ret i1 %r
}

; sigmoid_derivf(x) > 0.1f  -->  even fabs + single compare (zero sigmoid_derivf!)
define i1 @sigmoid_deriv_gt_01(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) sigmoid_deriv_gt_01
; NVPTX-NOT:   sigmoid_derivf
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: sigmoid_deriv_gt_01:
; AMDGCN-NOT:   sigmoid_derivf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: sigmoid_deriv_gt_01:
; AARCH64-NOT:   sigmoid_derivf
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: sigmoid_deriv_gt_01:
; RISCV-NOT:   sigmoid_derivf
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @sigmoid_derivf(float %x)
  %r = fcmp ogt float %v, 1.000000e-01
  ret i1 %r
}

; tanh_derivf(x) > 0.5f  -->  even fabs + single compare (zero tanh_derivf!)
define i1 @tanh_deriv_gt_half(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) tanh_deriv_gt_half
; NVPTX-NOT:   tanh_derivf
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: tanh_deriv_gt_half:
; AMDGCN-NOT:   tanh_derivf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: tanh_deriv_gt_half:
; AARCH64-NOT:   tanh_derivf
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: tanh_deriv_gt_half:
; RISCV-NOT:   tanh_derivf
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @tanh_derivf(float %x)
  %r = fcmp ogt float %v, 5.000000e-01
  ret i1 %r
}

; coshm1f(x) < 1.0f  -->  even fabs + single compare (zero coshm1f!)
define i1 @coshm1_lt_one(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) coshm1_lt_one
; NVPTX-NOT:   coshm1f
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: coshm1_lt_one:
; AMDGCN-NOT:   coshm1f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: coshm1_lt_one:
; AARCH64-NOT:   coshm1f
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: coshm1_lt_one:
; RISCV-NOT:   coshm1f
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @coshm1f(float %x)
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; lorentz_gammaf(x) > 2.0f  -->  domain-guarded even fabs interval (zero lorentz_gammaf!)
define i1 @lorentz_gamma_gt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) lorentz_gamma_gt_two
; NVPTX-NOT:   lorentz_gammaf
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: lorentz_gamma_gt_two:
; AMDGCN-NOT:   lorentz_gammaf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: lorentz_gamma_gt_two:
; AARCH64-NOT:   lorentz_gammaf
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: lorentz_gamma_gt_two:
; RISCV-NOT:   lorentz_gammaf
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @lorentz_gammaf(float %x)
  %r = fcmp ogt float %v, 2.000000e+00
  ret i1 %r
}

; norm_pdf_f(x) > 0.1f  -->  even fabs + single compare (zero norm_pdf_f!)
define i1 @norm_pdf_gt_01(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) norm_pdf_gt_01
; NVPTX-NOT:   norm_pdf_f
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: norm_pdf_gt_01:
; AMDGCN-NOT:   norm_pdf_f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: norm_pdf_gt_01:
; AARCH64-NOT:   norm_pdf_f
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: norm_pdf_gt_01:
; RISCV-NOT:   norm_pdf_f
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @norm_pdf_f(float %x)
  %r = fcmp ogt float %v, 1.000000e-01
  ret i1 %r
}

; log_norm_pdf_f(x) > -2.0f  -->  even fabs + single compare (zero log_norm_pdf_f!)
define i1 @log_norm_pdf_gt_neg2(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) log_norm_pdf_gt_neg2
; NVPTX-NOT:   log_norm_pdf_f
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: log_norm_pdf_gt_neg2:
; AMDGCN-NOT:   log_norm_pdf_f
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: log_norm_pdf_gt_neg2:
; AARCH64-NOT:   log_norm_pdf_f
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: log_norm_pdf_gt_neg2:
; RISCV-NOT:   log_norm_pdf_f
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @log_norm_pdf_f(float %x)
  %r = fcmp ogt float %v, -2.000000e+00
  ret i1 %r
}

; cauchy_cdff(x) < 0.75f  -->  single ordered compare (zero cauchy_cdff!)
define i1 @cauchy_cdf_lt_075(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) cauchy_cdf_lt_075
; NVPTX-NOT:   cauchy_cdff
; NVPTX:       setp.
;
; AMDGCN-LABEL: cauchy_cdf_lt_075:
; AMDGCN-NOT:   cauchy_cdff
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: cauchy_cdf_lt_075:
; AARCH64-NOT:   cauchy_cdff
; AARCH64:       fcmp
;
; RISCV-LABEL: cauchy_cdf_lt_075:
; RISCV-NOT:   cauchy_cdff
; RISCV:       fle.s
  %v = call float @cauchy_cdff(float %x)
  %r = fcmp olt float %v, 7.500000e-01
  ret i1 %r
}

; cauchy_pdff(x) > 0.1f  -->  even fabs + single compare (zero cauchy_pdff!)
define i1 @cauchy_pdf_gt_01(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) cauchy_pdf_gt_01
; NVPTX-NOT:   cauchy_pdff
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: cauchy_pdf_gt_01:
; AMDGCN-NOT:   cauchy_pdff
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: cauchy_pdf_gt_01:
; AARCH64-NOT:   cauchy_pdff
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: cauchy_pdf_gt_01:
; RISCV-NOT:   cauchy_pdff
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @cauchy_pdff(float %x)
  %r = fcmp ogt float %v, 1.000000e-01
  ret i1 %r
}

; log_cauchy_pdff(x) > -2.0f  -->  even fabs + single compare (zero log_cauchy_pdff!)
define i1 @log_cauchy_pdf_gt_neg2(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) log_cauchy_pdf_gt_neg2
; NVPTX-NOT:   log_cauchy_pdff
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: log_cauchy_pdf_gt_neg2:
; AMDGCN-NOT:   log_cauchy_pdff
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: log_cauchy_pdf_gt_neg2:
; AARCH64-NOT:   log_cauchy_pdff
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: log_cauchy_pdf_gt_neg2:
; RISCV-NOT:   log_cauchy_pdff
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @log_cauchy_pdff(float %x)
  %r = fcmp ogt float %v, -2.000000e+00
  ret i1 %r
}

; laplace_cdff(x) < 0.75f  -->  single ordered compare (zero laplace_cdff!)
define i1 @laplace_cdf_lt_075(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) laplace_cdf_lt_075
; NVPTX-NOT:   laplace_cdff
; NVPTX:       setp.
;
; AMDGCN-LABEL: laplace_cdf_lt_075:
; AMDGCN-NOT:   laplace_cdff
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: laplace_cdf_lt_075:
; AARCH64-NOT:   laplace_cdff
; AARCH64:       fcmp
;
; RISCV-LABEL: laplace_cdf_lt_075:
; RISCV-NOT:   laplace_cdff
; RISCV:       fle.s
  %v = call float @laplace_cdff(float %x)
  %r = fcmp olt float %v, 7.500000e-01
  ret i1 %r
}

; gumbel_cdff(x) > 0.5f  -->  single ordered compare (zero gumbel_cdff!)
define i1 @gumbel_cdf_gt_05(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) gumbel_cdf_gt_05
; NVPTX-NOT:   gumbel_cdff
; NVPTX:       setp.
;
; AMDGCN-LABEL: gumbel_cdf_gt_05:
; AMDGCN-NOT:   gumbel_cdff
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: gumbel_cdf_gt_05:
; AARCH64-NOT:   gumbel_cdff
; AARCH64:       fcmp
;
; RISCV-LABEL: gumbel_cdf_gt_05:
; RISCV-NOT:   gumbel_cdff
; RISCV:       fle.s
  %v = call float @gumbel_cdff(float %x)
  %r = fcmp ogt float %v, 5.000000e-01
  ret i1 %r
}

; sechf(x) > 0.5f  -->  even fabs + single compare (zero sechf!)
define i1 @sech_gt_05(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) sech_gt_05
; NVPTX-NOT:   sechf
; NVPTX:       abs.f32
; NVPTX:       setp.
;
; AMDGCN-LABEL: sech_gt_05:
; AMDGCN-NOT:   sechf
; AMDGCN:       v_cmp_
;
; AARCH64-LABEL: sech_gt_05:
; AARCH64-NOT:   sechf
; AARCH64:       fabs
; AARCH64:       fcmp
;
; RISCV-LABEL: sech_gt_05:
; RISCV-NOT:   sechf
; RISCV:       fabs.s
; RISCV:       fle.s
  %v = call float @sechf(float %x)
  %r = fcmp ogt float %v, 5.000000e-01
  ret i1 %r
}

attributes #0 = { nounwind readnone willreturn }
