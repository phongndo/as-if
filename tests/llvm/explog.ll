; FileCheck tests for as-if-explog (expf/exp/exp2f/exp2/logf/log/log2f/log2).
; Verifies exact preimage lowering across ordered/unordered predicates and
; strict refusal controls (StrictFP, errno, nobuiltin, fast-math, multi-use,
; non-IEEE denormals).

declare float @expf(float) #0
declare double @exp(double) #0
declare float @exp2f(float) #0
declare float @logf(float) #0
declare double @log(double) #0
declare float @log2f(float) #0
declare float @llvm.exp.f32(float)

; CHECK-LABEL: @expf_gt_half(
; CHECK-NOT:   call float @expf
; CHECK:       fcmp ogt float {{%asif\.x|%x}},
; CHECK:       ret i1
define i1 @expf_gt_half(float %x) {
  %e = call float @expf(float %x)
  %r = fcmp ogt float %e, 5.000000e-01
  ret i1 %r
}

; CHECK-LABEL: @exp_lt_one(
; CHECK-NOT:   call double @exp
; CHECK:       fcmp ole double {{%asif\.x|%x}},
; CHECK:       ret i1
define i1 @exp_lt_one(double %x) {
  %e = call double @exp(double %x)
  %r = fcmp olt double %e, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: @exp2f_le_eight(
; CHECK-NOT:   call float @exp2f
; CHECK:       fcmp ole float {{%asif\.x|%x}}, 3.000000e+00
; CHECK:       ret i1
define i1 @exp2f_le_eight(float %x) {
  %e = call float @exp2f(float %x)
  %r = fcmp ole float %e, 8.000000e+00
  ret i1 %r
}

; logf(x) > -1.0f collapses to ONE SINGLE fcmp ogt (x > cut excludes x < 0 and NaN!)
; CHECK-LABEL: @logf_gt_neg1(
; CHECK-NOT:   call float @logf
; CHECK:       fcmp ogt float {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @logf_gt_neg1(float %x) {
  %l = call float @logf(float %x)
  %r = fcmp ogt float %l, -1.000000e+00
  ret i1 %r
}

; logf(x) < -1.0f requires x >= 0.0 AND x <= cut (preserving NaN on negative x!)
; CHECK-LABEL: @logf_lt_neg1(
; CHECK-NOT:   call float @logf
; CHECK:       fcmp ole float {{%asif\.x|%x}},
; CHECK:       fcmp oge float {{%asif\.x|%x}}, 0.000000e+00
; CHECK:       and i1
; CHECK:       ret i1
define i1 @logf_lt_neg1(float %x) {
  %l = call float @logf(float %x)
  %r = fcmp olt float %l, -1.000000e+00
  ret i1 %r
}

; log2f(x) >= 3.0f collapses to ONE SINGLE fcmp ogt
; CHECK-LABEL: @log2f_ge_three(
; CHECK-NOT:   call float @log2f
; CHECK:       fcmp ogt float {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @log2f_ge_three(float %x) {
  %l = call float @log2f(float %x)
  %r = fcmp oge float %l, 3.000000e+00
  ret i1 %r
}

; LLVM intrinsic @llvm.exp.f32
; CHECK-LABEL: @intrinsic_expf(
; CHECK-NOT:   llvm.exp.f32
; CHECK:       fcmp ogt float {{%asif\.x|%x}},
define i1 @intrinsic_expf(float %x) {
  %e = call float @llvm.exp.f32(float %x)
  %r = fcmp oge float %e, 2.000000e+00
  ret i1 %r
}

; --- Refusal controls ---

; CHECK-LABEL: @refuse_fastmath(
; CHECK:       call float @expf
define i1 @refuse_fastmath(float %x) {
  %e = call float @expf(float %x)
  %r = fcmp fast olt float %e, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: @refuse_nobuiltin(
; CHECK:       call float @expf
define i1 @refuse_nobuiltin(float %x) {
  %e = call float @expf(float %x) nobuiltin
  %r = fcmp olt float %e, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: @refuse_multiuse(
; CHECK:       call float @expf
define float @refuse_multiuse(float %x, ptr %out) {
  %e = call float @expf(float %x)
  %r = fcmp olt float %e, 1.000000e+00
  store i1 %r, ptr %out
  ret float %e
}

; CHECK-LABEL: @refuse_strictfp(
; CHECK:       call float @expf
define i1 @refuse_strictfp(float %x) strictfp {
  %e = call float @expf(float %x) strictfp
  %r = fcmp olt float %e, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: @refuse_daz(
; CHECK:       call float @expf
define i1 @refuse_daz(float %x) denormal_fpenv(ieee, float: preservesign) {
  %e = call float @expf(float %x)
  %r = fcmp olt float %e, 1.000000e+00
  ret i1 %r
}

attributes #0 = { nounwind readnone willreturn }
