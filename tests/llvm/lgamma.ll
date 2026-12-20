; FileCheck & Refusal Controls for `as-if-lgamma` (`llvm/Lgamma.h`)
declare float @lgammaf(float) #0
declare float @as_if_lgammaf_cr(float) #0
declare float @lgammaf_errno(float)
declare float @llvm.fabs.f32(float) #0
declare float @expf(float) #0

; 1. Unimodal sublevel-set: lgammaf(|x|) < 2.0f -> single unsigned bit-range test!
; CHECK-LABEL: define i1 @lgamma_abs_lt_two(
; CHECK-NOT:   call float @lgammaf
; CHECK-NOT:   call float @llvm.fabs.f32
; CHECK:       bitcast float %asif.input to i32
; CHECK:       and i32 %{{.*}}, 2147483647
; CHECK:       icmp ule i32
define i1 @lgamma_abs_lt_two(float %x) {
  %a = call float @llvm.fabs.f32(float %x)
  %y = call float @lgammaf(float %a)
  %r = fcmp olt float %y, 2.000000e+00
  ret i1 %r
}

; 2. Below global minimum (-0.121486291f): lgammaf(|x|) < -0.5f -> compile-time false!
; CHECK-LABEL: define i1 @lgamma_abs_lt_below_min(
; CHECK-NOT:   call float @lgammaf
; CHECK:       ret i1 false
define i1 @lgamma_abs_lt_below_min(float %x) {
  %a = call float @llvm.fabs.f32(float %x)
  %y = call float @lgammaf(float %a)
  %r = fcmp olt float %y, -5.000000e-01
  ret i1 %r
}

; 3. Known non-negative via squaring: lgammaf(x * x) < 1.0f -> eliminates lgammaf!
; CHECK-LABEL: define i1 @lgamma_sq_lt_one(
; CHECK-NOT:   call float @lgammaf
; CHECK:       fmul float %x, %x
; CHECK:       icmp ule i32
define i1 @lgamma_sq_lt_one(float noundef %x) {
  %sq = fmul float %x, %x
  %y = call float @lgammaf(float %sq)
  %r = fcmp olt float %y, 1.000000e+00
  ret i1 %r
}

; 4. Known non-negative via expf(x): lgammaf(expf(x)) > 5.0f -> two-ray bit-range check!
; CHECK-LABEL: define i1 @lgamma_exp_gt_five(
; CHECK-NOT:   call float @lgammaf
; CHECK:       call float @expf
; CHECK:       or i1
define i1 @lgamma_exp_gt_five(float %x) {
  %e = call float @expf(float %x)
  %y = call float @lgammaf(float %e)
  %r = fcmp ogt float %y, 5.000000e+00
  ret i1 %r
}

; Refusal control 1: unconstrained `float x` may be negative (infinitely many poles/troughs!)
; CHECK-LABEL: define i1 @refuse_unconstrained_neg(
; CHECK:       call float @lgammaf
define i1 @refuse_unconstrained_neg(float %x) {
  %y = call float @lgammaf(float %x)
  %r = fcmp olt float %y, 1.000000e+00
  ret i1 %r
}

; Refusal control 2: fast-math flag
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK:       call float @lgammaf
define i1 @refuse_fast(float %x) {
  %a = call float @llvm.fabs.f32(float %x)
  %y = call float @lgammaf(float %a)
  %r = fcmp fast olt float %y, 2.000000e+00
  ret i1 %r
}

; Refusal control 3: errno-writing call
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK:       call float @lgammaf_errno
define i1 @refuse_errno(float %x) {
  %a = call float @llvm.fabs.f32(float %x)
  %y = call float @lgammaf_errno(float %a)
  %r = fcmp olt float %y, 2.000000e+00
  ret i1 %r
}

attributes #0 = { nounwind memory(none) willreturn }
