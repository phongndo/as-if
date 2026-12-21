; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-cardinal -verify-each -S %s | FileCheck %s

declare float @as_if_log1p_div_xf_cr(float) nounwind willreturn readnone
declare float @as_if_tanh_over_xf_cr(float) nounwind willreturn readnone
declare float @as_if_atan_over_xf_cr(float) nounwind willreturn readnone
declare float @as_if_sinh_over_xf_cr(float) nounwind willreturn readnone

; CHECK-LABEL: define i1 @l1px_gt_half(
; CHECK-NOT: call float @as_if_log1p_div_xf_cr
; CHECK: fcmp ole float %asif.input,
; CHECK: fcmp oge float %asif.input, -1.000000e+00
define i1 @l1px_gt_half(float %x) {
  %y = call float @as_if_log1p_div_xf_cr(float %x)
  %c = fcmp ogt float %y, 5.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @tanhx_gt_half(
; CHECK-NOT: call float @as_if_tanh_over_xf_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @tanhx_gt_half(float %x) {
  %y = call float @as_if_tanh_over_xf_cr(float %x)
  %c = fcmp ogt float %y, 5.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @tanhx_gt_one_false(
; CHECK-NOT: call float @as_if_tanh_over_xf_cr
; CHECK: ret i1 false
define i1 @tanhx_gt_one_false(float %x) {
  %y = call float @as_if_tanh_over_xf_cr(float %x)
  %c = fcmp ogt float %y, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @atanx_gt_half(
; CHECK-NOT: call float @as_if_atan_over_xf_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @atanx_gt_half(float %x) {
  %y = call float @as_if_atan_over_xf_cr(float %x)
  %c = fcmp ogt float %y, 5.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @sinhx_lt_two(
; CHECK-NOT: call float @as_if_sinh_over_xf_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @sinhx_lt_two(float %x) {
  %y = call float @as_if_sinh_over_xf_cr(float %x)
  %c = fcmp olt float %y, 2.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @sinhx_lt_one_false(
; CHECK-NOT: call float @as_if_sinh_over_xf_cr
; CHECK: ret i1 false
define i1 @sinhx_lt_one_false(float %x) {
  %y = call float @as_if_sinh_over_xf_cr(float %x)
  %c = fcmp olt float %y, 1.000000e+00
  ret i1 %c
}

; Refusal control 1: fast-math flags on fcmp must be refused
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK: call float @as_if_tanh_over_xf_cr
define i1 @refuse_fast(float %x) {
  %y = call float @as_if_tanh_over_xf_cr(float %x)
  %c = fcmp fast ogt float %y, 5.000000e-01
  ret i1 %c
}

; Refusal control 2: errno-observable call (no readnone) must be refused
declare float @tanh_over_xf(float)
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @tanh_over_xf
define i1 @refuse_errno(float %x) {
  %y = call float @tanh_over_xf(float %x)
  %c = fcmp ogt float %y, 5.000000e-01
  ret i1 %c
}
