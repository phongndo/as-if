; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-gaussian -verify-each -S %s | FileCheck %s

declare float @as_if_invsoftplusf_cr(float) nounwind willreturn readnone
declare float @as_if_exp_neg_sqf_cr(float) nounwind willreturn readnone
declare float @as_if_logcoshf_cr(float) nounwind willreturn readnone
declare float @invsoftplusf_errno(float)

; CHECK-LABEL: define i1 @isp_lt_0(
; CHECK-NOT: call float @as_if_invsoftplusf_cr
; CHECK: fcmp ole float %asif.input,
; CHECK: fcmp oge float %asif.input, 0.000000e+00
define i1 @isp_lt_0(float %x) {
  %y = call float @as_if_invsoftplusf_cr(float %x)
  %c = fcmp olt float %y, 0.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @ens_gt_half(
; CHECK-NOT: call float @as_if_exp_neg_sqf_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @ens_gt_half(float %x) {
  %y = call float @as_if_exp_neg_sqf_cr(float %x)
  %c = fcmp ogt float %y, 5.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @ens_gt_one_false(
; CHECK-NOT: call float @as_if_exp_neg_sqf_cr
; CHECK: ret i1 false
define i1 @ens_gt_one_false(float %x) {
  %y = call float @as_if_exp_neg_sqf_cr(float %x)
  %c = fcmp ogt float %y, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @ens_lt_zero_false(
; CHECK-NOT: call float @as_if_exp_neg_sqf_cr
; CHECK: ret i1 false
define i1 @ens_lt_zero_false(float %x) {
  %y = call float @as_if_exp_neg_sqf_cr(float %x)
  %c = fcmp olt float %y, 0.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @lc_lt_one(
; CHECK-NOT: call float @as_if_logcoshf_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @lc_lt_one(float %x) {
  %y = call float @as_if_logcoshf_cr(float %x)
  %c = fcmp olt float %y, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @lc_lt_zero_false(
; CHECK-NOT: call float @as_if_logcoshf_cr
; CHECK: ret i1 false
define i1 @lc_lt_zero_false(float %x) {
  %y = call float @as_if_logcoshf_cr(float %x)
  %c = fcmp olt float %y, 0.000000e+00
  ret i1 %c
}

; Refusal control 1: fast-math flags on fcmp must be refused
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK: call float @as_if_exp_neg_sqf_cr
define i1 @refuse_fast(float %x) {
  %y = call float @as_if_exp_neg_sqf_cr(float %x)
  %c = fcmp fast ogt float %y, 5.000000e-01
  ret i1 %c
}

; Refusal control 2: errno-observable call (no readnone) must be refused
declare float @exp_neg_sqf(float)
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @exp_neg_sqf
define i1 @refuse_errno(float %x) {
  %y = call float @exp_neg_sqf(float %x)
  %c = fcmp ogt float %y, 5.000000e-01
  ret i1 %c
}
