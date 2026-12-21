; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-prob -verify-each -S %s | FileCheck %s

declare float @as_if_sigmoid_derivf_cr(float) nounwind willreturn readnone
declare float @as_if_tanh_derivf_cr(float) nounwind willreturn readnone
declare float @as_if_coshm1f_cr(float) nounwind willreturn readnone
declare float @as_if_lorentz_gammaf_cr(float) nounwind willreturn readnone

; CHECK-LABEL: define i1 @sigd_gt_01(
; CHECK-NOT: call float @as_if_sigmoid_derivf_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @sigd_gt_01(float %x) {
  %y = call float @as_if_sigmoid_derivf_cr(float %x)
  %c = fcmp ogt float %y, 1.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @sigd_gt_quarter_false(
; CHECK-NOT: call float @as_if_sigmoid_derivf_cr
; CHECK: ret i1 false
define i1 @sigd_gt_quarter_false(float %x) {
  %y = call float @as_if_sigmoid_derivf_cr(float %x)
  %c = fcmp ogt float %y, 2.500000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @tanhd_gt_half(
; CHECK-NOT: call float @as_if_tanh_derivf_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @tanhd_gt_half(float %x) {
  %y = call float @as_if_tanh_derivf_cr(float %x)
  %c = fcmp ogt float %y, 5.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @coshm1_lt_one(
; CHECK-NOT: call float @as_if_coshm1f_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @coshm1_lt_one(float %x) {
  %y = call float @as_if_coshm1f_cr(float %x)
  %c = fcmp olt float %y, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @lorentz_gt_two(
; CHECK-NOT: call float @as_if_lorentz_gammaf_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp oge float
; CHECK: fcmp ole float {{.*}}, 1.000000e+00
define i1 @lorentz_gt_two(float %x) {
  %y = call float @as_if_lorentz_gammaf_cr(float %x)
  %c = fcmp ogt float %y, 2.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @lorentz_lt_one_false(
; CHECK-NOT: call float @as_if_lorentz_gammaf_cr
; CHECK: ret i1 false
define i1 @lorentz_lt_one_false(float %x) {
  %y = call float @as_if_lorentz_gammaf_cr(float %x)
  %c = fcmp olt float %y, 1.000000e+00
  ret i1 %c
}

; Refusal control 1: fast-math flags on fcmp must be refused
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK: call float @as_if_lorentz_gammaf_cr
define i1 @refuse_fast(float %x) {
  %y = call float @as_if_lorentz_gammaf_cr(float %x)
  %c = fcmp fast ogt float %y, 2.000000e+00
  ret i1 %c
}

; Refusal control 2: errno-observable call (no readnone) must be refused
declare float @lorentz_gammaf(float)
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @lorentz_gammaf
define i1 @refuse_errno(float %x) {
  %y = call float @lorentz_gammaf(float %x)
  %c = fcmp ogt float %y, 2.000000e+00
  ret i1 %c
}
