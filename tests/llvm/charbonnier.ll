; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-charbonnier -verify-each -S %s | FileCheck %s

declare float @as_if_rsqrt1pf_cr(float) nounwind willreturn readnone
declare float @as_if_sqrt1pm1f_cr(float) nounwind willreturn readnone
declare float @as_if_hypot1f_cr(float) nounwind willreturn readnone

; CHECK-LABEL: define i1 @rsqrt1p_gt_half(
; CHECK-NOT: call float @as_if_rsqrt1pf_cr
; CHECK: fcmp ole float %asif.input,
; CHECK: fcmp oge float %asif.input, -1.000000e+00
define i1 @rsqrt1p_gt_half(float %x) {
  %y = call float @as_if_rsqrt1pf_cr(float %x)
  %c = fcmp ogt float %y, 5.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @rsqrt1p_lt_zero_false(
; CHECK-NOT: call float @as_if_rsqrt1pf_cr
; CHECK: ret i1 false
define i1 @rsqrt1p_lt_zero_false(float %x) {
  %y = call float @as_if_rsqrt1pf_cr(float %x)
  %c = fcmp olt float %y, 0.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @sqrt1pm1_lt_one(
; CHECK-NOT: call float @as_if_sqrt1pm1f_cr
; CHECK: fcmp ole float %asif.input,
; CHECK: fcmp oge float %asif.input, -1.000000e+00
define i1 @sqrt1pm1_lt_one(float %x) {
  %y = call float @as_if_sqrt1pm1f_cr(float %x)
  %c = fcmp olt float %y, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @hypot1_lt_two(
; CHECK-NOT: call float @as_if_hypot1f_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @hypot1_lt_two(float %x) {
  %y = call float @as_if_hypot1f_cr(float %x)
  %c = fcmp olt float %y, 2.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @hypot1_lt_one_false(
; CHECK-NOT: call float @as_if_hypot1f_cr
; CHECK: ret i1 false
define i1 @hypot1_lt_one_false(float %x) {
  %y = call float @as_if_hypot1f_cr(float %x)
  %c = fcmp olt float %y, 1.000000e+00
  ret i1 %c
}

; Refusal control 1: fast-math flags on fcmp MUST be refused
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK: call float @as_if_hypot1f_cr
define i1 @refuse_fast(float %x) {
  %y = call float @as_if_hypot1f_cr(float %x)
  %c = fcmp fast olt float %y, 2.000000e+00
  ret i1 %c
}

; Refusal control 2: errno-observable call (no readnone) MUST be refused
declare float @hypot1f(float)
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @hypot1f
define i1 @refuse_errno(float %x) {
  %y = call float @hypot1f(float %x)
  %c = fcmp olt float %y, 2.000000e+00
  ret i1 %c
}
