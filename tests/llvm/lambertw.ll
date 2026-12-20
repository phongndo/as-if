; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-lambertw -verify-each -S %s | FileCheck %s

declare float @lambert_w0f(float)
declare float @cloglogf(float)
declare float @invcloglogf(float)
declare float @softsignf(float)
attributes #0 = { memory(none) nounwind willreturn }

; CHECK-LABEL: define i1 @lambertw_lt_one(
; CHECK-NOT: call float @lambert_w0f
; CHECK: ret i1
define i1 @lambertw_lt_one(float %x) {
  %v = call float @lambert_w0f(float %x) #0
  %c = fcmp olt float %v, 1.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @lambertw_lt_m1_false(
; CHECK-NOT: call float @lambert_w0f
; CHECK: ret i1 false
define i1 @lambertw_lt_m1_false(float %x) {
  %v = call float @lambert_w0f(float %x) #0
  %c = fcmp olt float %v, -1.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @cloglog_lt_zero(
; CHECK-NOT: call float @cloglogf
; CHECK: ret i1
define i1 @cloglog_lt_zero(float %x) {
  %v = call float @cloglogf(float %x) #0
  %c = fcmp olt float %v, 0.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @invcloglog_gt_half(
; CHECK-NOT: call float @invcloglogf
; CHECK: ret i1
define i1 @invcloglog_gt_half(float %x) {
  %v = call float @invcloglogf(float %x) #0
  %c = fcmp ogt float %v, 0.5
  ret i1 %c
}

; CHECK-LABEL: define i1 @invcloglog_gt_one_false(
; CHECK-NOT: call float @invcloglogf
; CHECK: ret i1 false
define i1 @invcloglog_gt_one_false(float %x) {
  %v = call float @invcloglogf(float %x) #0
  %c = fcmp ogt float %v, 1.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @softsign_lt_half(
; CHECK-NOT: call float @softsignf
; CHECK: ret i1
define i1 @softsign_lt_half(float %x) {
  %v = call float @softsignf(float %x) #0
  %c = fcmp olt float %v, 0.5
  ret i1 %c
}

; CHECK-LABEL: define i1 @softsign_lt_m1_false(
; CHECK-NOT: call float @softsignf
; CHECK: ret i1 false
define i1 @softsign_lt_m1_false(float %x) {
  %v = call float @softsignf(float %x) #0
  %c = fcmp olt float %v, -1.0
  ret i1 %c
}

; Refusal control 1: fast-math flag
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK: call float @lambert_w0f
define i1 @refuse_fast(float %x) {
  %v = call float @lambert_w0f(float %x) #0
  %c = fcmp fast olt float %v, 1.0
  ret i1 %c
}

; Refusal control 2: call without memory(none)
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @cloglogf
define i1 @refuse_errno(float %x) {
  %v = call float @cloglogf(float %x)
  %c = fcmp olt float %v, 0.0
  ret i1 %c
}
