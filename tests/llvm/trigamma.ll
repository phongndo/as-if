; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-trigamma -verify-each -S %s | FileCheck %s

declare float @trigammaf(float)
declare float @logndtrf(float)
declare float @exprelf(float)
declare float @logerfcf(float)
attributes #0 = { memory(none) nounwind willreturn }

; CHECK-LABEL: define i1 @trigamma_lt_one(
; CHECK-NOT: call float @trigammaf
; CHECK: ret i1
define i1 @trigamma_lt_one(float %x) {
  %v = call float @trigammaf(float %x) #0
  %c = fcmp olt float %v, 1.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @logndtr_lt_m1(
; CHECK-NOT: call float @logndtrf
; CHECK: ret i1
define i1 @logndtr_lt_m1(float %x) {
  %v = call float @logndtrf(float %x) #0
  %c = fcmp olt float %v, -1.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @logndtr_gt_zero_false(
; CHECK-NOT: call float @logndtrf
; CHECK: ret i1 false
define i1 @logndtr_gt_zero_false(float %x) {
  %v = call float @logndtrf(float %x) #0
  %c = fcmp ogt float %v, 0.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @exprel_gt_two(
; CHECK-NOT: call float @exprelf
; CHECK: ret i1
define i1 @exprel_gt_two(float %x) {
  %v = call float @exprelf(float %x) #0
  %c = fcmp ogt float %v, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @exprel_lt_zero_false(
; CHECK-NOT: call float @exprelf
; CHECK: ret i1 false
define i1 @exprel_lt_zero_false(float %x) {
  %v = call float @exprelf(float %x) #0
  %c = fcmp olt float %v, 0.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @logerfc_lt_m2(
; CHECK-NOT: call float @logerfcf
; CHECK: ret i1
define i1 @logerfc_lt_m2(float %x) {
  %v = call float @logerfcf(float %x) #0
  %c = fcmp olt float %v, -2.0
  ret i1 %c
}

; Refusal control 1: trigammaf threshold C = 10.0 > 5*pi^2/6 (~8.22) where negative branches cross C!
; CHECK-LABEL: define i1 @refuse_trigamma_high_c(
; CHECK: call float @trigammaf
define i1 @refuse_trigamma_high_c(float %x) {
  %v = call float @trigammaf(float %x) #0
  %c = fcmp olt float %v, 10.0
  ret i1 %c
}

; Refusal control 2: fast-math flag
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK: call float @exprelf
define i1 @refuse_fast(float %x) {
  %v = call float @exprelf(float %x) #0
  %c = fcmp fast ogt float %v, 2.0
  ret i1 %c
}

; Refusal control 3: call without memory(none)
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @logndtrf
define i1 @refuse_errno(float %x) {
  %v = call float @logndtrf(float %x)
  %c = fcmp olt float %v, -1.0
  ret i1 %c
}
