; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-expint -verify-each -S %s | FileCheck %s

declare float @e1f(float)
declare float @e1ef(float)
declare float @eluf(float)
declare float @seluf(float)
attributes #0 = { memory(none) nounwind willreturn }

; CHECK-LABEL: define i1 @e1_lt_one(
; CHECK-NOT: call float @e1f
; CHECK: ret i1
define i1 @e1_lt_one(float %x) {
  %v = call float @e1f(float %x) #0
  %c = fcmp olt float %v, 1.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @e1_lt_zero_false(
; CHECK-NOT: call float @e1f
; CHECK: ret i1 false
define i1 @e1_lt_zero_false(float %x) {
  %v = call float @e1f(float %x) #0
  %c = fcmp olt float %v, 0.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @e1e_gt_half(
; CHECK-NOT: call float @e1ef
; CHECK: ret i1
define i1 @e1e_gt_half(float %x) {
  %v = call float @e1ef(float %x) #0
  %c = fcmp ogt float %v, 0.5
  ret i1 %c
}

; CHECK-LABEL: define i1 @elu_lt_m1_false(
; CHECK-NOT: call float @eluf
; CHECK: ret i1 false
define i1 @elu_lt_m1_false(float %x) {
  %v = call float @eluf(float %x) #0
  %c = fcmp olt float %v, -1.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @elu_gt_m05(
; CHECK-NOT: call float @eluf
; CHECK: ret i1
define i1 @elu_gt_m05(float %x) {
  %v = call float @eluf(float %x) #0
  %c = fcmp ogt float %v, -0.5
  ret i1 %c
}

; CHECK-LABEL: define i1 @selu_lt_m2_false(
; CHECK-NOT: call float @seluf
; CHECK: ret i1 false
define i1 @selu_lt_m2_false(float %x) {
  %v = call float @seluf(float %x) #0
  %c = fcmp olt float %v, -2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @selu_gt_one(
; CHECK-NOT: call float @seluf
; CHECK: ret i1
define i1 @selu_gt_one(float %x) {
  %v = call float @seluf(float %x) #0
  %c = fcmp ogt float %v, 1.0
  ret i1 %c
}

; Refusal control 1: fast-math flag
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK: call float @e1f
define i1 @refuse_fast(float %x) {
  %v = call float @e1f(float %x) #0
  %c = fcmp fast olt float %v, 1.0
  ret i1 %c
}

; Refusal control 2: call without memory(none)
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @seluf
define i1 @refuse_errno(float %x) {
  %v = call float @seluf(float %x)
  %c = fcmp ogt float %v, 1.0
  ret i1 %c
}
