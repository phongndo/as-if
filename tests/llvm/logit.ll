; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-logit -verify-each -S %s | FileCheck %s

declare float @logitf(float)
declare float @log1mexpf(float)
attributes #0 = { memory(none) nounwind willreturn }

; CHECK-LABEL: define i1 @logit_lt_zero(
; CHECK-NOT: call float @logitf
; CHECK: ret i1
define i1 @logit_lt_zero(float %x) {
  %v = call float @logitf(float %x) #0
  %c = fcmp olt float %v, 0.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @logit_gt_two(
; CHECK-NOT: call float @logitf
; CHECK: ret i1
define i1 @logit_gt_two(float %x) {
  %v = call float @logitf(float %x) #0
  %c = fcmp ogt float %v, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @log1mexp_lt_m1(
; CHECK-NOT: call float @log1mexpf
; CHECK: ret i1
define i1 @log1mexp_lt_m1(float %x) {
  %v = call float @log1mexpf(float %x) #0
  %c = fcmp olt float %v, -1.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @log1mexp_gt_zero_false(
; CHECK-NOT: call float @log1mexpf
; CHECK: ret i1 false
define i1 @log1mexp_gt_zero_false(float %x) {
  %v = call float @log1mexpf(float %x) #0
  %c = fcmp ogt float %v, 0.0
  ret i1 %c
}

; Refusal control 1: fast-math flag on comparison
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK: call float @logitf
; CHECK: fcmp fast olt
define i1 @refuse_fast(float %x) {
  %v = call float @logitf(float %x) #0
  %c = fcmp fast olt float %v, 0.0
  ret i1 %c
}

; Refusal control 2: call without memory(none) (errno possible)
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @logitf
define i1 @refuse_errno(float %x) {
  %v = call float @logitf(float %x)
  %c = fcmp olt float %v, 0.0
  ret i1 %c
}
