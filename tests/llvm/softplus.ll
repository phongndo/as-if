; FileCheck & Refusal Controls for `as-if-softplus` (`llvm/Softplus.h`)
declare float @softplusf(float) #0
declare float @logsigmoidf(float) #0
declare float @as_if_softplusf_cr(float) #0
declare float @as_if_logsigmoidf_cr(float) #0
declare float @softplusf_errno(float)

; CHECK-LABEL: define i1 @softplus_gt_one(
; CHECK-NOT:   call float @softplusf
; CHECK:       fcmp ogt float %asif.input,
define i1 @softplus_gt_one(float %x) {
  %y = call float @softplusf(float %x)
  %r = fcmp ogt float %y, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @softplus_lt_zero_impossible(
; CHECK-NOT:   call float @softplusf
; CHECK:       ret i1 false
define i1 @softplus_lt_zero_impossible(float %x) {
  %y = call float @softplusf(float %x)
  %r = fcmp olt float %y, 0.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @softplus_eq_zero_plateau(
; CHECK-NOT:   call float @as_if_softplusf_cr
; CHECK:       fcmp ole float %asif.input,
define i1 @softplus_eq_zero_plateau(float %x) {
  %y = call float @as_if_softplusf_cr(float %x)
  %r = fcmp oeq float %y, 0.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @logsig_lt_neg1(
; CHECK-NOT:   call float @logsigmoidf
; CHECK:       fcmp ole float %asif.input,
define i1 @logsig_lt_neg1(float %x) {
  %y = call float @logsigmoidf(float %x)
  %r = fcmp olt float %y, -1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @logsig_gt_zero_impossible(
; CHECK-NOT:   call float @as_if_logsigmoidf_cr
; CHECK:       ret i1 false
define i1 @logsig_gt_zero_impossible(float %x) {
  %y = call float @as_if_logsigmoidf_cr(float %x)
  %r = fcmp ogt float %y, 0.000000e+00
  ret i1 %r
}

; Refusal control 1: fast-math flag
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK:       call float @softplusf
define i1 @refuse_fast(float %x) {
  %y = call float @softplusf(float %x)
  %r = fcmp fast ogt float %y, 1.000000e+00
  ret i1 %r
}

; Refusal control 2: errno-writing call
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK:       call float @softplusf_errno
define i1 @refuse_errno(float %x) {
  %y = call float @softplusf_errno(float %x)
  %r = fcmp ogt float %y, 1.000000e+00
  ret i1 %r
}

attributes #0 = { nounwind memory(none) willreturn }
