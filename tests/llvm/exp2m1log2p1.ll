; FileCheck & Refusal Controls for `as-if-exp2m1-log2p1` (`llvm/Exp2m1Log2p1.h`)
declare float @exp2m1f(float) #0
declare float @log2p1f(float) #0
declare float @as_if_exp2m1f_cr(float) #0
declare float @as_if_log2p1f_cr(float) #0
declare float @exp2m1f_errno(float)

; CHECK-LABEL: define i1 @exp2m1_lt_one(
; CHECK-NOT:   call float @exp2m1f
; CHECK:       fcmp ole float %asif.input,
define i1 @exp2m1_lt_one(float %x) {
  %y = call float @exp2m1f(float %x)
  %r = fcmp olt float %y, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @exp2m1_lt_neg1_impossible(
; CHECK-NOT:   call float @exp2m1f
; CHECK:       ret i1 false
define i1 @exp2m1_lt_neg1_impossible(float %x) {
  %y = call float @exp2m1f(float %x)
  %r = fcmp olt float %y, -1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @exp2m1_eq_neg1_plateau(
; CHECK-NOT:   call float @exp2m1f
; CHECK:       fcmp ole float %asif.input, -2.500000e+01
define i1 @exp2m1_eq_neg1_plateau(float %x) {
  %y = call float @exp2m1f(float %x)
  %r = fcmp oeq float %y, -1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @log2p1_lt_one(
; CHECK-NOT:   call float @log2p1f
; CHECK:       fcmp oge float %asif.input, -1.000000e+00
; CHECK:       fcmp ole float %asif.input,
; CHECK:       and i1
define i1 @log2p1_lt_one(float %x) {
  %y = call float @log2p1f(float %x)
  %r = fcmp olt float %y, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @log2p1_eq_neginf_pole(
; CHECK-NOT:   call float @log2p1f
; CHECK:       fcmp oeq float %asif.input, -1.000000e+00
define i1 @log2p1_eq_neginf_pole(float %x) {
  %y = call float @log2p1f(float %x)
  %r = fcmp oeq float %y, 0xFFF0000000000000
  ret i1 %r
}

; CHECK-LABEL: define i1 @log2p1_cr_gt_zero(
; CHECK-NOT:   call float @as_if_log2p1f_cr
; CHECK:       fcmp oge float %asif.input,
define i1 @log2p1_cr_gt_zero(float %x) {
  %y = call float @as_if_log2p1f_cr(float %x)
  %r = fcmp ogt float %y, 0.000000e+00
  ret i1 %r
}

; Refusal control 1: fast-math flag on fcmp
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK:       call float @exp2m1f
define i1 @refuse_fast(float %x) {
  %y = call float @exp2m1f(float %x)
  %r = fcmp fast olt float %y, 1.000000e+00
  ret i1 %r
}

; Refusal control 2: errno-writing call (no memory(none))
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK:       call float @exp2m1f_errno
define i1 @refuse_errno(float %x) {
  %y = call float @exp2m1f_errno(float %x)
  %r = fcmp olt float %y, 1.000000e+00
  ret i1 %r
}

attributes #0 = { nounwind memory(none) willreturn }
