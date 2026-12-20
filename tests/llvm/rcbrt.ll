; FileCheck & Refusal Controls for `as-if-rcbrt` (`llvm/Rcbrt.h`)
declare float @rcbrtf(float) #0
declare float @erfcinvf(float) #0
declare float @as_if_rcbrtf_cr(float) #0
declare float @as_if_erfcinvf_cr(float) #0
declare float @rcbrtf_errno(float)

; CHECK-LABEL: define i1 @rcbrt_lt_one(
; CHECK-NOT:   call float @rcbrtf
; CHECK:       bitcast float %asif.input to i32
; CHECK:       icmp ule i32
define i1 @rcbrt_lt_one(float %x) {
  %y = call float @rcbrtf(float %x)
  %r = fcmp olt float %y, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @rcbrt_lt_zero(
; CHECK-NOT:   call float @rcbrtf
; CHECK:       bitcast float %asif.input to i32
define i1 @rcbrt_lt_zero(float %x) {
  %y = call float @rcbrtf(float %x)
  %r = fcmp olt float %y, 0.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @erfcinv_gt_one(
; CHECK-NOT:   call float @erfcinvf
; CHECK:       fcmp oge float %asif.input, 0.000000e+00
; CHECK:       fcmp ole float %asif.input,
define i1 @erfcinv_gt_one(float %x) {
  %y = call float @erfcinvf(float %x)
  %r = fcmp ogt float %y, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @erfcinv_lt_neg1(
; CHECK-NOT:   call float @erfcinvf
; CHECK:       fcmp oge float %asif.input,
; CHECK:       fcmp ole float %asif.input, 2.000000e+00
define i1 @erfcinv_lt_neg1(float %x) {
  %y = call float @erfcinvf(float %x)
  %r = fcmp olt float %y, -1.000000e+00
  ret i1 %r
}

; Refusal control 1: fast-math flag
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK:       call float @rcbrtf
define i1 @refuse_fast(float %x) {
  %y = call float @rcbrtf(float %x)
  %r = fcmp fast olt float %y, 1.000000e+00
  ret i1 %r
}

; Refusal control 2: errno-writing call
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK:       call float @rcbrtf_errno
define i1 @refuse_errno(float %x) {
  %y = call float @rcbrtf_errno(float %x)
  %r = fcmp olt float %y, 1.000000e+00
  ret i1 %r
}

attributes #0 = { nounwind memory(none) willreturn }
