; FileCheck & Refusal Controls for `as-if-erfinv` (`llvm/ErfInv.h`)
declare float @erfinvf(float) #0
declare float @normcdfinvf(float) #0
declare float @ndtrif(float) #0
declare float @as_if_erfinvf_cr(float) #0
declare float @as_if_normcdfinvf_cr(float) #0
declare float @erfinvf_errno(float)

; CHECK-LABEL: define i1 @erfinv_gt_one(
; CHECK-NOT:   call float @erfinvf
; CHECK:       fcmp oge float %x,
; CHECK:       fcmp ole float %x, 1.000000e+00
define i1 @erfinv_gt_one(float %x) {
  %y = call float @erfinvf(float %x)
  %r = fcmp ogt float %y, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @erfinv_eq_pinf(
; CHECK-NOT:   call float @erfinvf
; CHECK:       fcmp oeq float %x, 1.000000e+00
define i1 @erfinv_eq_pinf(float %x) {
  %y = call float @erfinvf(float %x)
  %r = fcmp oeq float %y, 0x7FF0000000000000
  ret i1 %r
}

; CHECK-LABEL: define i1 @ndtri_lt_neg2(
; CHECK-NOT:   call float @normcdfinvf
; CHECK:       fcmp oge float %p, 0.000000e+00
; CHECK:       fcmp ole float %p,
define i1 @ndtri_lt_neg2(float %p) {
  %y = call float @normcdfinvf(float %p)
  %r = fcmp olt float %y, -2.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @ndtri_alias_gt_196(
; CHECK-NOT:   call float @ndtrif
; CHECK:       fcmp oge float %p,
; CHECK:       fcmp ole float %p, 1.000000e+00
define i1 @ndtri_alias_gt_196(float %p) {
  %y = call float @ndtrif(float %p)
  %r = fcmp ogt float %y, 0x3FFF5C28E0000000
  ret i1 %r
}

; Refusal control 1: fast-math flag
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK:       call float @erfinvf
define i1 @refuse_fast(float %x) {
  %y = call float @erfinvf(float %x)
  %r = fcmp fast ogt float %y, 1.000000e+00
  ret i1 %r
}

; Refusal control 2: errno-writing call
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK:       call float @erfinvf_errno
define i1 @refuse_errno(float %x) {
  %y = call float @erfinvf_errno(float %x)
  %r = fcmp ogt float %y, 1.000000e+00
  ret i1 %r
}

attributes #0 = { nounwind memory(none) willreturn }
