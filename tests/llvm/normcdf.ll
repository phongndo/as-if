; FileCheck & Refusal Controls for `as-if-normcdf` (`llvm/NormCdf.h`)
declare float @normcdff(float) #0
declare float @erfcxf(float) #0
declare float @as_if_normcdff_cr(float) #0
declare float @as_if_erfcxf_cr(float) #0
declare float @normcdff_errno(float)

; CHECK-LABEL: define i1 @normcdf_gt_95(
; CHECK-NOT:   call float @normcdff
; CHECK:       fcmp ogt float %asif.input,
define i1 @normcdf_gt_95(float %x) {
  %y = call float @normcdff(float %x)
  %r = fcmp ogt float %y, 0x3FEE666660000000
  ret i1 %r
}

; CHECK-LABEL: define i1 @normcdf_gt_one_impossible(
; CHECK-NOT:   call float @normcdff
; CHECK:       ret i1 false
define i1 @normcdf_gt_one_impossible(float %x) {
  %y = call float @normcdff(float %x)
  %r = fcmp ogt float %y, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @erfcx_lt_half(
; CHECK-NOT:   call float @erfcxf
; CHECK:       fcmp oge float %asif.input,
define i1 @erfcx_lt_half(float %x) {
  %y = call float @erfcxf(float %x)
  %r = fcmp olt float %y, 5.000000e-01
  ret i1 %r
}

; CHECK-LABEL: define i1 @erfcx_lt_zero_impossible(
; CHECK-NOT:   call float @as_if_erfcxf_cr
; CHECK:       ret i1 false
define i1 @erfcx_lt_zero_impossible(float %x) {
  %y = call float @as_if_erfcxf_cr(float %x)
  %r = fcmp olt float %y, 0.000000e+00
  ret i1 %r
}

; Refusal control 1: fast-math flag
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK:       call float @normcdff
define i1 @refuse_fast(float %x) {
  %y = call float @normcdff(float %x)
  %r = fcmp fast ogt float %y, 5.000000e-01
  ret i1 %r
}

; Refusal control 2: errno-writing call
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK:       call float @normcdff_errno
define i1 @refuse_errno(float %x) {
  %y = call float @normcdff_errno(float %x)
  %r = fcmp ogt float %y, 5.000000e-01
  ret i1 %r
}

attributes #0 = { nounwind memory(none) willreturn }
