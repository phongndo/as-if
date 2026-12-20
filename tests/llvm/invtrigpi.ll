; FileCheck & Refusal Controls for `as-if-inv-trigpi` (`llvm/InvTrigPi.h`)
declare float @asinpif(float) #0
declare float @acospif(float) #0
declare float @atanpif(float) #0
declare float @as_if_atanpif_cr(float) #0
declare float @asinpif_errno(float)

; CHECK-LABEL: define i1 @asinpi_lt_quarter(
; CHECK-NOT:   call float @asinpif
; CHECK:       fcmp oge float %asif.input, -1.000000e+00
; CHECK:       fcmp ole float %asif.input,
; CHECK:       and i1
define i1 @asinpi_lt_quarter(float %x) {
  %y = call float @asinpif(float %x)
  %r = fcmp olt float %y, 2.500000e-01
  ret i1 %r
}

; CHECK-LABEL: define i1 @acospi_lt_quarter(
; CHECK-NOT:   call float @acospif
; CHECK:       fcmp oge float %asif.input,
; CHECK:       fcmp ole float %asif.input, 1.000000e+00
; CHECK:       and i1
define i1 @acospi_lt_quarter(float %x) {
  %y = call float @acospif(float %x)
  %r = fcmp olt float %y, 2.500000e-01
  ret i1 %r
}

; CHECK-LABEL: define i1 @atanpi_lt_quarter(
; CHECK-NOT:   call float @atanpif
; CHECK:       fcmp ole float %asif.input,
define i1 @atanpi_lt_quarter(float %x) {
  %y = call float @atanpif(float %x)
  %r = fcmp olt float %y, 2.500000e-01
  ret i1 %r
}

; CHECK-LABEL: define i1 @atanpi_gt_half_impossible(
; CHECK-NOT:   call float @atanpif
; CHECK:       ret i1 false
define i1 @atanpi_gt_half_impossible(float %x) {
  %y = call float @atanpif(float %x)
  %r = fcmp ogt float %y, 5.000000e-01
  ret i1 %r
}

; CHECK-LABEL: define i1 @atanpi_cr_eq_half_plateau(
; CHECK-NOT:   call float @as_if_atanpif_cr
; CHECK:       fcmp oge float %asif.input,
define i1 @atanpi_cr_eq_half_plateau(float %x) {
  %y = call float @as_if_atanpif_cr(float %x)
  %r = fcmp oeq float %y, 5.000000e-01
  ret i1 %r
}

; Refusal control 1: fast-math flag
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK:       call float @asinpif
define i1 @refuse_fast(float %x) {
  %y = call float @asinpif(float %x)
  %r = fcmp fast olt float %y, 2.500000e-01
  ret i1 %r
}

; Refusal control 2: errno-writing call
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK:       call float @asinpif_errno
define i1 @refuse_errno(float %x) {
  %y = call float @asinpif_errno(float %x)
  %r = fcmp olt float %y, 2.500000e-01
  ret i1 %r
}

attributes #0 = { nounwind memory(none) willreturn }
