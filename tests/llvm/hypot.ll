; RUN: opt -load-pass-plugin=build/AsIf.so -passes=as-if-hypot -verify-each -S %s | FileCheck %s

declare float @hypotf(float, float) nounwind willreturn
declare double @hypot(double, double) nounwind willreturn memory(none)

; CHECK-LABEL: define i1 @f32_lt(
; CHECK-NOT: call float @hypotf
; CHECK: call float @llvm.fabs.f32
; CHECK: fpext float
; CHECK: fsub double
; CHECK: ret i1
define i1 @f32_lt(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_le(
; CHECK-NOT: call float @hypotf
; CHECK: fcmp ole double
; CHECK: ret i1
define i1 @f32_le(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp ole float %h, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_gt_swapped(
; CHECK-NOT: call float @hypotf
; CHECK: fcmp oeq float %asif.vax, +inf
; CHECK: ret i1
define i1 @f32_gt_swapped(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float 1.000000e+00, %h
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_uge(
; CHECK-NOT: call float @hypotf
; CHECK: xor i1
; CHECK: ret i1
define i1 @f32_uge(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp uge float %h, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @f64_lt(
; CHECK: call double @llvm.fma.f64
; CHECK: call double @llvm.fma.f64
; CHECK: br i1 %asif.amb, label %asif.hypot.slow, label %asif.hypot.merge
; CHECK: asif.hypot.slow:
; CHECK: call double @hypot(
; CHECK: asif.hypot.merge:
; CHECK: phi i1
define i1 @f64_lt(double %x, double %y) {
  %h = call double @hypot(double %x, double %y)
  %c = fcmp olt double %h, 1.000000e+00
  ret i1 %c
}

; --- Negative refusal controls ---

; Errno-writing hypot (missing memory(none)) MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_errno(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y)
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; nobuiltin MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_nobuiltin(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_nobuiltin(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none) nobuiltin
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; Fast-math flag MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_fmf(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_fmf(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp nnan olt float %h, 1.000000e+00
  ret i1 %c
}

; StrictFP MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_strictfp(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_strictfp(float %x, float %y) strictfp {
  %h = call float @hypotf(float %x, float %y) memory(none) strictfp
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; Non-IEEE denormal mode MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_ftz(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_ftz(float %x, float %y) denormal_fpenv(ieee, float: preservesign) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; Multi-use hypotf MUST NOT be folded.
; CHECK-LABEL: define float @refuse_multiuse(
; CHECK: call float @hypotf(
define float @refuse_multiuse(float %x, float %y, ptr %out) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, 1.000000e+00
  store i1 %c, ptr %out
  ret float %h
}

; Extreme FP64 exponent outside [-450, 500] MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_f64_extreme(
; CHECK: call double @hypot(
; CHECK-NOT: asif.hypot.slow
define i1 @refuse_f64_extreme(double %x, double %y) {
  %h = call double @hypot(double %x, double %y)
  %c = fcmp olt double %h, 1.000000e+200
  ret i1 %c
}
