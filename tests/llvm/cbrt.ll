; Positive and refusal tests for the as-if-cbrt LLVM 23 pass.

declare float @cbrtf(float) nounwind willreturn
declare double @cbrt(double) memory(none) nounwind willreturn

; CHECK-LABEL: define i1 @f32_lt_two(float %x)
; CHECK-NOT: call float @cbrtf
; CHECK: fcmp ole float
define i1 @f32_lt_two(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp olt float %r, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_le_two(float %x)
; CHECK-NOT: call float @cbrtf
; CHECK: fcmp ole float
define i1 @f32_le_two(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp ole float %r, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_lt_neg(float %x)
; CHECK-NOT: call float @cbrtf
; CHECK: fcmp ole float
define i1 @f32_lt_neg(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp olt float %r, -1.5
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_ge_neg_swapped(float %x)
; CHECK-NOT: call float @cbrtf
; CHECK: fcmp ogt float
define i1 @f32_ge_neg_swapped(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp ole float -1.5, %r
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_ult_zero(float %x)
; CHECK-NOT: call float @cbrtf
; CHECK: fcmp ogt float
; CHECK: xor i1
define i1 @f32_ult_zero(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp ult float %r, 0.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_oeq_two(float %x)
; CHECK-NOT: call float @cbrtf
; CHECK: fcmp ogt float
; CHECK: fcmp ole float
; CHECK: and i1
define i1 @f32_oeq_two(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp oeq float %r, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_lt_posinf(float %x)
; CHECK-NOT: call float @cbrtf
; CHECK: fcmp ole float
define i1 @f32_lt_posinf(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp olt float %r, 0x7FF0000000000000
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_lt_neginf(float %x)
; CHECK-NOT: call float @cbrtf
; CHECK: ret i1 false
define i1 @f32_lt_neginf(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp olt float %r, 0xFFF0000000000000
  ret i1 %c
}

; CHECK-LABEL: define i1 @f64_lt_three(double %x)
; CHECK-NOT: call double @cbrt
; CHECK: fcmp ole double
define i1 @f64_lt_three(double %x) {
  %r = call double @cbrt(double %x)
  %c = fcmp olt double %r, 3.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @f64_gt_neg(double %x)
; CHECK-NOT: call double @cbrt
; CHECK: fcmp ogt double
define i1 @f64_gt_neg(double %x) {
  %r = call double @cbrt(double %x)
  %c = fcmp ogt double %r, -0.5
  ret i1 %c
}

; --- Refusal controls ---

; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK: call float @cbrtf(float %x)
define i1 @refuse_errno(float %x) {
  %r = call float @cbrtf(float %x)
  %c = fcmp olt float %r, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_nobuiltin(float %x)
; CHECK: call float @cbrtf(float %x)
define i1 @refuse_nobuiltin(float %x) {
  %r = call float @cbrtf(float %x) memory(none) nobuiltin
  %c = fcmp olt float %r, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_strictfp(float %x)
; CHECK: call float @cbrtf(float %x)
define i1 @refuse_strictfp(float %x) strictfp {
  %r = call float @cbrtf(float %x) memory(none) strictfp
  %c = fcmp olt float %r, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_fmf_cmp(float %x)
; CHECK: call float @cbrtf(float %x)
define i1 @refuse_fmf_cmp(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp fast olt float %r, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_fmf_call(float %x)
; CHECK: call nnan float @cbrtf(float %x)
define i1 @refuse_fmf_call(float %x) {
  %r = call nnan float @cbrtf(float %x) memory(none)
  %c = fcmp olt float %r, 2.0
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_denormal(float %x)
; CHECK: call float @cbrtf(float %x)
define i1 @refuse_denormal(float %x) denormal_fpenv(ieee, float: preservesign) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp olt float %r, 2.0
  ret i1 %c
}

; CHECK-LABEL: define float @refuse_multiuse(float %x)
; CHECK: call float @cbrtf(float %x)
define float @refuse_multiuse(float %x) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp olt float %r, 2.0
  %sel = select i1 %c, float %r, float 0.0
  ret float %sel
}

; CHECK-LABEL: define i1 @refuse_runtime(float %x, float %t)
; CHECK: call float @cbrtf(float %x)
define i1 @refuse_runtime(float %x, float %t) {
  %r = call float @cbrtf(float %x) memory(none)
  %c = fcmp olt float %r, %t
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_fpmath_md(float %x)
; CHECK: call float @cbrtf(float %x)
define i1 @refuse_fpmath_md(float %x) {
  %r = call float @cbrtf(float %x) memory(none), !fpmath !0
  %c = fcmp olt float %r, 2.0
  ret i1 %c
}

!0 = !{float 2.5}
